/-
The foams of diagrams as a functor on the 2-morphisms between two weights.
-/
import Canon.Lemmas.FoamCategories.Bending.WebCategory
import Canon.Lemmas.FoamCategories.Foamation.Functor
import Canon.Lemmas.KLR.NilHeckePoints
import Canon.Lemmas.KacMoody.DividedPower

/-!
# Diagrams between two weights acting on ladders

If the relations of the categorified quantum group of `gl_m` hold for the foams of diagrams,
taking foams gives an additive functor from the 1-morphisms between two weights to the webs out
of the first, and so ring maps on endomorphisms.

* `FoamCat.glLadder`: the ladder of a 1-morphism.
* `FoamCat.RespectsRelations.homFoam`: the functor; `FoamCat.RespectsRelations.endFoam`: the
  ring map.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- The presentation of the categorified quantum group of `gl_m`. -/
abbrev GlPresented (k : Type u) [CommRing k] (m : ℕ) : Type :=
  PresentedBicategory k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    fun lam x y => coreRel k (glRoot m) (glQ k m) lam x y ∪
      extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam x y

variable {a b : GlPresented k m}

variable (n) in
/-- The ladder of a 1-morphism of the categorified quantum group, out of the weight of its
source. -/
abbrev glLadder (f : a ⟶ b) : WebsFrom k n (weightLabels n a.as) :=
  ⟨rungWord n f.1 a.as⟩

/-- The foam of a 2-morphism. -/
def glFoam {f g : a ⟶ b} (η : f ⟶ g) : glLadder n f ⟶ glLadder n g :=
  WebsFrom.hom (diagramFoam n k a.as (exists_cell η).choose)
    (diagramFoam_mem (exists_cell η).choose_spec.choose)

variable (hR : RespectsRelations k n m)

include hR

/-- Equal 2-morphisms have equal foams. -/
theorem RespectsRelations.hom_eq_of_cell_eq {f g : a ⟶ b} {γ δ : GlCell k m}
    {hγ : γ ∈ glCells k a.as f.1 g.1} {hδ : δ ∈ glCells k a.as f.1 g.1}
    (h : cell f g γ hγ = cell f g δ hδ) :
    (WebsFrom.hom (diagramFoam n k a.as γ) (diagramFoam_mem hγ) : glLadder n f ⟶ glLadder n g) =
      WebsFrom.hom (diagramFoam n k a.as δ) (diagramFoam_mem hδ) := by
  refine WebsFrom.hom_eq_hom_iff.2 ?_
  have e := genFoam_mem_ideal wordAct_dom_eq_cod foamationImage_mem hR (cell_eq_cell_iff.1 h)
  rwa [map_sub] at e

/-- The foam of the class of a combination of diagrams. -/
theorem RespectsRelations.glFoam_cell {f g : a ⟶ b} {γ : GlCell k m}
    (hγ : γ ∈ glCells k a.as f.1 g.1) :
    glFoam (n := n) (cell f g γ hγ) = WebsFrom.hom (diagramFoam n k a.as γ) (diagramFoam_mem hγ) :=
  hR.hom_eq_of_cell_eq (exists_cell (cell f g γ hγ)).choose_spec.choose_spec.symm

/-- Taking foams of 2-morphisms between two weights. -/
@[simps]
def RespectsRelations.homFoam (a b : GlPresented k m) :
    (a ⟶ b) ⥤ WebsFrom k n (weightLabels n a.as) where
  obj f := glLadder n f
  map η := glFoam η
  map_id f := by
    rw [id_eq_cell, hR.glFoam_cell, WebsFrom.id_eq_hom]
    exact Hom₂.mk_congr (map_one _)
  map_comp {f g l} η θ := by
    obtain ⟨γ, hγ, rfl⟩ := exists_cell η
    obtain ⟨δ, hδ, rfl⟩ := exists_cell θ
    rw [cell_comp_cell, hR.glFoam_cell, hR.glFoam_cell, hR.glFoam_cell, WebsFrom.hom_comp_hom]
    exact Hom₂.mk_congr (map_mul _ γ δ)

/-- Taking foams is additive. -/
instance RespectsRelations.homFoam_additive : (hR.homFoam a b).Additive where
  map_add {f g η θ} := by
    obtain ⟨γ, hγ, rfl⟩ := exists_cell η
    obtain ⟨δ, hδ, rfl⟩ := exists_cell θ
    change glFoam (cell f g (γ + δ) (add_mem hγ hδ)) = _
    simp only [homFoam_map, hR.glFoam_cell]
    exact Hom₂.mk_congr (map_add _ γ δ)

/-- Taking foams of endomorphisms, as a ring map. -/
def RespectsRelations.endFoam (f : a ⟶ b) : End f →+* End (glLadder (k := k) n f) :=
  { Functor.mapEnd f (hR.homFoam a b) with
    map_zero' := (hR.homFoam a b).map_zero f f
    map_add' := fun _ _ => (hR.homFoam a b).map_add }

/-- The foam of a diagram, as an endomorphism. -/
theorem RespectsRelations.endFoam_toEnd {f : a ⟶ b} {γ : GlCell k m}
    (hγ : γ ∈ glCells k a.as f.1 f.1) :
    hR.endFoam f (toEnd f γ) = WebsFrom.hom (diagramFoam n k a.as γ) (diagramFoam_mem hγ) := by
  rw [toEnd_of_mem f hγ]
  exact hR.glFoam_cell hγ

end FoamCat

end
