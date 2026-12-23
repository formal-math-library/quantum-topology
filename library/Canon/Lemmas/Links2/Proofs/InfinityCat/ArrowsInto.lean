/-
The arrows from the images of a map to the values of a diagram, and comma objects.
-/
import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.Arrows
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Published2.InfinityCat.CommaObject

/-!
# Arrows into a diagram and comma objects

For maps `j : C ⟶ P` and `t : T ⟶ P` of simplicial sets the proofs use a simplicial set
`SSet.arrowsInto j t` whose points are the arrows of `P` from the image of a point of `C` to the
image of a point of `T`.  It is isomorphic to the comma object `j ↓ t`, and the isomorphism keeps
all maps that the proofs attach to it.

## Main statements

* `Published2.Links.ArrowsInto.iso`: the isomorphism.
* `Published2.Links.ArrowsInto.iso_hom_source`, `Published2.Links.ArrowsInto.iso_hom_target`,
  `Published2.Links.ArrowsInto.iso_hom_cone`: it keeps the two projections and the cone.
* `Published2.Links.ArrowsInto.ofCyl_iso_hom`, `Published2.Links.ArrowsInto.reindex_iso_hom`: it
  keeps the maps given by a homotopy and the maps between comma objects.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet
open Limits (pullback)

noncomputable section

namespace Published2.Links.ArrowsInto

variable {C P T T' W : SSet.{u}} {j : C ⟶ P} {t : T ⟶ P}

/-- The comma cone is the cylinder of the identity of the comma object. -/
theorem commaCylinder_id : commaCylinder (𝟙 (comma j t)) = CommaObject.cone j t :=
  congrArg (fun a ↦ (β_ (comma j t) Δ[1]).hom ≫ MonoidalClosed.uncurry a)
    (Category.id_comp (comma.toArrow j t))

/-- A map to a comma object carries the comma cone to its cylinder. -/
theorem whiskerRight_cone (g : W ⟶ comma j t) :
    g ▷ Δ[1] ≫ CommaObject.cone j t = commaCylinder g := by
  rw [← commaCylinder_id, ← commaCylinder_comp, Category.comp_id]

/-- A map to a comma object is determined by its two projections and its cylinder. -/
theorem comma_ext {g g' : W ⟶ comma j t}
    (h₀ : g ≫ CommaObject.source j t = g' ≫ CommaObject.source j t)
    (h₁ : g ≫ CommaObject.target j t = g' ≫ CommaObject.target j t)
    (h : g ▷ Δ[1] ≫ CommaObject.cone j t = g' ▷ Δ[1] ≫ CommaObject.cone j t) : g = g' :=
  comma_hom_ext ((whiskerRight_cone g).symm.trans (h.trans (whiskerRight_cone g')))
    (CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans (h₀.trans (Category.assoc _ _ _).symm))
      ((Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)))

section Lift

variable {c : W ⟶ C} {s : W ⟶ T} {h : W ⊗ Δ[1] ⟶ P} (h₀ : ι₀ ≫ h = c ≫ j) (h₁ : ι₁ ≫ h = s ≫ t)

/-- The map to a comma object given by a homotopy has the start of the homotopy as source. -/
theorem lift_source : CommaObject.lift c s h h₀ h₁ ≫ CommaObject.source j t = c :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ fst _ _) (pullback.lift_snd _ _ _)).trans (lift_fst _ _))

/-- The map to a comma object given by a homotopy has the end of the homotopy as target. -/
theorem lift_target : CommaObject.lift c s h h₀ h₁ ≫ CommaObject.target j t = s :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ snd _ _) (pullback.lift_snd _ _ _)).trans (lift_snd _ _))

/-- The map to a comma object given by a homotopy carries the comma cone to this homotopy. -/
theorem lift_cone : CommaObject.lift c s h h₀ h₁ ▷ Δ[1] ≫ CommaObject.cone j t = h := by
  refine (whiskerRight_cone _).trans ?_
  have e := congrArg MonoidalClosed.uncurry (pullback.lift_fst _ _ _ :
    CommaObject.lift c s h h₀ h₁ ≫ comma.toArrow j t = _)
  rw [MonoidalClosed.uncurry_curry] at e
  exact (congrArg ((β_ W Δ[1]).hom ≫ ·) e).trans (SymmetricCategory.symmetry_assoc _ _ _)

end Lift

variable (j t)

/-- The arrows from the images of `j` to the values of `t` form the comma object of `j` and `t`. -/
def iso : (arrowsInto j t : SSet.{u}) ≅ comma j t where
  hom := CommaObject.lift (arrowsInto.src j t) (arrowsInto.tgt j t) (arrowsInto.cyl j t)
    (arrowsInto.ι₀_cyl j t) (arrowsInto.ι₁_cyl j t)
  inv := arrowsInto.ofCyl (CommaObject.source j t) (CommaObject.target j t) (CommaObject.cone j t)
    (by rw [← commaCylinder_id, ι₀_commaCylinder, Category.id_comp, CommaObject.source,
      Category.assoc])
    (by rw [← commaCylinder_id, ι₁_commaCylinder, Category.id_comp, CommaObject.target,
      Category.assoc])
  hom_inv_id := by
    refine arrowsInto.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, arrowsInto.ofCyl_src, lift_source, Category.id_comp]
    · rw [Category.assoc, arrowsInto.ofCyl_tgt, lift_target, Category.id_comp]
    · rw [comp_whiskerRight, Category.assoc, arrowsInto.ofCyl_cyl, lift_cone, id_whiskerRight,
        Category.id_comp]
  inv_hom_id := by
    refine comma_ext ?_ ?_ ?_
    · rw [Category.assoc, lift_source, arrowsInto.ofCyl_src, Category.id_comp]
    · rw [Category.assoc, lift_target, arrowsInto.ofCyl_tgt, Category.id_comp]
    · rw [comp_whiskerRight, Category.assoc, lift_cone, arrowsInto.ofCyl_cyl, id_whiskerRight,
        Category.id_comp]

/-- The isomorphism keeps the sources of the arrows. -/
theorem iso_hom_source : (iso j t).hom ≫ CommaObject.source j t = arrowsInto.src j t :=
  lift_source (arrowsInto.ι₀_cyl j t) (arrowsInto.ι₁_cyl j t)

/-- The isomorphism keeps the targets of the arrows. -/
theorem iso_hom_target : (iso j t).hom ≫ CommaObject.target j t = arrowsInto.tgt j t :=
  lift_target (arrowsInto.ι₀_cyl j t) (arrowsInto.ι₁_cyl j t)

/-- The isomorphism takes the tautological cylinder of the proofs to the comma cone. -/
theorem iso_hom_cone : (iso j t).hom ▷ Δ[1] ≫ CommaObject.cone j t = arrowsInto.cyl j t :=
  lift_cone (arrowsInto.ι₀_cyl j t) (arrowsInto.ι₁_cyl j t)

variable {j t}

/-- The isomorphism takes the family of arrows that the proofs form from a homotopy to the map to
the comma object given by this homotopy. -/
theorem ofCyl_iso_hom {c : W ⟶ C} {s : W ⟶ T} {h : W ⊗ Δ[1] ⟶ P} (h₀ : ι₀ ≫ h = c ≫ j)
    (h₁ : ι₁ ≫ h = s ≫ t) :
    arrowsInto.ofCyl c s h h₀ h₁ ≫ (iso j t).hom = CommaObject.lift c s h h₀ h₁ := by
  refine comma_ext ?_ ?_ ?_
  · rw [Category.assoc, iso_hom_source, arrowsInto.ofCyl_src, lift_source]
  · rw [Category.assoc, iso_hom_target, arrowsInto.ofCyl_tgt, lift_target]
  · rw [comp_whiskerRight, Category.assoc, iso_hom_cone, arrowsInto.ofCyl_cyl, lift_cone]

/-- The isomorphism takes the reindexing of the proofs along `f` to the map between comma objects
that is the identity on the sources and on the arrows and `f` on the targets. -/
theorem reindex_iso_hom {t' : T' ⟶ P} (f : T' ⟶ T) (hf : f ≫ t = t') :
    arrowsInto.reindex (j := j) f hf ≫ (iso j t).hom =
      (iso j t').hom ≫ CommaObject.map (𝟙 C) f (𝟙 P) (by simp) (by simp [hf]) := by
  let m : comma j t' ⟶ comma j t := CommaObject.map (𝟙 C) f (𝟙 P) (by simp) (by simp [hf])
  have hp : m ≫ comma.toProd j t = comma.toProd j t' ≫ (𝟙 C ⊗ₘ f) := pullback.lift_snd _ _ _
  have h₀ : m ≫ CommaObject.source j t = CommaObject.source j t' := by
    rw [CommaObject.source, reassoc_of% hp, tensorHom_fst, Category.comp_id, CommaObject.source]
  have h₁ : m ≫ CommaObject.target j t = CommaObject.target j t' ≫ f := by
    rw [CommaObject.target, reassoc_of% hp, tensorHom_snd, CommaObject.target, Category.assoc]
  have h : m ▷ Δ[1] ≫ CommaObject.cone j t = CommaObject.cone j t' := by
    have e : m ≫ comma.toArrow j t = comma.toArrow j t' ≫ eHomWhiskerLeft SSet Δ[1] (𝟙 P) :=
      pullback.lift_fst _ _ _
    rw [eHomWhiskerLeft_id, Category.comp_id] at e
    exact (whiskerRight_cone m).trans
      (congrArg (fun a ↦ (β_ (comma j t') Δ[1]).hom ≫ MonoidalClosed.uncurry a) e)
  refine comma_ext ?_ ?_ ?_
  · rw [Category.assoc, iso_hom_source, arrowsInto.reindex_src, Category.assoc, h₀, iso_hom_source]
  · rw [Category.assoc, iso_hom_target, arrowsInto.reindex_tgt, Category.assoc, h₁, ← iso_hom_target,
      Category.assoc]
  · rw [comp_whiskerRight, Category.assoc, iso_hom_cone, arrowsInto.reindex_cyl, comp_whiskerRight,
      Category.assoc, h, iso_hom_cone]

end Published2.Links.ArrowsInto
