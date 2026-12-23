/-
Families of graphs acting on lattice ambient varieties.
-/
import Canon.Lemmas.LanglandsSatake.Fibre.MatrixGraph
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Families of graphs acting on lattices

A family over `Spec R` of right invertible matrices between the slots of two levels gives a family
of graphs in the graph ambient; acting by it, with the parameter kept, is a closed immersion of
the lattice ambient varieties over `Spec R`.

## Main definitions

* `LanglandsSatake.familyGraph`: the family of graphs.
* `LanglandsSatake.familyActHom`: `(V, s) ↦ (Γ_s ∘ V, s)`, through `graphAct`.

## Main results

* `LanglandsSatake.familyActHom_factor`: the map of one factor.
* `LanglandsSatake.isClosedImmersion_familyActHom`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {A B : ℕ} {R : Type u} [CommRing R] [Algebra k R] {r : Fin ρ.count → Type}
  [∀ j, Fintype (r j)] [∀ j, DecidableEq (r j)]
  (G : ∀ j, Matrix (ρ.Slots j A ⊕ r j) (ρ.Slots j B) R)
  (hG : ∀ j, ∃ D : Matrix (ρ.Slots j B) (ρ.Slots j A ⊕ r j) R, G j * D = 1)

/-- The family of graphs of the matrices. -/
def familyGraph : baseOver k R ⟶ graphAmbient ρ A B :=
  Pi.lift fun j => matrixGraphHom (G j) (hG j)

/-- The graph of one representation. -/
theorem familyGraph_proj (j : Fin ρ.count) :
    familyGraph ρ G hG ≫ graphProj ρ A B j = matrixGraphHom (G j) (hG j) :=
  Pi.lift_π _ _

/-- The action of the family, with the parameter kept. -/
def familyActHom :
    ρ.latticeAmbient A k ⨯ baseOver k R ⟶ ρ.latticeAmbient B k ⨯ baseOver k R :=
  prod.lift (prod.lift (prod.snd ≫ familyGraph ρ G hG) prod.fst ≫ graphAct ρ A B) prod.snd

/-- The parameter is kept. -/
theorem familyActHom_snd : familyActHom ρ G hG ≫ prod.snd = prod.snd :=
  prod.lift_snd _ _

/-- The map of one factor. -/
theorem familyActHom_factor (j : Fin ρ.count) :
    familyActHom ρ G hG ≫ prod.map (latticeProj ρ B j) (𝟙 _) =
      prod.map (latticeProj ρ A j) (𝟙 _) ≫ matrixImageHom (G j) (hG j) := by
  refine Limits.prod.hom_ext ?_ ?_
  · simp [familyActHom, matrixImageHom, graphAct_proj, familyGraph_proj,
      prod.lift_map_assoc, prod.comp_lift_assoc]
  · rw [Category.assoc, Category.assoc, prod.map_snd, Category.comp_id, familyActHom_snd,
      matrixImageHom_snd, prod.map_snd, Category.comp_id]

/-- Acting by the family is a monomorphism. -/
theorem mono_familyActHom : Mono (familyActHom ρ G hG) := by
  constructor
  intro T g g' e
  have es : g ≫ prod.snd = g' ≫ prod.snd := by
    have := congrArg (· ≫ prod.snd) e
    simpa only [Category.assoc, familyActHom_snd] using this
  refine Limits.prod.hom_ext ?_ es
  refine latticeAmbient_hom_ext ρ fun j => ?_
  have := mono_matrixImageHom (k := k) (G j) (hG j)
  have h : g ≫ prod.map (latticeProj ρ A j) (𝟙 _) =
      g' ≫ prod.map (latticeProj ρ A j) (𝟙 _) := by
    refine (cancel_mono (matrixImageHom (k := k) (G j) (hG j))).1 ?_
    rw [Category.assoc, Category.assoc, ← familyActHom_factor, ← Category.assoc, e, Category.assoc]
  simpa using congrArg (· ≫ prod.fst) h

/-- The projection of the product with the parameter is proper. -/
theorem isProper_snd_latticeAmbient (N : ℕ) :
    IsProper (prod.snd : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _).left := by
  rw [← Over.prodLeftIsoPullback_hom_snd]
  infer_instance

/-- Acting by the family is a closed immersion over the parameter. -/
theorem isClosedImmersion_familyActHom : IsClosedImmersion (familyActHom ρ G hG).left := by
  have := mono_familyActHom ρ G hG
  have : Mono (familyActHom ρ G hG).left := Over.mono_left_of_mono _
  have := isProper_snd_latticeAmbient ρ (R := R) A
  have := isProper_snd_latticeAmbient ρ (R := R) B
  have hprop : IsProper (familyActHom ρ G hG).left := by
    have : IsProper ((familyActHom ρ G hG).left ≫
        (prod.snd : ρ.latticeAmbient B k ⨯ baseOver k R ⟶ _).left) := by
      rw [← Over.comp_left, familyActHom_snd]
      infer_instance
    exact IsProper.of_comp _ (prod.snd : ρ.latticeAmbient B k ⨯ baseOver k R ⟶ _).left
  exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨hprop, inferInstance⟩

end LanglandsSatake

end
