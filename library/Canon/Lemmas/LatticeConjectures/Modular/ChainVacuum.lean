/-
The vacuum projection of a bundle of points between two gaps.
-/
import Canon.Lemmas.LatticeConjectures.Modular.Planar
import Canon.Lemmas.LatticeConjectures.Modular.RingKill

/-!
# The vacuum projection of a gap bundle

A word of points together with the gap at one end and the dual of the gap at the other end is a
gap bundle. Its projection onto the vacuum summands is the sum over the chains of the word: each
chain, bent by a pair creation, followed backwards and forwards, divided by the dimension of
the gap where it is bent.

## Main results

* `LatticeConjectures.Modular.vacuumProjection_dual_tensor`: the statement for any orthonormal
  complete family.
* `LatticeConjectures.Modular.vacuumProjection_chains_dual`: the statement for chains.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u v

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

variable {ι : M → Type v} [∀ g, Fintype (ι g)] {Y : T.Obj}

/-- For a complete family `f` of morphisms out of simple objects into `Y`, the projection of
`dual g ⊗ Y` onto its vacuum summands is made of those morphisms out of `g`, bent by a creation
and divided by `d_g`. -/
theorem vacuumProjection_dual_tensor (f : ∀ g, ι g → (simpleObj T g ⟶ Y))
    (hf : ∑ g, ∑ i, adjointHom (f g i) ≫ f g i = 𝟙 Y) (g : M) :
    vacuumProjection (simpleObj T (T.dual g) ⊗ Y) =
      ∑ i, (T.qdim g : ℂ)⁻¹ •
        (adjointHom (adjointHom (labelEvaluation g) ≫ simpleObj T (T.dual g) ◁ f g i) ≫
          adjointHom (labelEvaluation g) ≫ simpleObj T (T.dual g) ◁ f g i) := by
  conv_lhs => rw [← Category.comp_id (vacuumProjection _), ← whiskerLeft_id, ← hf]
  simp only [whiskerLeft_sum, Preadditive.comp_sum, whiskerLeft_comp]
  rw [Finset.sum_eq_single g]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Category.assoc, vacuumProjection_natural, Category.assoc, vacuumProjection_dual_pair,
      adjointHom_comp, adjointHom_whiskerLeft, adjointHom_adjointHom]
    simp [Linear.smul_comp, Linear.comp_smul]
  · intro g' _ hg
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Category.assoc, vacuumProjection_natural, Category.assoc, vacuumProjection_pair_of_ne,
      Limits.zero_comp, Limits.comp_zero]
    rw [dual_dual]
    exact hg
  · simp

/-- The projection of a gap bundle read backwards onto its vacuum summands is the sum over the
chains of its word, bent at the left gap and divided by its dimension. -/
theorem vacuumProjection_chains_dual {α : Type*} (pt : α → M × Bool) (l : List α) (g h : M) :
    vacuumProjection (simpleObj T (T.dual g) ⊗ (pointsObj T pt l ⊗ simpleObj T h)) =
      ∑ c : Chain T pt l g h, (T.qdim g : ℂ)⁻¹ •
        (adjointHom (adjointHom (labelEvaluation g) ≫ simpleObj T (T.dual g) ◁ chainVec c) ≫
          adjointHom (labelEvaluation g) ≫ simpleObj T (T.dual g) ◁ chainVec c) :=
  vacuumProjection_dual_tensor (fun g' (c : Chain T pt l g' h) => chainVec c)
    (sum_adjointHom_chainVec_comp l h) g

end LatticeConjectures.Modular
