/-
Fox derivatives and renamings of the generators.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.Fox

/-!
# Fox derivatives of renamed words

A word in the generators `f i` of a larger free group has the derivatives of the word in the
generators `i` there, and none by the other generators.

* `Gauge.SplittingTorsion.fox_map_apply_of_injective`,
  `Gauge.SplittingTorsion.fox_map_apply_eq_zero`.
-/

open Matrix

namespace Gauge.SplittingTorsion

variable {ι ι' n R : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n]
  [DecidableEq n] [CommRing R] {ρ : FreeGroup ι' →* Matrix n n R}
  {σ : FreeGroup ι →* Matrix n n R} {f : ι → ι'}

/-- The derivatives of a renamed word are those of the word times an inclusion. -/
theorem fox_map_generators (hσ : ρ.comp (FreeGroup.map f) = σ) (x : FreeGroup ι) :
    fox ρ (FreeGroup.map f x) = fox σ x * (1 : Matrix (ι' × n) (ι' × n) R).submatrix
      (Prod.map f id) id := by
  have h : FreeGroup.map f = FreeGroup.lift (fun i => FreeGroup.of (f i)) :=
    FreeGroup.ext_hom _ _ fun i => by simp
  rw [← hσ, h, fox_lift]
  congr 1
  ext p q
  rcases p with ⟨i, a⟩
  simp [foxJacobian, Matrix.one_apply, eq_comm]

/-- A renamed word has the derivatives of the word at the new names. -/
theorem fox_map_apply_of_injective (hσ : ρ.comp (FreeGroup.map f) = σ) (hf : f.Injective)
    (x : FreeGroup ι) (a : n) (i : ι) (b : n) :
    fox ρ (FreeGroup.map f x) a (f i, b) = fox σ x a (i, b) := by
  rw [fox_map_generators hσ]
  simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, hf.eq_iff, ite_and]

/-- A renamed word has no derivative by a generator that is not a new name. -/
theorem fox_map_apply_eq_zero (hσ : ρ.comp (FreeGroup.map f) = σ) {j : ι'} (hj : ∀ i, f i ≠ j)
    (x : FreeGroup ι) (a b : n) : fox ρ (FreeGroup.map f x) a (j, b) = 0 := by
  rw [fox_map_generators hσ]
  refine Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_
  exact one_apply_ne fun h => hj p.1 (congrArg Prod.fst h)

end Gauge.SplittingTorsion
