/-
Evaluation of elements of bimodules of closed positive webs at points.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylBimodule
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.LinearCombination

/-!
# Evaluation at the levels of a web

An additive map from a bimodule to a ring is an evaluation at a pair of points when the left
variables act by the coordinates of the first and the right variables by those of the second.  An
evaluation of `M` at `(y', z)` gives one of `B ⊗ M` at `(y, z)` for each of the two points `y`
from which a thick edge leads to `y'`, namely `y'` itself and `y'` with two coordinates exchanged.
These maps turn the elementary maps between the bimodules of words into matrices indexed by the
levels of the webs, which are compared with the colour matrices of foams.

* `GlFoam.Vinyl.IsPointEval`, `GlFoam.Vinyl.regularEval`, `GlFoam.Vinyl.thickEval`.
* `GlFoam.Vinyl.IsPointEval.thickEval`: the evaluation of `B ⊗ M`.
* `GlFoam.Vinyl.IsPointEval.eq_zero_of_mem_invariants`: invariant elements vanish unless the two
  points agree.
-/

open MvPolynomial

namespace GlFoam

namespace Vinyl

variable {k : ℕ} {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The map turns the left variables into the coordinates of `y` and the right ones into those of
`z`. -/
def IsPointEval {M : Bimodule k} (φ : M →+ K) (y z : Fin k → K) : Prop :=
  ∀ (s : Sides k) (m : M), φ (s • m) = aeval (Sum.elim y z) s * φ m

/-- It suffices to check the variables. -/
theorem isPointEval_of_variables {M : Bimodule k} {φ : M →+ K} {y z : Fin k → K}
    (h : ∀ x m, φ ((X x : Sides k) • m) = Sum.elim y z x * φ m) : IsPointEval φ y z := by
  intro s m
  induction s using MvPolynomial.induction_on generalizing m with
  | C q =>
    rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, AlgHom.commutes, ← Algebra.smul_def]
    exact map_rat_smul φ q m
  | add p q hp hq => simp only [add_smul, map_add, hp, hq, add_mul]
  | mul_X p x hp => rw [mul_smul, hp, h, map_mul, aeval_X, mul_assoc]

/-- The evaluation of a polynomial at a point. -/
noncomputable def regularEval (y : Fin k → K) : regular k →+ K :=
  (aeval y : MvPolynomial (Fin k) ℚ →ₐ[ℚ] K).toAddMonoidHom.comp toPolynomial.toAddMonoidHom

/-- The evaluation of the regular bimodule is polynomial evaluation. -/
@[simp]
theorem regularEval_apply (y : Fin k → K) (m : regular k) :
    regularEval y m = aeval y (toPolynomial m) := rfl

/-- Polynomial evaluation at a point is an evaluation at that point on both sides. -/
theorem isPointEval_regularEval (y : Fin k → K) : IsPointEval (regularEval y) y y :=
  isPointEval_of_variables fun x m => by
    cases x <;> simp [fold]

/-- An invariant element is killed by evaluations at two different points. -/
theorem IsPointEval.eq_zero_of_mem_invariants [IsDomain K] {M : Bimodule k} {φ : M →+ K}
    {y z : Fin k → K} (hφ : IsPointEval φ y z) (hne : y ≠ z) {m : M} (hm : m ∈ invariants M) :
    φ m = 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
  have h := congrArg φ (mem_invariants.1 hm p)
  rw [hφ, hφ, aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr, ← sub_eq_zero, ← sub_mul,
    mul_eq_zero] at h
  exact h.resolve_left (sub_ne_zero.2 hp)

/-- Evaluations pull back along maps of bimodules. -/
theorem IsPointEval.comp {M M' : Bimodule k} {φ : M' →+ K} {y z : Fin k → K}
    (hφ : IsPointEval φ y z) (f : M →ₗ[Sides k] M') :
    IsPointEval (φ.comp f.toAddMonoidHom) y z := fun s m => by
  simp [hφ s (f m)]

/-! ### A thick edge on top -/

section Thick

variable {i j : Fin k} {M : Bimodule k}

/-- The value of `1 ⊗ u + xᵢ ⊗ v` at the upper point `y`, the map `φ` evaluating beneath. -/
noncomputable def thickEval (i j : Fin k) (y : Fin k → K) (φ : M →+ K) : thick i j M →+ K :=
  φ.comp thick.fst + (AddMonoidHom.mulLeft (y i)).comp (φ.comp thick.snd)

omit [Algebra ℚ K] in
/-- The evaluation of a thick edge combines the values of the two coefficients. -/
@[simp]
theorem thickEval_apply (y : Fin k → K) (φ : M →+ K) (m : thick i j M) :
    thickEval i j y φ m = φ (thick.fst m) + y i * φ (thick.snd m) := rfl

/-- The evaluation of `B ⊗ M` above an evaluation of `M`, for either point over `y'`. -/
theorem IsPointEval.thickEval (hij : i ≠ j) {φ : M →+ K} {y y' z : Fin k → K}
    (hφ : IsPointEval φ y' z) (hy : y' = y ∨ y' = y ∘ Equiv.swap i j) :
    IsPointEval (thickEval i j y φ) y z := by
  have hoff : ∀ p, p ≠ i → p ≠ j → y' p = y p := fun p hi hj => by
    rcases hy with rfl | rfl
    exacts [rfl, congrArg y (Equiv.swap_apply_of_ne_of_ne hi hj)]
  have hsum : y' i + y' j = y i + y j := by
    rcases hy with rfl | rfl
    exacts [rfl, by simp [add_comm]]
  have hprod : y' i * y' j = y i * y j := by
    rcases hy with rfl | rfl
    exacts [rfl, by simp [mul_comm]]
  refine isPointEval_of_variables fun x m => ?_
  rcases x with p | p
  · by_cases hi : p = i
    · subst hi
      rw [thick.variable_left_self]
      simp only [thickEval_apply, thick.fst_mk, thick.snd_mk, map_neg, map_add, hφ _ _,
        sumLeft, prodLeft, map_mul, aeval_X, Sum.elim_inl]
      linear_combination (-φ (thick.snd m)) * hprod + y p * φ (thick.snd m) * hsum
    by_cases hj : p = j
    · subst hj
      rw [thick.variable_left_other hij]
      simp only [thickEval_apply, thick.fst_mk, thick.snd_mk, map_neg, map_add, hφ _ _,
        sumLeft, prodLeft, map_mul, aeval_X, Sum.elim_inl]
      linear_combination φ (thick.fst m) * hsum + φ (thick.snd m) * hprod
    rw [thick.variable_left_of_ne hi hj]
    simp only [thickEval_apply, thick.fst_mk, thick.snd_mk, hφ _ _, aeval_X, Sum.elim_inl,
      hoff p hi hj]
    ring
  · rw [thick.variable_right]
    simp only [thickEval_apply, thick.fst_mk, thick.snd_mk, hφ _ _, aeval_X, Sum.elim_inr]
    ring

omit [Algebra ℚ K] in
/-- Evaluation beneath a map on the bimodule. -/
theorem thickEval_thickMap {M' : Bimodule k} (f : M →ₗ[Sides k] M') (y : Fin k → K)
    (φ : M' →+ K) (m : thick i j M) :
    thickEval i j y φ (thickMap i j f m) = thickEval i j y (φ.comp f.toAddMonoidHom) m := by
  rw [← thick.mk_fst_snd m, thickMap_mk]
  simp

/-- The unit `m ↦ xᵢ ⊗ m - 1 ⊗ xⱼ m` has the value `xᵢ - xⱼ` where the edge is straight and `0`
where it crosses. -/
theorem thickEval_unit {φ : M →+ K} {y y' z : Fin k → K} (hφ : IsPointEval φ y' z) (m : M) :
    thickEval i j y φ (thick.mk i j M (-((X (.inl j) : Sides k) • m), m)) =
      (y i - y' j) * φ m := by
  rw [thickEval_apply, thick.fst_mk, thick.snd_mk, map_neg, hφ, aeval_X, Sum.elim_inl]
  ring

/-- The counit `(u, v) ↦ u + xᵢ v` reads the straight edge. -/
theorem eval_counit {φ : M →+ K} {y z : Fin k → K} (hφ : IsPointEval φ y z)
    (m : thick i j M) :
    φ (thick.fst m + (X (.inl i) : Sides k) • thick.snd m) = thickEval i j y φ m := by
  rw [map_add, hφ, aeval_X, Sum.elim_inl, thickEval_apply]

omit [Algebra ℚ K] in
/-- The merging of two edges is the difference of the two levels between them, divided by
`xᵢ - xⱼ`. -/
theorem thickEval_merge (y : Fin k → K) (φ : M →+ K) (m : thick i j (thick i j M)) :
    (y i - y j) * thickEval i j y φ
        (thick.mk i j M (thick.snd (thick.fst m), thick.snd (thick.snd m))) =
      thickEval i j y (thickEval i j y φ) m -
        thickEval i j y (thickEval i j (y ∘ Equiv.swap i j) φ) m := by
  simp only [thickEval_apply, thick.fst_mk, thick.snd_mk, Function.comp_apply,
    Equiv.swap_apply_left]
  ring

end Thick

end Vinyl

end GlFoam
