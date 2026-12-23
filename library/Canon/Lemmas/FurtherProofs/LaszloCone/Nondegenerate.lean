/-
The two-form of the relator is nondegenerate on the harmonic velocities.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.RealForm

/-!
# The two-form of the relator is nondegenerate

## Main results

* `LaszloCone.cup_smul_one`: velocities without trace pair to zero with the scalar ones.
* `LaszloCone.eq_zero_of_cupForm`: the two-form of the relator is nondegenerate on the harmonic
  velocities.
-/

open Matrix FlatConnection FurtherTheory.Faithful Goldman
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace LaszloCone

variable {g n : ℕ} {a : Tuple g n}

/-- The conjugation by the value at a word preserves the scalar matrices. -/
theorem wordAd_smul_one (w : FreeGroup (Fin g × Fin 2)) (c : ℂ) :
    wordAd a w (c • 1 : Matrix (Fin n) (Fin n) ℂ) = c • 1 := by
  rw [map_smul, wordAd_apply, mul_one, su_mul_star]

/-- The conjugation by the value at a word preserves the trace. -/
theorem trace_wordAd (w : FreeGroup (Fin g × Fin 2)) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (wordAd a w X) = Matrix.trace X := by
  rw [wordAd_apply, trace_mul_comm, ← mul_assoc, su_star_mul, one_mul]

/-- The cocycle of a scalar velocity has scalar values. -/
theorem exists_freeCocycle_eq_smul_one (σ : Fin g × Fin 2 → ℂ) (w : FreeGroup (Fin g × Fin 2)) :
    ∃ c : ℂ, freeCocycle a (fun x => σ x • (1 : Matrix (Fin n) (Fin n) ℂ)) w = c • 1 := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, by rw [cocycle_one (freeCocycle_mul _), zero_smul]⟩
  | of x => exact ⟨σ x, freeCocycle_of _ _⟩
  | inv_of x _ =>
    exact ⟨-σ x, by rw [cocycle_inv (freeCocycle_mul _), freeCocycle_of, wordAd_smul_one, neg_smul]⟩
  | mul x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    exact ⟨c + c', by rw [freeCocycle_mul, hc, hc', wordAd_smul_one, add_smul]⟩

/-- The cocycle of a velocity without trace has values without trace. -/
theorem trace_freeCocycle {u : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ x, Matrix.trace (u x) = 0) (w : FreeGroup (Fin g × Fin 2)) :
    Matrix.trace (freeCocycle a u w) = 0 := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [cocycle_one (freeCocycle_mul _), trace_zero]
  | of x => rw [freeCocycle_of, hu]
  | inv_of x _ =>
    rw [cocycle_inv (freeCocycle_mul _), freeCocycle_of, trace_neg, trace_wordAd, hu, neg_zero]
  | mul x y hx hy => rw [freeCocycle_mul, trace_add, trace_wordAd, hx, hy, add_zero]

/-- The velocities without trace pair to zero with the scalar ones. -/
theorem cup_smul_one {u : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ x, Matrix.trace (u x) = 0) (σ : Fin g × Fin 2 → ℂ) :
    cup a u (fun x => σ x • 1) = 0 := by
  have h : ∀ x y, traceForm n (freeCocycle a u x)
      (wordAd a x (freeCocycle a (fun x => σ x • 1) y)) = 0 := fun x y => by
    obtain ⟨c, hc⟩ := exists_freeCocycle_eq_smul_one (a := a) σ y
    rw [hc, wordAd_smul_one, traceForm_apply, mul_smul_comm, mul_one, trace_smul,
      trace_freeCocycle hu, smul_zero]
  rw [cup_apply]
  simp only [h, handleSum, add_zero, sub_zero, Finset.sum_const_zero]

/-- **The two-form of the relator is nondegenerate on the harmonic velocities.** -/
theorem eq_zero_of_cupForm (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X)
    {u : Harmonic a} (h : ∀ v : Harmonic a, cupForm a u.1 v.1 = 0) : u = 0 := by
  let z : complexHarmonic a := ⟨u.velocity, u.velocity_mem⟩
  have hz : harmonicConj a z = z :=
    Subtype.ext (funext fun x => neg_eq_iff_eq_neg.2 (u.1 x).2.1)
  have hT : harmonicConj a (cupOperator a z) = -cupOperator a z := by
    conv_rhs => rw [← hz, cupOperator_harmonicConj, neg_neg]
  let y : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ := (cupOperator a z).1
  have hy : ∀ x, star (y x) = y x := fun x =>
    neg_injective (congrFun (congrArg Subtype.val hT) x)
  let σ : Fin g × Fin 2 → ℂ := fun x =>
    Matrix.trace (Complex.I • y x - star (Complex.I • y x)) / n
  have h1 : (fun x => ((realPart a (Complex.I • cupOperator a z)).1 x).1) =
      (2 * Complex.I) • y - fun x => σ x • 1 := funext fun x => by
    show (skewPart n (Complex.I • y x)).1 = (2 * Complex.I) • y x - σ x • 1
    rw [coe_skewPart, sub_left_inj, star_smul, hy, Complex.star_def, Complex.conj_I, neg_smul,
      sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  have h2 := h (realPart a (Complex.I • cupOperator a z))
  rw [cupForm_eq u.2.1, h1, map_sub, cup_smul_one fun x => (u.1 x).2.2, sub_zero, map_smul] at h2
  have h3 := inner_cupOperator z (cupOperator a z)
  have h4 : velocityCup a (adj z.1) (cupOperator a z).1 = -cup a (fun x => (u.1 x).1) y := by
    rw [neg_eq_iff_eq_neg.1 (congrArg Subtype.val hz : -adj z.1 = z.1), map_neg,
      LinearMap.neg_apply]
    rfl
  have h5 : (⟪cupOperator a z, cupOperator a z⟫_ℂ).re = 0 := by
    rw [h3, h4]
    simp at h2 ⊢
    linarith
  have h6 : cupOperator a z = 0 :=
    inner_self_eq_zero.1 (Complex.ext h5 (inner_self_im (𝕜 := ℂ) _))
  have h7 := congrArg Subtype.val (eq_zero_of_cupOperator hr h6)
  exact Subtype.ext (funext fun x => Subtype.ext (congrFun h7 x))

end LaszloCone

end
