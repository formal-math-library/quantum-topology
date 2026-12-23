/-
Functionals on the module of the figure-eight sequences which change sign under the curve of slope
four.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.CrossedModule
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightGeneration
import Canon.Lemmas.FurtherProofs.SkeinFloer.FillingSequences
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Functionals for the filling of slope four

Let `p`, `u`, `v` be the three sequences of the figure-eight knot.  The sequences of
`exists_filling_sequences` are the values of linear functionals on the combinations of `p`, `u`,
`v` on which the generator of slope `(-4, 1)` acts as `-1`.

## Main results

* `FurtherProofs.SkeinFloer.exists_filling_functional`: these functionals.
-/

open scoped LaurentPolynomial
open LaurentPolynomial (C T)
open DAHA.RankOne DAHA.RankOne.FigureEight

namespace FurtherProofs.SkeinFloer

variable {F : Type*} [Field F] {Q : Fˣ}

/-- A linear functional on the Laurent polynomials with prescribed values on the powers of the
variable. -/
theorem exists_functional_T (φ : ℤ → F) :
    ∃ l : F[T;T⁻¹] →ₗ[F] F, ∀ i, l (T i) = φ i :=
  ⟨(Finsupp.linearCombination F φ).comp (AddMonoidAlgebra.coeffLinearEquiv F).toLinearMap,
    fun i => by
      show Finsupp.linearCombination F φ (Finsupp.single i 1) = φ i
      rw [Finsupp.linearCombination_single, one_smul]⟩

/-- A power of `X` times one of the three sequences is a combination of them. -/
theorem combination_single (i : ℤ) :
    combination F Q ![T i, 0, 0] = (seqRep F Q).mono i 0 (unknot Q) ∧
      combination F Q ![0, T i, 0] = (seqRep F Q).mono i 0 (FigureEight.empty Q) ∧
      combination F Q ![0, 0, T i] = (seqRep F Q).mono i 0 (extra Q) := by
  simp [combination_apply, mono_zero_eq_mul, param_self]

/-- Functionals on the combinations of the three sequences have arbitrary values on the powers of
`X` times the sequences, when these are independent. -/
theorem exists_functional_mono (hinj : Function.Injective (combination F Q)) (P U V : ℤ → F) :
    ∃ L : (ℤ → F) →ₗ[F] F, ∀ i, L ((seqRep F Q).mono i 0 (unknot Q)) = P i ∧
      L ((seqRep F Q).mono i 0 (FigureEight.empty Q)) = U i ∧
      L ((seqRep F Q).mono i 0 (extra Q)) = V i := by
  obtain ⟨p, hp⟩ := exists_functional_T P
  obtain ⟨u, hu⟩ := exists_functional_T U
  obtain ⟨v, hv⟩ := exists_functional_T V
  obtain ⟨L, hL⟩ := (combination F Q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨(p ∘ₗ LinearMap.proj 0 + u ∘ₗ LinearMap.proj 1 + v ∘ₗ LinearMap.proj 2) ∘ₗ L, fun i => ?_⟩
  have h : ∀ g, L (combination F Q g) = g := fun g => LinearMap.congr_fun hL g
  obtain ⟨h0, h1, h2⟩ := combination_single (Q := Q) i
  rw [← h0, ← h1, ← h2]
  simp [h, hp, hu, hv]

/-- Linear maps which agree on the powers of `X` times the three sequences agree on their
combinations. -/
theorem eq_of_mem_range {N : Type*} [AddCommGroup N] [Module F N] {f g : (ℤ → F) →ₗ[F] N}
    (hp : ∀ i, f ((seqRep F Q).mono i 0 (unknot Q)) = g ((seqRep F Q).mono i 0 (unknot Q)))
    (hu : ∀ i, f ((seqRep F Q).mono i 0 (FigureEight.empty Q)) =
      g ((seqRep F Q).mono i 0 (FigureEight.empty Q)))
    (hv : ∀ i, f ((seqRep F Q).mono i 0 (extra Q)) = g ((seqRep F Q).mono i 0 (extra Q)))
    {w : ℤ → F} (hw : w ∈ LinearMap.range (combination F Q)) : f w = g w := by
  have h : ∀ b : ℤ → F, (∀ i, f ((seqRep F Q).mono i 0 b) = g ((seqRep F Q).mono i 0 b)) →
      ∀ c : F[T;T⁻¹], f (seqEval F Q c * b) = g (seqEval F Q c * b) := fun b hb c => by
    induction c using LaurentPolynomial.induction_on' with
    | add c c' hc hc' => rw [map_add, add_mul, map_add, map_add, hc, hc']
    | C_mul_T i r =>
      have e : seqEval F Q (C r * T i) * b = r • (seqRep F Q).mono i 0 b := by
        rw [map_mul, mul_assoc, ← mono_zero_eq_mul]
        exact funext fun n => by simp [seqEval_C]
      rw [e, map_smul, map_smul, hb]
  obtain ⟨c, rfl⟩ := hw
  rw [combination_apply, param_self]
  simp only [map_add, h _ hp, h _ hu, h _ hv]

/-- A power of `X` multiplies by that power of the point. -/
theorem mono_zero_apply (i : ℤ) (w : ℤ → F) (n : ℤ) :
    (seqRep F Q).mono i 0 w n = (seqPoint F Q n : F) ^ i * w n := by
  simp [seqRep_mono_apply]

section

variable (hQ : ∀ m : ℤ, m ≠ 0 → Q ^ m ≠ 1)
include hQ

/-- The shift of `u` in terms of the powers of `X`. -/
theorem mono_empty_eq : (seqRep F Q).mono 0 1 (FigureEight.empty Q) =
    ((Q : F) ^ 2)⁻¹ • (seqRep F Q).mono 3 0 (unknot Q) -
      (Q : F) ^ 2 • (seqRep F Q).mono (-1) 0 (unknot Q) -
      ((Q : F) ^ 2)⁻¹ • (seqRep F Q).mono 4 0 (FigureEight.empty Q) +
      ((Q : F) ^ 2)⁻¹ • (seqRep F Q).mono 2 0 (FigureEight.empty Q) +
      (Q : F) ^ 2 • (seqRep F Q).mono 0 0 (FigureEight.empty Q) -
      ((Q : F) ^ 2)⁻¹ • (seqRep F Q).mono 2 0 (extra Q) +
      (Q : F) ^ 2 • (seqRep F Q).mono (-2) 0 (extra Q) := by
  funext n
  have h := Y_empty hQ n
  rw [eval_coeffA, eval_coeffB] at h
  have hx : (seqPoint F Q n : F) ≠ 0 := Units.ne_zero _
  rw [TorusRep.mono_zero_one, seqRep_Y_apply, h]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mono_zero_apply, zpow_neg,
    zpow_ofNat]
  field_simp
  ring

/-- The shift of `v` in terms of the powers of `X`. -/
theorem mono_extra_eq : (seqRep F Q).mono 0 1 (extra Q) =
    -(Q : F) ^ 2 • (seqRep F Q).mono 1 0 (unknot Q) +
      (Q : F) ^ 6 • (seqRep F Q).mono (-3) 0 (unknot Q) +
      (Q : F) ^ 2 • (seqRep F Q).mono 2 0 (FigureEight.empty Q) -
      (Q : F) ^ 6 • (seqRep F Q).mono (-2) 0 (FigureEight.empty Q) -
      (Q : F) ^ 6 • (seqRep F Q).mono (-4) 0 (extra Q) +
      (Q : F) ^ 2 • (seqRep F Q).mono (-2) 0 (extra Q) +
      (Q : F) ^ 2 • (seqRep F Q).mono 0 0 (extra Q) := by
  funext n
  have h := Y_extra hQ n
  rw [eval_coeffA', eval_coeffB] at h
  have hx : (seqPoint F Q n : F) ≠ 0 := Units.ne_zero _
  rw [TorusRep.mono_zero_one, seqRep_Y_apply, h]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mono_zero_apply, zpow_neg,
    zpow_ofNat]
  field_simp
  ring

end

/-- The monomial of exponents `(-4, 1)` on a power of `X` times a vector. -/
theorem mono_neg_four_one (j : ℤ) (w : ℤ → F) :
    (seqRep F Q).mono (-4) 1 ((seqRep F Q).mono (j + 4) 0 w) =
      ((Q : F) ^ 8 * (Q : F) ^ (2 * j))⁻¹ • (seqRep F Q).mono j 0 ((seqRep F Q).mono 0 1 w) := by
  have hq : (Q : F) ≠ 0 := Q.ne_zero
  rw [TorusRep.mono_mono_apply, TorusRep.mono_mono_apply]
  simp only [mul_zero, zpow_zero, Units.val_one, one_smul, add_zero, zero_add,
    neg_add_cancel_comm_assoc]
  congr 1
  rw [show -2 * 1 * (j + 4) = -(8 + 2 * j) by ring, zpow_neg, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, zpow_add₀ hq, zpow_ofNat]

/-- **The functionals.** There is a seven-parameter family of functionals on which the generator of
slope `(-4, 1)` acts as `-1`. -/
theorem exists_filling_functional (hQ : ∀ m : ℤ, m ≠ 0 → Q ^ m ≠ 1)
    (hinj : Function.Injective (combination F Q)) {P : ℤ → F} {s : ℤ → ℤ → F}
    (hP : ∀ a : ℤ, P a = (Q : F) ^ 4 * (Q : F) ^ (2 * a) * P (a + 4))
    (hs : ∀ a k : ℤ, (Q : F) ^ 4 * (Q : F) ^ (4 * k) * (s (a + 2) k + s (a - 2) k) =
      (Q : F) ^ 4 * s a k + (Q : F) ^ 8 * (Q : F) ^ (4 * k) * s a (k + 1) +
        (Q : F) ^ (4 * k) * s a (k - 1) + (Q : F) ^ 4 * (P (a + 1) - P (a - 1)))
    (hl : ∀ a k : ℤ, (Q : F) ^ 10 * (Q : F) ^ (2 * a) * s (a + 4) k -
      (Q : F) ^ 12 * (Q : F) ^ (4 * k) * s (a - 2) (k + 1) -
        (Q : F) ^ (4 * k) * s (a + 2) (k - 1) +
          (Q : F) ^ 4 * (Q : F) ^ (4 * k) * ((Q : F) ^ 4 + 1) * s a k + (Q : F) ^ 4 * P (a + 1) -
            (Q : F) ^ 8 * P (a - 1) = 0) :
    ∃ L : (ℤ → F) →ₗ[F] F, (∀ i, L ((seqRep F Q).mono i 0 (unknot Q)) = P i ∧
      L ((seqRep F Q).mono i 0 (FigureEight.empty Q)) = s i 0 ∧
      L ((seqRep F Q).mono i 0 (extra Q)) = -(Q : F) ^ 4 * s i 1) ∧
      ∀ w ∈ LinearMap.range (combination F Q),
        L ((Q : F) ^ 4 • (seqRep F Q).mono (-4) 1 w) = -L w := by
  obtain ⟨L, hL⟩ := exists_functional_mono hinj P (fun i => s i 0) (fun i => -(Q : F) ^ 4 * s i 1)
  have hq : (Q : F) ≠ 0 := Q.ne_zero
  refine ⟨L, hL, fun w hw => ?_⟩
  have hp := fun i => (hL i).1
  have hu := fun i => (hL i).2.1
  have hv := fun i => (hL i).2.2
  have hm : ∀ i j w, (seqRep F Q).mono i 0 ((seqRep F Q).mono j 0 w) =
      (seqRep F Q).mono (i + j) 0 w := fun i j w => by simp [TorusRep.mono_mono_apply]
  refine eq_of_mem_range (f := L ∘ₗ ((Q : F) ^ 4 • (seqRep F Q).mono (-4) 1)) (g := -L)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) hw <;>
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by ring⟩ <;>
  have hx : (Q : F) ^ (2 * j) ≠ 0 := zpow_ne_zero _ hq <;>
  show L ((Q : F) ^ 4 • _) = -L _ <;>
  rw [mono_neg_four_one, map_smul, map_smul]
  · have e := Y_unknot (F := F) Q
    rw [param_self] at e
    rw [e, map_neg, map_neg, hp, hp, hP j]
    simp only [smul_eq_mul]
    field_simp
  · have e1 := hl j 0
    have e2 := hs (j + 2) 0
    rw [mono_empty_eq hQ]
    simp only [map_add, map_sub, map_smul, hm, hp, hu, hv, smul_eq_mul]
    field_simp
    refine mul_left_cancel₀ (pow_ne_zero 4 hq) ?_
    simp only [mul_zero, zpow_zero] at e1 e2
    ring_nf at e1 e2 ⊢
    linear_combination e1 - e2
  · have e1 := hl j 1
    have e2 := hs (j - 2) 1
    rw [mono_extra_eq hQ]
    simp only [map_add, map_sub, map_smul, hm, hp, hu, hv, smul_eq_mul]
    field_simp
    refine mul_left_cancel₀ (pow_ne_zero 4 hq) ?_
    simp only [mul_one, zpow_ofNat] at e1 e2
    ring_nf at e1 e2 ⊢
    linear_combination (Q : F) ^ 4 * e2 - e1

end FurtherProofs.SkeinFloer
