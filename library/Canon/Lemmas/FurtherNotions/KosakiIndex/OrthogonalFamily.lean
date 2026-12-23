/-
Families of operators that are orthogonal for a conditional expectation.
-/
import Canon.Lemmas.Subfactor.PimsnerPopa
import Canon.Lemmas.VonNeumann.FiniteFactor.Basic
import Canon.Lemmas.VonNeumann.NormalHom.SupProjection
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Orthogonal families for an expectation

Let `E` be a conditional expectation of `M` onto `N` with the complete inequality of Pimsner and
Popa. Families `b` in `M` with `E (bᵢ⋆ bⱼ) = 0` for `i ≠ j` and projections `E (bᵢ⋆ bᵢ)` have
bounded rows. Partial isometries of `N` with orthogonal ranges put such a family together to a
single element, and over a factor `N` every family is completed by one more element, as far as the
identity of `N` allows.

## Main results

* `FurtherNotions.kosakiIndex.IsOrthogonalFamily.isQuasiBasis`: finite complete families are
  quasi-bases.
* `FurtherNotions.kosakiIndex.IsOrthogonalFamily.exists_assembled`: a family as a single element.
* `FurtherNotions.kosakiIndex.exists_completing_element`: completion by one more element.
-/

open VonNeumannAlgebra Subfactor
open scoped InnerProductSpace

namespace FurtherNotions.kosakiIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {C : ℝ}

/-- **Bessel's inequality** for partial isometries with orthogonal ranges. -/
theorem sum_norm_star_apply_sq_le {ι : Type*} {w : ι → H →L[ℂ] H}
    (hp : ∀ i, IsStarProjection (star (w i) * w i))
    (h0 : ∀ i j, i ≠ j → star (w i) * w j = 0) (t : Finset ι) (v : H) :
    ∑ i ∈ t, ‖star (w i) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  classical
  set η := ∑ i ∈ t, w i (star (w i) v) with hη
  have h1 : ∀ i ∈ t, star (w i) η = star (w i) v := fun i hi => by
    have e : star (w i) * w i * star (w i) = star (w i) := by
      have := congrArg star (mul_star_mul_of_isStarProjection (hp i))
      simpa only [star_mul, star_star, mul_assoc] using this
    rw [hη, map_sum, Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd hi h)]
    · exact congrArg (fun T : H →L[ℂ] H => T v) e
    · rw [← mul_apply_eq_comp, h0 i j hji.symm, zero_apply]
  set q := ∑ i ∈ t, ‖star (w i) v‖ ^ 2 with hq
  have h2 : ∀ z : H, (⟪z, η⟫_ℂ).re = ∑ i ∈ t, (⟪star (w i) z, star (w i) v⟫_ℂ).re := fun z => by
    rw [hη, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
  have h3 : ‖η‖ ^ 2 = q := by
    have h4 : (⟪η, η⟫_ℂ).re = q := by
      rw [h2, hq]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [h1 i hi, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← h4, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h5 : q = (⟪v, η⟫_ℂ).re := by
    rw [h2, hq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  nlinarith [(Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v η), norm_nonneg η,
    norm_nonneg v, sq_nonneg (‖η‖ - ‖v‖)]

/-- **Strong sums of rows.** If the rows of `b` are bounded by `√C` and the `wᵢ` are partial
isometries with orthogonal ranges, then the operators `bᵢ wᵢ⋆` have a strong sum. -/
theorem exists_hasSum_mul_star {ι : Type*} {b w : ι → H →L[ℂ] H} (hC0 : 0 ≤ C)
    (hb : ∀ (t : Finset ι) (v : ι → H), ‖∑ i ∈ t, b i (v i)‖ ^ 2 ≤ C * ∑ i ∈ t, ‖v i‖ ^ 2)
    (hp : ∀ i, IsStarProjection (star (w i) * w i))
    (h0 : ∀ i j, i ≠ j → star (w i) * w j = 0) :
    ∃ B : H →L[ℂ] H, ∀ v, HasSum (fun i => b i (star (w i) v)) (B v) := by
  have hbound : ∀ (t : Finset ι) (v : H), ‖∑ i ∈ t, b i (star (w i) v)‖ ≤ Real.sqrt C * ‖v‖ := by
    intro t v
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt hC0]
    exact (hb t _).trans (mul_le_mul_of_nonneg_left (sum_norm_star_apply_sq_le hp h0 t v) hC0)
  have hsummable : ∀ v : H, Summable fun i => b i (star (w i) v) := by
    intro v
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have hs : Summable fun i => ‖star (w i) v‖ ^ 2 :=
      summable_of_sum_le (fun i => sq_nonneg _) fun t => sum_norm_star_apply_sq_le hp h0 t v
    have hδ : 0 < ε ^ 2 / (C + 1) := by positivity
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hs _ hδ
    refine ⟨s, fun t ht => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h1 := (le_abs_self _).trans_lt (hs t ht)
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 := hb t fun i => star (w i) v
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ t) => sq_nonneg ‖star (w i) v‖]
  let B₀ : H →ₗ[ℂ] H :=
    { toFun := fun v => ∑' i, b i (star (w i) v)
      map_add' := fun v v' => by
        simp only [map_add]
        exact (hsummable v).tsum_add (hsummable v')
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply]
        exact (hsummable v).tsum_const_smul c }
  exact ⟨B₀.mkContinuous (Real.sqrt C) fun v =>
    le_of_tendsto ((hsummable v).hasSum.norm) (Filter.Eventually.of_forall fun t => hbound t v),
    fun v => (hsummable v).hasSum⟩

/-- The **complete inequality** of Pimsner and Popa for the map `E` of `M`, with constant `C`. -/
def CompleteInequality (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → H →L[ℂ] H), (∀ i, x i ∈ M) → ∀ v : Fin n → H,
    ‖∑ i, x i (v i)‖ ^ 2 ≤ C * (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re

/-- The complete inequality makes the expectation faithful. -/
theorem CompleteInequality.isFaithfulOn (hC : CompleteInequality M E C) : IsFaithfulOn M E := by
  intro x hx h
  ext v
  have := hC 1 (fun _ => x) (fun _ => hx) fun _ => v
  simp only [Fin.sum_univ_one, h, zero_apply, inner_zero_right, Complex.zero_re, mul_zero] at this
  simpa using le_antisymm this (sq_nonneg _)

/-- A family of elements of `M` that is **orthogonal** for `E`, with projections `E (bᵢ⋆ bᵢ)`. -/
structure IsOrthogonalFamily (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    {ι : Type*} (b : ι → H →L[ℂ] H) : Prop where
  /-- The family lies in `M`. -/
  mem : ∀ i, b i ∈ M
  /-- The square lengths are projections. -/
  isStarProjection : ∀ i, IsStarProjection (E (star (b i) * b i))
  /-- Different members are orthogonal. -/
  map_eq_zero : ∀ i j, i ≠ j → E (star (b i) * b j) = 0

namespace IsOrthogonalFamily

variable {ι : Type*} {b : ι → H →L[ℂ] H} (hb : IsOrthogonalFamily M E b)
include hb

/-- A member of an orthogonal family is fixed by its projection. -/
theorem mul_map_self (hE : IsExpectation N M E) (hf : IsFaithfulOn M E) (i : ι) :
    b i * E (star (b i) * b i) = b i := by
  have hp := hb.isStarProjection i
  have hbM := hb.mem i
  set p := E (star (b i) * b i)
  have hbbM : star (b i) * b i ∈ M := mul_mem (star_mem hbM) hbM
  have hqN : 1 - p ∈ N := sub_mem (one_mem N) (hE.map_mem hbbM)
  refine (sub_eq_zero.mp ?_).symm
  rw [show b i - b i * p = b i * (1 - p) by rw [mul_sub, mul_one]]
  refine hf _ (mul_mem hbM (hE.le hqN)) ?_
  rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq,
    show (1 - p) * star (b i) * (b i * (1 - p)) = (1 - p) * (star (b i) * b i) * (1 - p) by
      simp only [mul_assoc], hE.map_mul_mul hqN hbbM hqN]
  change (1 - p) * p * (1 - p) = 0
  rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self, zero_mul]

/-- The coefficient along a member absorbs the projection of the member. -/
theorem map_mul_map (hE : IsExpectation N M E) (hf : IsFaithfulOn M E) (i : ι) {x : H →L[ℂ] H}
    (hx : x ∈ M) : E (star (b i) * b i) * E (star (b i) * x) = E (star (b i) * x) := by
  have hp := hb.isStarProjection i
  have hpN : E (star (b i) * b i) ∈ N := hE.map_mem (mul_mem (star_mem (hb.mem i)) (hb.mem i))
  rw [← hE.map_mul_left hpN (mul_mem (star_mem (hb.mem i)) hx), ← mul_assoc]
  nth_rw 1 [← hp.isSelfAdjoint.star_eq]
  rw [← star_mul, hb.mul_map_self hE hf]

/-- **A finite orthogonal family is a quasi-basis** when only zero is orthogonal to it. -/
theorem isQuasiBasis [Fintype ι] (hE : IsExpectation N M E) (hf : IsFaithfulOn M E)
    (h0 : ∀ x ∈ M, (∀ i, E (star (b i) * x) = 0) → x = 0) : IsQuasiBasis M E b := by
  classical
  refine ⟨hb.mem, fun x hx => ?_⟩
  have hbx : ∀ i, star (b i) * x ∈ M := fun i => mul_mem (star_mem (hb.mem i)) hx
  have hbxM : ∀ i, b i * E (star (b i) * x) ∈ M := fun i =>
    mul_mem (hb.mem i) (hE.map_mem' (hbx i))
  refine (sub_eq_zero.mp (h0 _ (sub_mem hx (sum_mem fun i _ => hbxM i)) fun i => ?_)).symm
  rw [mul_sub, hE.map_sub (hbx i) (mul_mem (star_mem (hb.mem i)) (sum_mem fun j _ => hbxM j)),
    Finset.mul_sum, hE.map_sum _ fun j _ => mul_mem (star_mem (hb.mem i)) (hbxM j),
    Finset.sum_eq_single i (fun j _ hji => ?_) fun h => absurd (Finset.mem_univ i) h]
  · rw [← mul_assoc, hE.map_mul_right (mul_mem (star_mem (hb.mem i)) (hb.mem i))
      (hE.map_mem (hbx i)), hb.map_mul_map hE hf i hx, sub_self]
  · rw [← mul_assoc, hE.map_mul_right (mul_mem (star_mem (hb.mem i)) (hb.mem j))
      (hE.map_mem (hbx j)), hb.map_eq_zero i j hji.symm, zero_mul]

/-- The rows of an orthogonal family are bounded by `√C`. -/
theorem norm_sum_apply_sq_le (hC : CompleteInequality M E C) (hC0 : 0 ≤ C) (t : Finset ι)
    (w : ι → H) : ‖∑ i ∈ t, b i (w i)‖ ^ 2 ≤ C * ∑ i ∈ t, ‖w i‖ ^ 2 := by
  classical
  let e : Fin t.card ≃ t := t.equivFin.symm
  have h := hC t.card (fun i => b (e i)) (fun i => hb.mem _) fun i => w (e i)
  rw [Equiv.sum_comp e fun i : t => b i (w i), Finset.sum_coe_sort t fun i => b i (w i)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [← Finset.sum_coe_sort t fun i => ‖w i‖ ^ 2, ← Equiv.sum_comp e, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq]
    refine mul_le_mul_of_nonneg_left (((E _).le_opNorm _).trans ?_) (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) (hb.isStarProjection _).norm_le
  · rw [hb.map_eq_zero _ _ fun h => hji (e.injective (Subtype.ext h)).symm, zero_apply,
      inner_zero_right]

/-- The sum of `‖bᵢ⋆ ξ‖²` over an orthogonal family is at most `C ‖ξ‖²`. -/
theorem sum_norm_star_apply_sq_le (hC : CompleteInequality M E C) (hC0 : 0 ≤ C) (t : Finset ι)
    (ξ : H) : ∑ i ∈ t, ‖star (b i) ξ‖ ^ 2 ≤ C * ‖ξ‖ ^ 2 := by
  set η := ∑ i ∈ t, b i (star (b i) ξ) with hη
  set q := ∑ i ∈ t, ‖star (b i) ξ‖ ^ 2 with hq
  have h1 : ‖η‖ ^ 2 ≤ C * q := hb.norm_sum_apply_sq_le hC hC0 t _
  have h2 : q = (⟪ξ, η⟫_ℂ).re := by
    rw [hη, inner_sum, Complex.re_sum, hq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have h3 : q ≤ ‖ξ‖ * ‖η‖ := h2 ▸ (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hq0.eq_or_lt with h | h
  · rw [← h]; positivity
  have h4 : q ^ 2 ≤ ‖ξ‖ ^ 2 * ‖η‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hq0 h3 2
  have h5 : q * q ≤ C * ‖ξ‖ ^ 2 * q := by
    rw [← sq, show C * ‖ξ‖ ^ 2 * q = ‖ξ‖ ^ 2 * (C * q) by ring]
    exact h4.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
  exact le_of_mul_le_mul_right h5 h

/-- The sum of `bᵢ bᵢ⋆` over an orthogonal family is at most `C`. -/
theorem norm_sum_mul_star_le (hC : CompleteInequality M E C) (hC0 : 0 ≤ C) (t : Finset ι) :
    ‖∑ i ∈ t, b i * star (b i)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun v => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [sum_apply]
  calc ‖∑ i ∈ t, b i (star (b i) v)‖ ^ 2 ≤ C * ∑ i ∈ t, ‖star (b i) v‖ ^ 2 :=
        hb.norm_sum_apply_sq_le hC hC0 t _
    _ ≤ C * (C * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hb.sum_norm_star_apply_sq_le hC hC0 t v) hC0
    _ = (C * ‖v‖) ^ 2 := by ring

/-- **Assembling an orthogonal family.** If partial isometries `wᵢ` of `N` with orthogonal ranges
have the initial projections `E (bᵢ⋆ bᵢ)`, then some `B` in `M` has `B wᵢ = bᵢ`, the projection
`E (B⋆ B)` fixes the ranges of the `wᵢ`, and `B` is orthogonal to what is orthogonal to `b`. -/
theorem exists_assembled (hE : IsExpectation N M E) (hC : CompleteInequality M E C) (hC0 : 0 ≤ C)
    {w : ι → H →L[ℂ] H} (hw : ∀ i, w i ∈ N) (hbw : ∀ i, star (w i) * w i = E (star (b i) * b i))
    (h0 : ∀ i j, i ≠ j → star (w i) * w j = 0) :
    ∃ B ∈ M, IsStarProjection (E (star B * B)) ∧ (∀ i, B * w i = b i) ∧
      (∀ i, E (star B * B) * w i = w i) ∧
      ∀ x ∈ M, (∀ i, E (x * b i) = 0) → E (x * B) = 0 := by
  have hp : ∀ i, IsStarProjection (star (w i) * w i) := fun i => hbw i ▸ hb.isStarProjection i
  obtain ⟨B, hB⟩ := exists_hasSum_mul_star hC0 (hb.norm_sum_apply_sq_le hC hC0) hp h0
  obtain ⟨e, heN, he⟩ := exists_supProjection N (P := Set.range fun i => w i * star (w i)) (by
    rintro _ ⟨i, rfl⟩
    exact mul_mem (hw i) (star_mem (hw i)))
  have hes : star e = e := he.isStarProjection.isSelfAdjoint.star_eq
  have hwe : ∀ i, e * w i = w i := fun i => by
    have h2 := congrArg (· * w i) (he.mul_eq _ ⟨i, rfl⟩)
    simpa only [mul_assoc, ← mul_assoc (w i) (star (w i)), mul_star_mul_of_isStarProjection (hp i)]
      using h2
  have hBM : B ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro g hg
    ext v
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    refine ((hB v).mapL g).unique ?_
    have h1 : ∀ i, g (b i (star (w i) v)) = b i (star (w i) (g v)) := fun i => by
      have e1 := congrArg (fun T : H →L[ℂ] H => T (star (w i) v))
        (mem_commutant_iff.mp hg _ (hb.mem i))
      have e2 := congrArg (fun T : H →L[ℂ] H => T v)
        (mem_commutant_iff.mp hg _ (hE.le (star_mem (hw i))))
      simp only [mul_apply_eq_comp] at e1 e2
      rw [← e1, e2]
    simp only [h1]
    exact hB (g v)
  have hBw : ∀ i, B * w i = b i := fun i => by
    ext v
    refine (hB (w i v)).unique ?_
    have h1 : b i v = b i (star (w i) (w i v)) := by
      rw [← mul_apply_eq_comp (star (w i)), hbw, ← mul_apply_eq_comp (b i),
        hb.mul_map_self hE hC.isFaithfulOn]
    rw [h1]
    refine hasSum_single i fun j hji => ?_
    rw [← mul_apply_eq_comp (star (w j)), h0 j i hji, zero_apply, map_zero]
  have hBe : B * (1 - e) = 0 := by
    ext v
    refine (hB ((1 - e) v)).unique ?_
    have h1 : ∀ i, star (w i) ((1 - e) v) = 0 := fun i => by
      have h2 : star (w i) * (1 - e) = 0 := by
        rw [mul_sub, mul_one, ← hes, ← star_mul, hwe, sub_self]
      rw [← mul_apply_eq_comp, h2, zero_apply]
    simp_rw [h1, map_zero]
    exact hasSum_zero
  -- an operator that kills the ranges of the `wᵢ` and the complement of `e` vanishes
  have hzero : ∀ T : H →L[ℂ] H, (∀ i, T * w i = 0) → T * (1 - e) = 0 → T = 0 := by
    intro T h1 h2
    have h3 := he.mul_eq_of_forall (f := 1 + T) fun p hp' => by
      obtain ⟨i, rfl⟩ := hp'
      rw [add_mul, one_mul, ← mul_assoc T, h1, zero_mul, add_zero]
    rw [add_mul, one_mul, add_eq_left] at h3
    rwa [mul_sub, h3, mul_one, sub_zero] at h2
  have hEe : ∀ x ∈ M, E (x * B) * (1 - e) = 0 := fun x hx => by
    rw [← hE.map_mul_right (mul_mem hx hBM) (sub_mem (one_mem N) heN), mul_assoc, hBe, mul_zero,
      hE.map_zero]
  have hEw : ∀ x ∈ M, ∀ i, E (x * B) * w i = E (x * b i) := fun x hx i => by
    rw [← hE.map_mul_right (mul_mem hx hBM) (hw i), mul_assoc, hBw]
  have hcoef : ∀ i, E (star (b i) * B) = star (w i) := fun i => by
    refine sub_eq_zero.mp (hzero _ (fun j => ?_) ?_)
    · rw [sub_mul, hEw _ (star_mem (hb.mem i))]
      by_cases h : i = j
      · rw [h, hbw, sub_self]
      · rw [hb.map_eq_zero i j h, h0 i j h, sub_self]
    · rw [sub_mul, hEe _ (star_mem (hb.mem i)), mul_sub, mul_one, ← hes, ← star_mul, hwe,
        sub_self, sub_self]
  have hBB : E (star B * B) = e := by
    refine sub_eq_zero.mp (hzero _ (fun i => ?_) ?_)
    · have h1 := hE.map_star (mul_mem (star_mem (hb.mem i)) hBM)
      rw [star_mul, star_star, hcoef, star_star] at h1
      rw [sub_mul, hEw _ (star_mem hBM), h1, hwe, sub_self]
    · rw [sub_mul, hEe _ (star_mem hBM), mul_sub, mul_one, he.isStarProjection.isIdempotentElem.eq,
        sub_self, sub_self]
  exact ⟨B, hBM, hBB ▸ he.isStarProjection, hBw, fun i => by rw [hBB, hwe], fun x hx h =>
    hzero _ (fun i => (hEw x hx i).trans (h i)) (hEe x hx)⟩

end IsOrthogonalFamily

/-- A nonzero element of `M` can be multiplied from the right by an element of `N` so that its
square length becomes a nonzero projection. -/
theorem exists_isStarProjection_expectation (hE : IsExpectation N M E) (hf : IsFaithfulOn M E)
    {x : H →L[ℂ] H} (hx : x ∈ M) (hx0 : x ≠ 0) :
    ∃ k ∈ N, IsStarProjection (E (star (x * k) * (x * k))) ∧ E (star (x * k) * (x * k)) ≠ 0 := by
  have hxx : star x * x ∈ M := mul_mem (star_mem hx) hx
  obtain ⟨e, k, heN, hkN, he, he0, hk, -, hkake⟩ := VonNeumannAlgebra.exists_gap_projection N
    (hE.map_mem hxx) (hE.map_nonneg hxx (star_mul_self_nonneg x)) fun h0 => hx0 (hf x hx h0)
  have hkeN : k * e ∈ N := mul_mem hkN heN
  have hyy : E (star (x * (k * e)) * (x * (k * e))) = e := by
    rw [star_mul, show star (k * e) * star x * (x * (k * e)) =
      star (k * e) * (star x * x) * (k * e) by simp only [mul_assoc],
      hE.map_mul_mul (star_mem hkeN) hxx hkeN, star_mul, hk.star_eq, he.isSelfAdjoint.star_eq,
      show e * k * E (star x * x) * (k * e) = e * (k * E (star x * x) * k * e) by
        simp only [mul_assoc], hkake, he.isIdempotentElem.eq]
  exact ⟨k * e, hkeN, by rwa [hyy], by rwa [hyy]⟩

/-- **Completion by one element.** Over a factor `N`, to every set of elements of `M` there is an
orthogonal element `B` for which the projection `E (B⋆ B)` is the identity, unless only zero is
orthogonal to the set and to `B`. -/
theorem exists_completing_element (hE : IsExpectation N M E) (hC : CompleteInequality M E C)
    (hC0 : 0 ≤ C) (hN : N.IsFactorB) {S : Set (H →L[ℂ] H)} (hS : ∀ m ∈ S, m ∈ M) :
    ∃ B ∈ M, IsStarProjection (E (star B * B)) ∧ (∀ m ∈ S, E (star m * B) = 0) ∧
      (E (star B * B) = 1 ∨
        ∀ x ∈ M, (∀ m ∈ S, E (star m * x) = 0) → E (star B * x) = 0 → x = 0) := by
  -- a maximal set of pairs `(b, w)` with `b` orthogonal to `S` and `E (b⋆ b) = w⋆ w`
  obtain ⟨Q, hQ⟩ := zorn_subset {Q : Set ((H →L[ℂ] H) × (H →L[ℂ] H)) |
      (∀ p ∈ Q, p.1 ∈ M ∧ p.2 ∈ N ∧ IsStarProjection (star p.2 * p.2) ∧
        star p.2 * p.2 = E (star p.1 * p.1) ∧ ∀ m ∈ S, E (star m * p.1) = 0) ∧
      ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → E (star p.1 * q.1) = 0 ∧ star p.2 * q.2 = 0}
    fun c hc hchain => by
      refine ⟨⋃₀ c, ⟨fun p ⟨s, hs, hps⟩ => (hc hs).1 p hps, fun p hp q hq hne => ?_⟩,
        fun s hs => Set.subset_sUnion_of_mem hs⟩
      obtain ⟨s, hs, hps⟩ := hp
      obtain ⟨t, ht, hqt⟩ := hq
      rcases hchain.total hs ht with h | h
      · exact (hc ht).2 p (h hps) q hqt hne
      · exact (hc hs).2 p hps q (h hqt) hne
  obtain ⟨hQ1, hQ2⟩ := hQ.1
  have hfam : IsOrthogonalFamily M E fun p : Q => p.1.1 :=
    ⟨fun p => (hQ1 p p.2).1, fun p => (hQ1 p p.2).2.2.2.1 ▸ (hQ1 p p.2).2.2.1,
      fun p q hpq => (hQ2 p p.2 q q.2 fun h => hpq (Subtype.ext h)).1⟩
  obtain ⟨B, hBM, hp, hBw, hew, hB0⟩ := hfam.exists_assembled hE hC hC0 (w := fun p : Q => p.1.2)
    (fun p => (hQ1 p p.2).2.1) (fun p => (hQ1 p p.2).2.2.2.1)
    fun p q hpq => (hQ2 p p.2 q q.2 fun h => hpq (Subtype.ext h)).2
  refine ⟨B, hBM, hp, fun m hm => hB0 _ (star_mem (hS m hm)) fun p => (hQ1 p p.2).2.2.2.2 m hm,
    or_iff_not_imp_left.mpr fun hne x hx hxS hxB => ?_⟩
  by_contra hx0
  obtain ⟨k, hkN, hg, hg0⟩ := exists_isStarProjection_expectation hE hC.isFaithfulOn hx hx0
  obtain ⟨y, hy⟩ : ∃ y, y = x * k := ⟨_, rfl⟩
  rw [← hy] at hg hg0
  have hyM : y ∈ M := hy ▸ mul_mem hx (hE.le hkN)
  obtain ⟨e, he⟩ : ∃ e, e = E (star B * B) := ⟨_, rfl⟩
  rw [← he] at hne hp
  simp only [← he] at hew
  have heN : e ∈ N := he ▸ hE.map_mem (mul_mem (star_mem hBM) hBM)
  have hgN : E (star y * y) ∈ N := hE.map_mem (mul_mem (star_mem hyM) hyM)
  obtain ⟨v, hvN, hv, hvg, hev, hor⟩ := exists_partialIsometry_comparison N hN hgN
    (sub_mem (one_mem N) heN) hg hp.one_sub
  have hv0 : v ≠ 0 := by
    rintro rfl
    rcases hor with h | h
    · rw [mul_zero] at h
      exact hg0 h.symm
    · rw [zero_mul] at h
      exact hne (sub_eq_zero.mp h.symm).symm
  -- the pair `(y v⋆ v, v)` could be added
  have hu : IsStarProjection (star v * v) := by
    refine ⟨?_, IsSelfAdjoint.star_mul_self v⟩
    rw [IsIdempotentElem, mul_assoc, ← mul_assoc v, hv]
  have huN : star v * v ∈ N := mul_mem (star_mem hvN) hvN
  have hbM : y * (star v * v) ∈ M := mul_mem hyM (hE.le huN)
  have hpv : ∀ p ∈ Q, star p.2 * v = 0 := fun p hp' => by
    have h1 : star ((1 - e) * p.2) = star p.2 * (1 - e) := by
      rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq]
    rw [← hev, ← mul_assoc, ← h1, sub_mul, one_mul, hew ⟨p, hp'⟩, sub_self, star_zero, zero_mul]
  have hEz : ∀ z ∈ M, E (z * x) = 0 → E (z * (y * (star v * v))) = 0 := fun z hz h => by
    rw [hy, mul_assoc x, ← mul_assoc z, hE.map_mul_right (mul_mem hz hx) (mul_mem hkN huN), h,
      zero_mul]
  have hpb : ∀ p ∈ Q, E (star p.1 * (y * (star v * v))) = 0 := fun p hp' => by
    refine hEz _ (star_mem (hQ1 p hp').1) ?_
    rw [← hBw ⟨p, hp'⟩, star_mul, mul_assoc,
      hE.map_mul_left (star_mem (hQ1 p hp').2.1) (mul_mem (star_mem hBM) hx), hxB, mul_zero]
  have hbb : star v * v = E (star (y * (star v * v)) * (y * (star v * v))) := by
    rw [star_mul, hu.isSelfAdjoint.star_eq, show star v * v * star y * (y * (star v * v)) =
      star v * v * (star y * y) * (star v * v) by simp only [mul_assoc],
      hE.map_mul_mul huN (mul_mem (star_mem hyM) hyM) huN, mul_assoc (star v) v, hvg,
      hu.isIdempotentElem.eq]
  have hmem : (y * (star v * v), v) ∈ Q := by
    refine hQ.2 (y := insert (y * (star v * v), v) Q) ⟨fun p hp' => ?_, fun p hp' q hq hpq => ?_⟩
      (Set.subset_insert _ _) (Set.mem_insert _ _)
    · rcases hp' with rfl | hp'
      · exact ⟨hbM, hvN, hu, hbb, fun m hm => hEz _ (star_mem (hS m hm)) (hxS m hm)⟩
      · exact hQ1 p hp'
    · rcases hp' with rfl | hp' <;> rcases hq with rfl | hq
      · exact absurd rfl hpq
      · refine ⟨?_, ?_⟩
        · have h1 := hE.map_star (mul_mem (star_mem (hQ1 q hq).1) hbM)
          rwa [hpb q hq, star_zero, star_mul, star_star] at h1
        · simpa using congrArg star (hpv q hq)
      · exact ⟨hpb p hp', hpv p hp'⟩
      · exact hQ2 p hp' q hq hpq
  have hvv : star v * v = 0 := hpv (y * (star v * v), v) hmem
  exact hv0 ((CStarRing.star_mul_self_eq_zero_iff v).mp hvv)

end FurtherNotions.kosakiIndex
