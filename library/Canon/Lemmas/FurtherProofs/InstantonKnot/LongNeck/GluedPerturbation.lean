/-
Perturbations of connections which are glued on a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Perturbation

/-!
# Perturbations of glued connections

A perturbation on a manifold with a long neck only depends on the slices of the neck, and on a slice
the weights of the two halves are constant.  So the perturbation of a glued connection is glued from
the perturbations of its parts, up to the square of their difference on the neck.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsGluedPerturbation.enorm_toFun_glue_sub_le`: the
  perturbation of a glued connection.
* `FurtherProofs.InstantonKnot.LongNeck.IsGluedPerturbation.enorm_deriv_glue_sub_le`: its
  derivative.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open PropertyP (FormSpace neckLeft neckLeft_eq_zero neckLeft_eq_one)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

section Slices

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  (X : LongNeck T' s T'' s' T r) {x z : L} {y w : M}

/-- The weights are constant on the slices. -/
private theorem weight_eq_weight
    (h : max (-r) (min r (X.time w)) = max (-r) (min r (X.time y))) : X.weight w = X.weight y := by
  have h1 (t : ℝ) : neckLeft (max (-r) (min r t) / r) = neckLeft (t / r) := by
    rcases le_total t (-r) with h2 | h2
    · rw [min_eq_right (by linarith [X.pos]), max_eq_left h2,
        neckLeft_eq_one (by rw [div_le_iff₀ X.pos]; linarith [X.pos]),
        neckLeft_eq_one (by rw [div_le_iff₀ X.pos]; linarith [X.pos])]
    · rcases le_total t r with h3 | h3
      · rw [min_eq_right h3, max_eq_right h2]
      · rw [min_eq_left h3, max_eq_right (by linarith [X.pos]),
          neckLeft_eq_zero (by rw [le_div_iff₀ X.pos]; linarith [X.pos]),
          neckLeft_eq_zero (by rw [le_div_iff₀ X.pos]; linarith [X.pos])]
  rw [weight, weight, ← h1, h, h1]

/-- Slices of the left half are slices of the manifold. -/
private theorem slice_left (hx : s x < 2 * r) (hz : max 0 (s z) = max 0 (s x)) :
    s z < 2 * r ∧ max (-r) (min r (X.time (X.left z))) = max (-r) (min r (X.time (X.left x))) := by
  have h1 : s z < 2 * r :=
    (le_max_right 0 _).trans_lt (hz.trans_lt (max_lt (by linarith [X.pos]) hx))
  have h2 (t : ℝ) : max (-r) (t - r) = max 0 t - r := by rw [← max_sub_sub_right, zero_sub]
  refine ⟨h1, ?_⟩
  rw [X.isNeckHalf_left.apply_eq z h1, X.isNeckHalf_left.apply_eq x hx, min_eq_right (by linarith),
    min_eq_right (by linarith), h2, h2, hz]

/-- The weight of a half vanishes on the other side of the neck only. -/
private theorem weight_ne_zero (hy : X.time y < r / 2) : X.weight y ≠ 0 := by
  refine pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
  · exact (neg_lt_zero.2 Real.pi_div_two_pos).trans_le
      (mul_nonneg Real.pi_div_two_pos.le (Real.smoothTransition.nonneg _))
  · refine mul_lt_of_lt_one_right Real.pi_div_two_pos (Real.smoothTransition.lt_one_of_lt_one ?_)
    have h1 : X.time y / r < 1 / 2 := by
      rw [div_lt_iff₀ X.pos]
      linarith
    linarith

private theorem enorm_weight_le (y : M) : ‖X.weight y‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ENNReal.ofReal_le_one, Real.norm_eq_abs, abs_of_nonneg (X.weight_nonneg y)]
  exact X.weight_le_one y

end Slices

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [CompleteSpace E'] [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] [CompleteSpace E''] [MeasurableSpace R] [BorelSpace R]
  {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {X : LongNeck T' s T'' s' T r} {P : Perturbation F} {P' : Perturbation F'}
  {P'' : Perturbation F''} {a : L → FormSpace} {b : R → FormSpace}

namespace IsGluedPerturbation

variable (h : X.IsGluedPerturbation P P' P'')
include h

/-- Connections which agree with a connection on the left half on a slice. -/
private theorem toFun_eq {A : M → FormSpace} (hA : F.IsConnection A) (ha : F'.IsConnection a)
    {y : M} (hy : X.time y < r) (hAa : ∀ z, max (-r) (min r (X.time z)) =
      max (-r) (min r (X.time y)) → A z = a (X.left.symm z)) :
    P.toFun A y = P'.toFun a (X.left.symm y) := by
  have h1 : y ∈ X.left.target := by rwa [X.isNeckHalf_left.target_eq]
  have h2 := X.left.map_target h1
  rw [← h.isCarriedBy_left.toFun_eq hA ha h2 fun z hz => ?_, X.left.right_inv h1]
  obtain ⟨h3, h4⟩ := X.slice_left (by rwa [X.isNeckHalf_left.source_eq] at h2) hz
  rw [X.left.right_inv h1] at h4
  rw [hAa _ h4, X.left.left_inv (by rwa [X.isNeckHalf_left.source_eq])]

/-- A connection on the manifold which agrees with a connection on the left half on a slice. -/
private theorem exists_isConnection (ha : F'.IsConnection a) {y : M} (hy : X.weight y ≠ 0) :
    ∃ A : M → FormSpace, F.IsConnection A ∧ ∀ z, max (-r) (min r (X.time z)) =
      max (-r) (min r (X.time y)) → A z = a (X.left.symm z) := by
  refine ⟨(X.weight y)⁻¹ • X.glue a (0 : R → FormSpace), (X.isConnection_glue
    h.isIdentification_left h.isIdentification_right ha
      QuaternionBundle.isConnection_zero).const_smul _, fun z hz => ?_⟩
  rw [Pi.smul_apply, glue, X.weight_eq_weight hz, Pi.zero_apply, smul_zero, add_zero,
    inv_smul_smul₀ hy]

private theorem toFun_glue_eq (ha : F'.IsConnection a) (hb : F''.IsConnection b) {y : M}
    (hy : X.swap.weight y = 0) : P.toFun (X.glue a b) y = P'.toFun a (X.left.symm y) := by
  have h1 (z) (hz : max (-r) (min r (X.time z)) = max (-r) (min r (X.time y))) :
      X.weight z = 1 ∧ X.swap.weight z = 0 := by
    have h2 := X.weight_eq_weight hz
    constructor <;> linarith [X.weight_add y, X.weight_add z]
  refine h.toFun_eq (X.isConnection_glue h.isIdentification_left h.isIdentification_right ha hb) ha
    ?_ fun z hz => by rw [glue, (h1 z hz).1, (h1 z hz).2, one_smul, zero_smul, add_zero]
  by_contra h2
  have h3 := X.weight_eq_zero (y := y) (by linarith [X.pos])
  linarith [(h1 y rfl).1]

/-- **The perturbation of a glued connection** is glued from the perturbations of its parts, up to
the square of their difference on the neck. -/
theorem enorm_toFun_glue_sub_le (ha : F'.IsConnection a) (hb : F''.IsConnection b) (y : M) :
    ‖P.toFun (X.glue a b) y - X.glue (P'.toFun a) (P''.toFun b) y‖ₑ ≤
      2 * P.majorant.toFun ({z | |X.time z| < r / 2}.indicator
        fun z => ‖a (X.left.symm z) - b (X.right.symm z)‖ₑ) y ^ 2 := by
  have hsum := X.weight_add y
  rcases eq_or_ne (X.swap.weight y) 0 with ht | ht
  · rw [h.toFun_glue_eq ha hb ht, glue, ht, zero_smul, add_zero, (by linarith : X.weight y = 1),
      one_smul, sub_self, enorm_zero]
    exact zero_le
  rcases eq_or_ne (X.weight y) 0 with hw | hw
  · have h1 := h.swap.toFun_glue_eq hb ha (y := y) (by simpa [weight] using hw)
    rw [swap_glue] at h1
    rw [h1, glue, hw, zero_smul, zero_add, (by linarith : X.swap.weight y = 1), one_smul]
    exact (congrArg enorm (sub_self _)).trans_le (by simp)
  have htime (z) (hz : max (-r) (min r (X.time z)) = max (-r) (min r (X.time y))) :
      |X.time z| < r / 2 := by
    have h1 := X.weight_eq_weight hz
    have h2 := X.weight_add z
    refine abs_lt.2 ⟨?_, not_le.1 fun h3 => hw (h1.symm.trans (X.weight_eq_zero h3))⟩
    by_contra h3
    have h4 := X.swap.weight_eq_zero (y := z) (by rw [swap_time]; linarith)
    exact ht (by linarith)
  obtain ⟨A, hA, hAa⟩ := h.exists_isConnection ha hw
  obtain ⟨B, hB, hBb⟩ := h.swap.exists_isConnection hb ht
  have hBb' (z) (hz : max (-r) (min r (X.time z)) = max (-r) (min r (X.time y))) :
      B z = b (X.right.symm z) :=
    hBb z (by rw [swap_time, swap_time, max_min_neg X.pos, max_min_neg X.pos, hz])
  have hy := abs_lt.1 (htime y rfl)
  have hD := hB.sub hA
  set t := X.swap.weight y
  have h1 : P.toFun (X.glue a b) y = P.toFun (A + t • (B - A)) y :=
    h.isLocalOver.toFun_eq (X.isConnection_glue h.isIdentification_left h.isIdentification_right ha
      hb) (hA.add (hD.const_smul t)) fun z hz => by
        have h2 := X.weight_eq_weight hz
        have h3 : X.swap.weight z = t := by linarith [X.weight_add z]
        rw [sub_eq_iff_eq_add'.1 (X.glue_sub a b z), h3, ← hAa z hz, ← hBb' z hz]
        rfl
  have h2 := h.toFun_eq hA ha (by linarith [X.pos]) hAa
  have h3 := h.swap.toFun_eq hB hb (by rw [swap_time]; linarith [X.pos]) hBb
  have h4 : P.toFun (X.glue a b) y - X.glue (P'.toFun a) (P''.toFun b) y =
      (P.toFun (A + t • (B - A)) y - P.toFun A y - P.deriv A (t • (B - A)) y) -
        t • (P.toFun (A + (B - A)) y - P.toFun A y - P.deriv A (B - A) y) := by
    rw [h1, sub_eq_iff_eq_add'.1 (X.glue_sub (P'.toFun a) (P''.toFun b) y), ← h2,
      show P''.toFun b (X.right.symm y) = P.toFun B y from h3.symm, P.deriv_smul t hA hD,
      add_sub_cancel, Pi.smul_apply]
    module
  have h5 : P.majorant.toFun (fun z => ‖(B - A) z‖ₑ) y =
      P.majorant.toFun ({z | |X.time z| < r / 2}.indicator
        fun z => ‖a (X.left.symm z) - b (X.right.symm z)‖ₑ) y :=
    h.isLocalOver _ _ y fun z hz => by
      rw [indicator_of_mem (by exact htime z hz), Pi.sub_apply, hAa z hz, hBb' z hz, enorm_sub_rev]
  have h6 : ‖t‖ₑ ≤ 1 := X.swap.enorm_weight_le y
  have h7 : P.majorant.toFun (fun z => ‖(t • (B - A)) z‖ₑ) y ≤
      P.majorant.toFun (fun z => ‖(B - A) z‖ₑ) y :=
    P.majorant.mono (fun z => by
      rw [Pi.smul_apply, enorm_smul]
      exact mul_le_of_le_one_left' h6) y
  rw [h4, ← h5, two_mul]
  refine enorm_sub_le.trans (add_le_add ((P.enorm_sub_le y hA (hD.const_smul t)).trans
    (pow_le_pow_left' h7 2)) ?_)
  rw [enorm_smul]
  exact (mul_le_of_le_one_left' h6).trans (P.enorm_sub_le y hA hD)

/-- **The derivative of the perturbation at a glued connection** agrees with that on the left half,
up to the difference of the two parts on the neck. -/
theorem enorm_deriv_glue_sub_le (ha : F'.IsConnection a) (hb : F''.IsConnection b)
    {c : M → FormSpace} {d : L → FormSpace} (hc : F.IsConnection c) (hd : F'.IsConnection d) {x : L}
    (hx : s x < 3 / 2 * r) (hcd : ∀ z, max 0 (s z) = max 0 (s x) → d z = c (X.left z)) :
    ‖P.deriv (X.glue a b) c (X.left x) - P'.deriv a d x‖ₑ ≤
      P.majorant.toFun ({z | |X.time z| < r / 2}.indicator
        fun z => ‖a (X.left.symm z) - b (X.right.symm z)‖ₑ) (X.left x) *
          P.majorant.toFun (fun z => ‖c z‖ₑ) (X.left x) := by
  have hx2 : s x < 2 * r := by linarith [X.pos]
  have hxj : x ∈ X.left.source := by rwa [X.isNeckHalf_left.source_eq]
  set y := X.left x
  have hy : X.time y < r / 2 := by
    rw [X.isNeckHalf_left.apply_eq x hx2]
    linarith
  have hw := X.weight_ne_zero hy
  obtain ⟨A, hA, hAa⟩ := h.exists_isConnection ha hw
  have hB := (X.isConnection_glue h.isIdentification_left h.isIdentification_right ha hb).sub hA
  have h1 : P.deriv A c y = P'.deriv a d x :=
    h.isCarriedBy_left.deriv_eq hA hc ha hd hxj (fun z hz => by
      obtain ⟨h3, h4⟩ := X.slice_left hx2 hz
      rw [hAa _ h4, X.left.left_inv (by rwa [X.isNeckHalf_left.source_eq])])
      fun z hz => (hcd z hz).symm
  have h2 := P.enorm_deriv_sub_le y hA hc hB
  rw [add_sub_cancel, h1] at h2
  refine h2.trans (mul_le_mul_left ?_ _)
  have h3 (z) (hz : max (-r) (min r (X.time z)) = max (-r) (min r (X.time y))) :
      ‖(X.glue a b - A) z‖ₑ ≤ {z | |X.time z| < r / 2}.indicator
        (fun z => ‖a (X.left.symm z) - b (X.right.symm z)‖ₑ) z := by
    have h4 : X.time z < r / 2 := not_le.1 fun h4 =>
      hw ((X.weight_eq_weight hz).symm.trans (X.weight_eq_zero h4))
    rw [Pi.sub_apply, hAa z hz]
    rcases le_or_gt (X.time z) (-(r / 2)) with h5 | h5
    · rw [X.glue_eq a b h5, sub_self, enorm_zero]
      exact zero_le
    · rw [indicator_of_mem (by exact abs_lt.2 ⟨h5, h4⟩), glue_sub, enorm_smul, enorm_sub_rev]
      exact mul_le_of_le_one_left' (X.swap.enorm_weight_le z)
  exact (h.isLocalOver _ _ y fun z hz => (inf_eq_left.2 (h3 z hz)).symm).trans_le
    (P.majorant.mono inf_le_right y)

end IsGluedPerturbation

end FurtherProofs.InstantonKnot.LongNeck
