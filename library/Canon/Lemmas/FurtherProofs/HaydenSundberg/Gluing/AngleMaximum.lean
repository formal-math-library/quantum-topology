import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Angles of greatest volume near given ones

The dihedral angles of ideal tetrahedra with given sums at the edges have a total volume that is
strictly concave, tetrahedron by tetrahedron.  If at some angles its gradient is small on the
allowed changes, then angles of greatest volume lie near them, and there the logarithms of the
sines are combinations of the conditions: these are Lagrange multipliers.

## Main results

* `FurtherProofs.HaydenSundberg.norm_sq_le_cot`: the concavity for one tetrahedron.
* `FurtherProofs.HaydenSundberg.exists_critical_angles`.
-/

noncomputable section

open Real Set Hyperbolic

namespace FurtherProofs.HaydenSundberg

/-- Positive numbers with sum `π` are below `π`. -/
theorem lt_pi_of_sum_eq {θ : Fin 3 → ℝ} (hθ : ∀ q, 0 < θ q) (hsum : ∑ q, θ q = π) (q : Fin 3) :
    θ q < π := by
  rw [Fin.sum_univ_three] at hsum
  have h0 := hθ 0
  have h1 := hθ 1
  have h2 := hθ 2
  fin_cases q <;> simp <;> linarith

/-- The cotangent is below the inverse of the angle. -/
theorem cot_le_inv {x : ℝ} (h0 : 0 < x) (h1 : x < π) : cos x / sin x ≤ x⁻¹ := by
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  rw [div_le_iff₀ hs, inv_mul_eq_div, le_div_iff₀ h0]
  rcases le_or_gt (π / 2) x with h | h
  · have := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    nlinarith
  · have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
    have := (lt_tan h0 h).le
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at this
    linarith

/-- The products of the cotangents of the angles of a triangle have sum one. -/
theorem cot_mul_cot_add {x y z : ℝ} (hx : sin x ≠ 0) (hy : sin y ≠ 0) (hz : sin z ≠ 0)
    (h : x + y + z = π) :
    cos x / sin x * (cos y / sin y) + cos y / sin y * (cos z / sin z) +
      cos z / sin z * (cos x / sin x) = 1 := by
  have e : z = π - (x + y) := by linarith
  have hs : sin z = sin x * cos y + cos x * sin y := by rw [e, sin_pi_sub, sin_add]
  have hc : cos z = sin x * sin y - cos x * cos y := by rw [e, cos_pi_sub, cos_add]; ring
  have key : cos x * cos y * sin z + cos y * cos z * sin x + cos z * cos x * sin y =
      sin x * sin y * sin z := by
    rw [hs, hc]; ring
  field_simp
  linarith [key]

/-- Two cotangents of the angles of a triangle have positive sum. -/
theorem cot_add_cot_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x + y < π) :
    0 < cos x / sin x + cos y / sin y := by
  have hsx := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hsy := sin_pos_of_pos_of_lt_pi hy (by linarith)
  rw [div_add_div _ _ hsx.ne' hsy.ne', add_comm, ← sin_add]
  exact div_pos (sin_pos_of_pos_of_lt_pi (by linarith) h) (mul_pos hsx hsy)

/-- **Strict concavity of the volume of an ideal tetrahedron**: for changes of the three angles
with sum zero, the second derivative of the volume is bounded below in size. -/
theorem norm_sq_le_cot {θ w : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) (hθ : ∀ q, r ≤ θ q)
    (hsum : ∑ q, θ q = π) (hw : ∑ q, w q = 0) :
    r / 6 * ∑ q, w q ^ 2 ≤ ∑ q, w q * (w q * (cos (θ q) / sin (θ q))) := by
  have hpos := fun q => hr.trans_le (hθ q)
  have hlt := lt_pi_of_sum_eq hpos hsum
  have hs := fun q => (sin_pos_of_pos_of_lt_pi (hpos q) (hlt q)).ne'
  simp only [Fin.sum_univ_three] at hsum hw ⊢
  have hone := cot_mul_cot_add (hs 0) (hs 1) (hs 2) hsum
  have hle : ∀ q, cos (θ q) / sin (θ q) ≤ r⁻¹ := fun q =>
    (cot_le_inv (hpos q) (hlt q)).trans (inv_anti₀ hr (hθ q))
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  set A := cos (θ 0) / sin (θ 0)
  set B := cos (θ 1) / sin (θ 1)
  set C := cos (θ 2) / sin (θ 2)
  set Q := w 0 * (w 0 * A) + w 1 * (w 1 * B) + w 2 * (w 2 * C) with hQ
  have hw2 : w 2 = -w 0 - w 1 := by linarith
  have key : 2 * (A + B + C) * Q = (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (A * B + B * C + C * A) +
      ((A * w 0 - B * w 1) ^ 2 + (B * w 1 - C * w 2) ^ 2 + (C * w 2 - A * w 0) ^ 2) := by
    rw [hQ, hw2]; ring
  rw [hone, mul_one] at key
  have hS : 0 < A + B + C := by
    have h01 := cot_add_cot_pos (hpos 0) (hpos 1) (by linarith [hpos 2])
    have h12 := cot_add_cot_pos (hpos 1) (hpos 2) (by linarith [hpos 0])
    have h20 := cot_add_cot_pos (hpos 2) (hpos 0) (by linarith [hpos 1])
    linarith
  have hS' : A + B + C ≤ 3 * r⁻¹ := by linarith
  have hQ0 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ 2 * (A + B + C) * Q := by
    rw [key]; linarith [sq_nonneg (A * w 0 - B * w 1), sq_nonneg (B * w 1 - C * w 2),
      sq_nonneg (C * w 2 - A * w 0)]
  have hQ1 : 0 ≤ Q := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_pos_of_neg hS hneg, sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have hQ2 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ 6 * r⁻¹ * Q := by
    nlinarith [mul_le_mul_of_nonneg_right hS' hQ1]
  calc r / 6 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) ≤ r / 6 * (6 * r⁻¹ * Q) := by gcongr
    _ = Q := by field_simp

/-- The slope of the volume of a tetrahedron along a change of its angles decreases. -/
theorem sum_mul_log_sin_sub_ge {a w : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) (ha : ∀ q, 2 * r ≤ a q)
    (hsum : ∑ q, a q = π) (hw : ∑ q, w q = 0) (hwr : ∀ q, |w q| ≤ r) :
    r / 6 * ∑ q, w q ^ 2 ≤
      ∑ q, w q * log (2 * sin (a q + w q)) - ∑ q, w q * log (2 * sin (a q)) := by
  have hge : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, r ≤ a q + t * w q := fun t ht q => by
    have h1 : |t * w q| ≤ r := by
      rw [abs_mul, abs_of_nonneg ht.1]
      nlinarith [hwr q, abs_nonneg (w q), ht.2]
    linarith [ha q, neg_abs_le (t * w q)]
  have hsum' : ∀ t : ℝ, ∑ q, (a q + t * w q) = π := fun t => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hw, mul_zero, add_zero]
  have hsin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, sin (a q + t * w q) ≠ 0 := fun t ht q =>
    have hpos := fun q => hr.trans_le (hge t ht q)
    (sin_pos_of_pos_of_lt_pi (hpos q) (lt_pi_of_sum_eq hpos (hsum' t) q)).ne'
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => ∑ q, w q * log (2 * sin (a q + s * w q)))
      (∑ q, w q * (w q * (cos (a q + t * w q) / sin (a q + t * w q)))) t := fun t ht =>
    HasDerivAt.fun_sum fun q _ => (hasDerivAt_log_two_mul_sin_line (hsin t ht q)).const_mul _
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
    (fun s => ∑ q, w q * log (2 * sin (a q + s * w q))) _ one_pos
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => hd t ⟨ht.1.le, ht.2.le⟩
  have h := norm_sq_le_cot hr (hge t ⟨ht.1.le, ht.2.le⟩) (hsum' t) hw
  simp only [zero_mul, add_zero, one_mul, sub_zero, div_one] at he
  rwa [he] at h

/-- The volume along a line of angles has the logarithms of the sines as slope. -/
theorem hasDerivAt_sum_lobachevsky {ι : Type*} [Fintype ι] {b u : ι → Fin 3 → ℝ}
    (hb : ∀ i q, sin (b i q) ≠ 0) :
    HasDerivAt (fun t : ℝ => ∑ i, ∑ q, lobachevsky (b i q + t * u i q))
      (-∑ i, ∑ q, u i q * log (2 * sin (b i q))) 0 := by
  simp only [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun q _ => ?_
  simpa using hasDerivAt_lobachevsky_line (p := b i q) (d := u i q) (t := 0) (by simpa using hb i q)

/-- **Angles of greatest volume near given ones.** If at the angles `a` the logarithms of the
sines are nearly a combination of the conditions `A`, then they are exactly one at some positive
angles that satisfy the same conditions. -/
theorem exists_critical_angles {ι κ : Type*} [Fintype ι] [Fintype κ] (A : κ → ι → Fin 3 → ℝ)
    {a : ι → Fin 3 → ℝ} {μ : ι → ℝ} {l : κ → ℝ} {ε r : ℝ} (hr : 0 < r)
    (ha : ∀ i q, 2 * r ≤ a i q) (hsum : ∀ i, ∑ q, a i q = π)
    (hε : ∀ i q, |log (2 * sin (a i q)) - (μ i + ∑ e, l e * A e i q)| ≤ ε)
    (hsmall : 18 * Fintype.card ι * ε < r ^ 2) :
    ∃ (b : ι → Fin 3 → ℝ) (ν : ι → ℝ) (m : κ → ℝ), (∀ i q, 0 < b i q) ∧
      (∀ i, ∑ q, b i q = π) ∧
      (∀ e, ∑ i, ∑ q, A e i q * b i q = ∑ i, ∑ q, A e i q * a i q) ∧
      ∀ i q, log (2 * sin (b i q)) = ν i + ∑ e, m e * A e i q := by
  classical
  set V : (ι → Fin 3 → ℝ) → ℝ := fun w => ∑ i, ∑ q, lobachevsky (a i q + w i q) with hV
  set W : Set (ι → Fin 3 → ℝ) :=
    {w | (∀ i, ∑ q, w i q = 0) ∧ ∀ e, ∑ i, ∑ q, A e i q * w i q = 0} with hW
  set N : (ι → Fin 3 → ℝ) → ℝ := fun w => ∑ i, ∑ q, w i q ^ 2 with hN
  have hVc : Continuous V := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun q _ =>
    lobachevsky_continuous.comp (by fun_prop)
  have hNc : Continuous N := by fun_prop
  have hWc : IsClosed W := by
    simp only [hW, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun e => isClosed_eq (by fun_prop) continuous_const)
  have habs : ∀ w, N w ≤ r ^ 2 → ∀ i q, |w i q| ≤ r := fun w hw i q => by
    refine abs_le_of_sq_le_sq ?_ hr.le
    refine le_trans ?_ hw
    exact (Finset.single_le_sum (f := fun q => w i q ^ 2) (fun q _ => sq_nonneg _)
      (Finset.mem_univ q)).trans (Finset.single_le_sum (f := fun i => ∑ q, w i q ^ 2)
        (fun i _ => Finset.sum_nonneg fun q _ => sq_nonneg _) (Finset.mem_univ i))
  have hK : IsCompact (W ∩ {w | N w ≤ r ^ 2}) := by
    refine Metric.isCompact_of_isClosed_isBounded
      (hWc.inter (isClosed_le hNc continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ι → Fin 3 → ℝ)) (r := r)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
    exact fun i => (pi_norm_le_iff_of_nonneg hr.le).2 fun q => habs w hw.2 i q
  obtain ⟨w, ⟨hwW, hwN⟩, hmax⟩ := hK.exists_isMaxOn
    ⟨0, ⟨fun i => by simp, fun e => by simp⟩, by simp [hN, sq_nonneg]⟩ hVc.continuousOn
  set b : ι → Fin 3 → ℝ := fun i q => a i q + w i q with hb
  have hbr : ∀ i q, r ≤ b i q := fun i q => by
    linarith [ha i q, neg_abs_le (w i q), habs w hwN i q]
  have hbsum : ∀ i, ∑ q, b i q = π := fun i => by
    simp only [hb, Finset.sum_add_distrib, hsum, hwW.1 i, add_zero]
  have hbsin : ∀ i q, sin (b i q) ≠ 0 := fun i q =>
    have hpos := fun q => hr.trans_le (hbr i q)
    (sin_pos_of_pos_of_lt_pi (hpos q) (lt_pi_of_sum_eq hpos (hbsum i) q)).ne'
  have hder : ∀ u : ι → Fin 3 → ℝ, HasDerivAt (fun t : ℝ => V (w + t • u))
      (-∑ i, ∑ q, u i q * log (2 * sin (b i q))) 0 := fun u => by
    refine (hasDerivAt_sum_lobachevsky (u := u) hbsin).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    simp [hV, hb, add_assoc]
  have hline : ∀ u ∈ W, ∀ t : ℝ, w + t • u ∈ W := fun u hu t =>
    ⟨fun i => by simp [Finset.sum_add_distrib, hwW.1 i, ← Finset.mul_sum, hu.1 i], fun e => by
      have h1 := hwW.2 e
      have h2 := hu.2 e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, h1,
        mul_left_comm _ t, ← Finset.mul_sum, h2, mul_zero, add_zero]⟩
  have hlt : N w < r ^ 2 := by
    refine lt_of_le_of_ne hwN fun hNw => ?_
    have hneg : -w ∈ W := ⟨fun i => by simp [hwW.1 i], fun e => by
      simpa [Finset.sum_neg_distrib] using hwW.2 e⟩
    have hle : ∑ i, ∑ q, w i q * log (2 * sin (b i q)) ≤ 0 := by
      have hloc : IsLocalMaxOn (fun t : ℝ => V (w + t • -w)) (Icc 0 1) 0 := by
        refine IsMaxOn.localize fun t ht => ?_
        have hN' : N (w + t • -w) ≤ r ^ 2 := by
          have e : N (w + t • -w) = (1 - t) ^ 2 * N w := by
            simp only [hN, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
            simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
            ring
          rw [e, hNw]
          have : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          nlinarith [sq_nonneg r]
        simpa using hmax ⟨hline (-w) hneg t, hN'⟩
      have h := hloc.hasFDerivWithinAt_nonpos (y := (1 : ℝ))
        (hder (-w)).hasFDerivAt.hasFDerivWithinAt
        (mem_posTangentConeAt_of_segment_subset (by rw [zero_add, segment_eq_Icc zero_le_one]))
      simpa [Finset.sum_neg_distrib] using h
    have hgrow : r / 6 * N w ≤ ∑ i, ∑ q, w i q * log (2 * sin (b i q)) -
        ∑ i, ∑ q, w i q * log (2 * sin (a i q)) := by
      rw [hN, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ =>
        sum_mul_log_sin_sub_ge hr (ha i) (hsum i) (hwW.1 i) (habs w hwN i)
    have hcomb : ∑ i, ∑ q, w i q * (μ i + ∑ e, l e * A e i q) = 0 := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hwW.1, zero_mul,
        zero_add, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [← mul_zero (l e), ← hwW.2 e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hres : -(3 * Fintype.card ι * (r * ε)) ≤ ∑ i, ∑ q, w i q * log (2 * sin (a i q)) := by
      have e : ∑ i, ∑ q, w i q * log (2 * sin (a i q)) = ∑ i, ∑ q, w i q *
          (log (2 * sin (a i q)) - (μ i + ∑ e, l e * A e i q)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hcomb, sub_zero]
      rw [e, show -(3 * Fintype.card ι * (r * ε)) = ∑ _i : ι, ∑ _q : Fin 3, -(r * ε) by
        simp; ring]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q _ => ?_
      refine (neg_le_neg ?_).trans (neg_abs_le _)
      rw [abs_mul]
      exact mul_le_mul (habs w hwN i q) (hε i q) (abs_nonneg _) hr.le
    rw [hNw] at hgrow
    nlinarith
  have hzero : ∀ u ∈ W, ∑ i, ∑ q, u i q * log (2 * sin (b i q)) = 0 := fun u hu => by
    have hloc : IsLocalMax (fun t : ℝ => V (w + t • u)) 0 := by
      have hc : Continuous fun t : ℝ => N (w + t • u) := hNc.comp (by fun_prop)
      have hev : ∀ᶠ t : ℝ in nhds 0, N (w + t • u) < r ^ 2 :=
        hc.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
      filter_upwards [hev] with t ht
      simpa using hmax ⟨hline u hu t, ht.le⟩
    exact neg_eq_zero.1 (hloc.hasDerivAt_eq_zero (hder u))
  let P : ι → Fin 3 → (ι → Fin 3 → ℝ) →ₗ[ℝ] ℝ := fun i q =>
    (LinearMap.proj q : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.proj i
  have hP : ∀ i q u, P i q u = u i q := fun i q u => rfl
  let L : ι ⊕ κ → (ι → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim (fun i => ∑ q, P i q) fun e => ∑ i, ∑ q, A e i q • P i q
  let K : (ι → Fin 3 → ℝ) →ₗ[ℝ] ℝ := ∑ i, ∑ q, log (2 * sin (b i q)) • P i q
  have hspan : K ∈ Submodule.span ℝ (range L) := by
    refine mem_span_of_iInf_ker_le_ker fun u hu => ?_
    have hu' := fun j => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hu j)
    have h := hzero u ⟨fun i => by simpa [L, hP] using hu' (.inl i),
      fun e => by simpa [L, hP] using hu' (.inr e)⟩
    simpa [K, hP, mul_comm] using h
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hspan
  refine ⟨b, fun i => c (.inl i), fun e => c (.inr e), fun i q => hr.trans_le (hbr i q), hbsum,
    fun e => ?_, fun i q => ?_⟩
  · simp only [hb, mul_add, Finset.sum_add_distrib, hwW.2 e, add_zero]
  · have hF : ∀ F : ι → Fin 3 → ℝ,
        ∑ j, ∑ p, F j p * (Pi.single i (Pi.single q 1) : ι → Fin 3 → ℝ) j p = F i q := fun F => by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp),
        Finset.sum_eq_single q (fun p _ hp => by simp [hp]) (by simp)]
      simp
    have h1 : ∀ j, ∑ p, (Pi.single i (Pi.single q 1) : ι → Fin 3 → ℝ) j p =
        if j = i then 1 else 0 :=
      fun j => by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
    have h := LinearMap.congr_fun hc (Pi.single i (Pi.single q 1))
    simpa [K, L, hP, Fintype.sum_sum_type, hF, h1] using h.symm

end FurtherProofs.HaydenSundberg

end
