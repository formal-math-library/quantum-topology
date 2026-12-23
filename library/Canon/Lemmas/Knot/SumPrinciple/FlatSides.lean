/-
The sides of the plane `x = 0` along a closed curve that crosses it at the parameters with
`cos t = 0`.
-/
import Canon.Lemmas.Knot.SumPrinciple.Glue
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Sides of the plane along a closed curve

A continuous `2π`-periodic function `f` that vanishes exactly at the parameters with `cos t = 0`
has a constant sign on each of the two halves `cos t < 0`, `cos t > 0` of the parameter circle.
If its derivative at `π / 2` is negative, the signs are those of `cos`
(`Knot.forall_neg_pos_of_deriv_neg`).

For a knot `k` of `ℝ³` and `f` its first coordinate this says that a knot which meets the plane
`x = 0` exactly at the parameters with `cos t = 0`, and crosses it there, has its two halves on
the two sides of the plane.  Two such knots that agree near the two crossings can then be cut
and glued crosswise (`Knot.exists_closures_of_transverse`).
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- A continuous `2π`-periodic real function that vanishes exactly at the parameters with
`cos t = 0` and has negative derivative at `π / 2` is negative where `cos t < 0` and positive
where `cos t > 0`. -/
theorem forall_neg_pos_of_deriv_neg {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (hzero : ∀ t, f t = 0 ↔ Real.cos t = 0)
    (hd : deriv f (Real.pi / 2) < 0) :
    (∀ t, Real.cos t < 0 → f t < 0) ∧ ∀ t, 0 < Real.cos t → 0 < f t := by
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hdiff : HasDerivAt f (deriv f (Real.pi / 2)) (Real.pi / 2) :=
    (differentiableAt_of_deriv_ne_zero hd.ne).hasDerivAt
  have hfz : f (Real.pi / 2) = 0 := (hzero _).2 Real.cos_pi_div_two
  have hslope : ∀ᶠ t in 𝓝[≠] (Real.pi / 2), slope f (Real.pi / 2) t < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 hdiff).eventually (gt_mem_nhds hd)
  -- a point on each side of `π / 2` where the sign is the expected one
  obtain ⟨a, haA, hfa⟩ : ∃ a ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2), f a < 0 := by
    have h1 : ∀ᶠ t in 𝓝[>] (Real.pi / 2), slope f (Real.pi / 2) t < 0 :=
      hslope.filter_mono (nhdsGT_le_nhdsNE _)
    have h2 : ∀ᶠ t in 𝓝[>] (Real.pi / 2), t ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
      Ioo_mem_nhdsGT (by linarith)
    obtain ⟨a, ha1, ha2⟩ := (h1.and h2).exists
    refine ⟨a, ha2, ?_⟩
    rw [slope_def_field, hfz, sub_zero] at ha1
    have hpos : 0 < a - Real.pi / 2 := sub_pos.2 ha2.1
    by_contra hnot
    exact absurd ha1 (not_lt.2 (div_nonneg (not_lt.1 hnot) hpos.le))
  obtain ⟨b, hbB, hfb⟩ : ∃ b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < f b := by
    have h1 : ∀ᶠ t in 𝓝[<] (Real.pi / 2), slope f (Real.pi / 2) t < 0 :=
      hslope.filter_mono (nhdsLT_le_nhdsNE _)
    have h2 : ∀ᶠ t in 𝓝[<] (Real.pi / 2), t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      Ioo_mem_nhdsLT (by linarith)
    obtain ⟨b, hb1, hb2⟩ := (h1.and h2).exists
    refine ⟨b, hb2, ?_⟩
    rw [slope_def_field, hfz, sub_zero] at hb1
    have hneg : b - Real.pi / 2 < 0 := sub_neg.2 hb2.2
    by_contra hnot
    exact absurd hb1 (not_lt.2 (div_nonneg_of_nonpos (not_lt.1 hnot) hneg.le))
  -- the sign is constant on each of the two intervals
  have hA : ∀ t ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2), f t < 0 := by
    intro t ht
    by_contra hnot
    have h0 : (0 : ℝ) ∈ Set.uIcc (f a) (f t) :=
      Set.mem_uIcc.2 (Or.inl ⟨hfa.le, not_lt.1 hnot⟩)
    obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc hf.continuousOn h0
    have hcA := Set.ordConnected_Ioo.uIcc_subset haA ht hc
    have hneg : Real.cos c < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hcA.1 (by linarith [hcA.2])
    exact hneg.ne ((hzero c).1 hfc)
  have hB : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < f t := by
    intro t ht
    by_contra hnot
    have h0 : (0 : ℝ) ∈ Set.uIcc (f b) (f t) :=
      Set.mem_uIcc.2 (Or.inr ⟨not_lt.1 hnot, hfb.le⟩)
    obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc hf.continuousOn h0
    have hcB := Set.ordConnected_Ioo.uIcc_subset hbB ht hc
    exact (Real.cos_pos_of_mem_Ioo hcB).ne' ((hzero c).1 hfc)
  -- every parameter is a point of one of the two intervals up to a multiple of the period
  have hshift : ∀ (c t : ℝ), toIcoMod h2π c t = t - toIcoDiv h2π c t * (2 * Real.pi) := by
    intro c t
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  have hcos : ∀ c t : ℝ, Real.cos (toIcoMod h2π c t) = Real.cos t := by
    intro c t
    rw [hshift, Real.cos_sub_int_mul_two_pi]
  have hfm : ∀ c t : ℝ, f (toIcoMod h2π c t) = f t := by
    intro c t
    rw [hshift]
    exact (hper.int_mul (toIcoDiv h2π c t)).sub_eq t
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hmem := toIcoMod_mem_Ico h2π (Real.pi / 2) t
    rw [← hfm (Real.pi / 2) t]
    rw [← hcos (Real.pi / 2) t] at ht
    refine hA _ ⟨?_, ?_⟩
    · rcases hmem.1.lt_or_eq with h | h
      · exact h
      · rw [← h, Real.cos_pi_div_two] at ht
        exact absurd ht (lt_irrefl 0)
    · by_contra hnot
      have h1 : 0 ≤ Real.cos (toIcoMod h2π (Real.pi / 2) t - 2 * Real.pi) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [not_lt.1 hnot], by linarith [hmem.2]⟩
      rw [Real.cos_sub_two_pi] at h1
      exact absurd ht (not_lt.2 h1)
  · have hmem := toIcoMod_mem_Ico h2π (-(Real.pi / 2)) t
    rw [← hfm (-(Real.pi / 2)) t]
    rw [← hcos (-(Real.pi / 2)) t] at ht
    refine hB _ ⟨?_, ?_⟩
    · rcases hmem.1.lt_or_eq with h | h
      · exact h
      · rw [← h, Real.cos_neg, Real.cos_pi_div_two] at ht
        exact absurd ht (lt_irrefl 0)
    · by_contra hnot
      have h1 : Real.cos (toIcoMod h2π (-(Real.pi / 2)) t) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hnot) (by linarith [hmem.2])
      exact absurd ht (not_lt.2 h1)

/-- A continuous `2π`-periodic real function that vanishes exactly at the parameters with
`cos t = 0` and has positive derivative at `π / 2` is positive where `cos t < 0` and negative
where `cos t > 0`. -/
theorem forall_pos_neg_of_deriv_pos {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (hzero : ∀ t, f t = 0 ↔ Real.cos t = 0)
    (hd : 0 < deriv f (Real.pi / 2)) :
    (∀ t, Real.cos t < 0 → 0 < f t) ∧ ∀ t, 0 < Real.cos t → f t < 0 := by
  have h := forall_neg_pos_of_deriv_neg (f := fun t => -f t) hf.neg (fun t => by simp [hper t])
    (fun t => by rw [neg_eq_zero, hzero]) (by rw [deriv.fun_neg]; linarith)
  exact ⟨fun t ht => neg_neg_iff_pos.1 (h.1 t ht), fun t ht => neg_pos.1 (h.2 t ht)⟩

variable {k w : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The first coordinate of a knot of `ℝ³` is a smooth function of the parameter. -/
theorem contDiff_apply_zero (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ContDiff ℝ ∞ fun t => (k 0 t) 0 :=
  (contDiff_euclidean.1 (k.contDiff 0)) 0

/-- The first coordinate of a knot of `ℝ³` is a periodic function of the parameter. -/
theorem periodic_apply_zero (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Periodic (fun t => (k 0 t) 0) (2 * Real.pi) := fun t => by
  show (k 0 (t + 2 * Real.pi)) 0 = (k 0 t) 0
  rw [k.periodic 0 t]

/-- Two knots that meet the plane `x = 0` exactly at the parameters with `cos t = 0`, agree near
these parameters and cross the plane at `π / 2` can be cut there and glued crosswise: the left
half of each, closed by the right half of the other, is a knot. -/
theorem exists_closures_of_transverse (k w : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {ε : ℝ}
    (hε : 0 < ε) (hkw : ∀ t, |Real.cos t| < ε → k 0 t = w 0 t)
    (hk : ∀ t, (k 0 t) 0 = 0 ↔ Real.cos t = 0) (hw : ∀ t, (w 0 t) 0 = 0 ↔ Real.cos t = 0)
    (hktr : deriv (fun s => (k 0 s) 0) (Real.pi / 2) ≠ 0) :
    ∃ κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then k 0 t else w 0 t) ∧
      ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then w 0 t else k 0 t := by
  have hev : (fun s => (w 0 s) 0) =ᶠ[𝓝 (Real.pi / 2)] fun s => (k 0 s) 0 := by
    have hopen : IsOpen {s : ℝ | |Real.cos s| < ε} :=
      isOpen_lt (continuous_abs.comp Real.continuous_cos) continuous_const
    filter_upwards [hopen.mem_nhds (show |Real.cos (Real.pi / 2)| < ε by
      rw [Real.cos_pi_div_two, abs_zero]; exact hε)] with s hs
    rw [hkw s hs]
  have hwd : deriv (fun s => (w 0 s) 0) (Real.pi / 2) = deriv (fun s => (k 0 s) 0) (Real.pi / 2) :=
    hev.deriv_eq
  have hkc := (contDiff_apply_zero k).continuous
  have hwc := (contDiff_apply_zero w).continuous
  have hkw' : ∀ t, |Real.cos t| < ε → w 0 t = k 0 t := fun t ht => (hkw t ht).symm
  have hk0 : ∀ t, Real.cos t ≤ 0 → ¬0 < Real.cos t := fun t ht => not_lt.2 ht
  rcases lt_or_gt_of_ne hktr with hd | hd
  · have hks := forall_neg_pos_of_deriv_neg hkc (periodic_apply_zero k) hk hd
    have hws := forall_neg_pos_of_deriv_neg hwc (periodic_apply_zero w) hw (by rw [hwd]; exact hd)
    have hkle : ∀ t, Real.cos t ≤ 0 → (k 0 t) 0 ≤ 0 := fun t ht => by
      rcases ht.lt_or_eq with h | h
      · exact (hks.1 t h).le
      · exact ((hk t).2 h).le
    have hwle : ∀ t, Real.cos t ≤ 0 → (w 0 t) 0 ≤ 0 := fun t ht => by
      rcases ht.lt_or_eq with h | h
      · exact (hws.1 t h).le
      · exact ((hw t).2 h).le
    obtain ⟨κ₁, hκ₁⟩ := exists_link_of_halves k w hε hkw fun s t hs ht h => by
      have h1 := hkle s hs
      have h2 := hws.2 t ht
      rw [h] at h1
      exact absurd h2 (not_lt.2 h1)
    obtain ⟨κ₂, hκ₂⟩ := exists_link_of_halves w k hε hkw' fun s t hs ht h => by
      have h1 := hwle s hs
      have h2 := hks.2 t ht
      rw [h] at h1
      exact absurd h2 (not_lt.2 h1)
    exact ⟨κ₁, κ₂, hκ₁, hκ₂⟩
  · have hks := forall_pos_neg_of_deriv_pos hkc (periodic_apply_zero k) hk hd
    have hws := forall_pos_neg_of_deriv_pos hwc (periodic_apply_zero w) hw (by rw [hwd]; exact hd)
    have hkle : ∀ t, Real.cos t ≤ 0 → 0 ≤ (k 0 t) 0 := fun t ht => by
      rcases ht.lt_or_eq with h | h
      · exact (hks.1 t h).le
      · exact ((hk t).2 h).ge
    have hwle : ∀ t, Real.cos t ≤ 0 → 0 ≤ (w 0 t) 0 := fun t ht => by
      rcases ht.lt_or_eq with h | h
      · exact (hws.1 t h).le
      · exact ((hw t).2 h).ge
    obtain ⟨κ₁, hκ₁⟩ := exists_link_of_halves k w hε hkw fun s t hs ht h => by
      have h1 := hkle s hs
      have h2 := hws.2 t ht
      rw [h] at h1
      exact absurd h2 (not_lt.2 h1)
    obtain ⟨κ₂, hκ₂⟩ := exists_link_of_halves w k hε hkw' fun s t hs ht h => by
      have h1 := hwle s hs
      have h2 := hks.2 t ht
      rw [h] at h1
      exact absurd h2 (not_lt.2 h1)
    exact ⟨κ₁, κ₂, hκ₁, hκ₂⟩

end Knot
