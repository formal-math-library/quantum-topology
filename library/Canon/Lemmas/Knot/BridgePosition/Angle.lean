/-
The angle parameter of a periodic function with standard profiles at two of its extrema.
-/
import Canon.Lemmas.Knot.StandardCap.Reparam
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The angle parameter between two standard extrema

Let `x` be periodic, `-cos (t - tq)` near `tq` and `cos (t - tP)` near `tP`, monotone between the
two and on a short interval on either side.  Then there is a change of parameter of the circle
after which `x` is the cosine on a range of parameters around `[π, 2π]`.

## Main results

* `Knot.BridgePosition.exists_periodic_eqOn`: a periodic smooth extension from an interval.
* `Knot.BridgePosition.exists_angle_reparam`: the change of parameter.
-/

open Set Filter
open scoped ContDiff Topology

namespace Knot

namespace BridgePosition

/-- A function that is smooth near an interval shorter than a period agrees on it with a smooth
periodic function. -/
theorem exists_periodic_eqOn {f : ℝ → ℝ} {a a' b' b : ℝ} (hab : b - a < 2 * Real.pi)
    (ha : a < a') (hab' : a' ≤ b') (hb : b' < b)
    (hf : ∀ t ∈ Ioo a b, ContDiffAt ℝ ∞ f t) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ Function.Periodic F (2 * Real.pi) ∧ EqOn F f (Icc a' b') := by
  have hπ := Real.pi_pos
  obtain ⟨m, hm⟩ : ∃ m, m = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨w', hw', hw'0, hw'w⟩ : ∃ w', (∀ t ∈ Icc a' b', |t - m| ≤ w') ∧ 0 ≤ w' ∧
      w' < (b - a) / 2 := by
    refine ⟨max (max (m - a') (b' - m)) 0, fun t ht => ?_, le_max_right _ _, ?_⟩
    · refine le_trans (abs_le.2 ⟨?_, ?_⟩) (le_max_left _ _)
      · linarith [ht.1, le_max_left (m - a') (b' - m)]
      · linarith [ht.2, le_max_right (m - a') (b' - m)]
    · exact max_lt (max_lt (by linarith) (by linarith)) (by linarith)
  obtain ⟨w, hww', hw⟩ := exists_between hw'w
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, χ = StandardCap.cutoff m w w' := ⟨_, rfl⟩
  obtain ⟨rep, hrep⟩ : ∃ rep : ℝ → ℝ,
      rep = toIcoMod (show 0 < 2 * Real.pi by positivity) (m - Real.pi) := ⟨_, rfl⟩
  have hrepmem : ∀ t, rep t ∈ Ico (m - Real.pi) (m - Real.pi + 2 * Real.pi) := fun t =>
    hrep ▸ toIcoMod_mem_Ico _ _ t
  refine ⟨fun t => χ t * f (rep t), ?_, fun t => ?_, fun t ht => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    obtain ⟨k, hk⟩ : ∃ k : ℤ, rep t = t - k * (2 * Real.pi) :=
      ⟨toIcoDiv (show 0 < 2 * Real.pi by positivity) (m - Real.pi) t, by
        rw [hrep, toIcoMod]
        simp⟩
    by_cases hin : rep t ∈ Ioo a b
    · have hint : rep t ∈ Ioo (m - Real.pi) (m - Real.pi + 2 * Real.pi) :=
        ⟨by linarith [hin.1], by linarith [hin.2]⟩
      have hev : rep =ᶠ[𝓝 t] fun s => s - k * (2 * Real.pi) := by
        filter_upwards [(continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (show Ioo (m - Real.pi) (m - Real.pi + 2 * Real.pi) ∈ 𝓝 (id t - k * (2 * Real.pi)) by
            rw [id_eq, ← hk]
            exact isOpen_Ioo.mem_nhds hint)] with s hs
        rw [hrep, toIcoMod_eq_iff]
        exact ⟨Ioo_subset_Ico_self hs, k, by simp⟩
      have hsub : ContDiffAt ℝ ∞ (fun s : ℝ => f (s - k * (2 * Real.pi))) t :=
        ContDiffAt.comp t (hk ▸ hf _ hin) (contDiffAt_id.sub contDiffAt_const)
      refine (hχ ▸ StandardCap.contDiff_cutoff m w w').contDiffAt.mul
        (hsub.congr_of_eventuallyEq ?_)
      filter_upwards [hev] with s hs
      rw [hs]
    · have hcos : Real.cos (t - m) < Real.cos w := by
        rw [show t - m = rep t - m + k * (2 * Real.pi) by linarith, Real.cos_add_int_mul_two_pi,
          ← Real.cos_abs (rep t - m)]
        refine Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (abs_le.2 ⟨?_, ?_⟩) ?_
        · linarith [(hrepmem t).1]
        · linarith [(hrepmem t).2]
        · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hin
          rcases hin with h | h
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
          · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(Real.continuous_cos.comp
        (continuous_id.sub continuous_const)).continuousAt.eventually (gt_mem_nhds hcos)] with s hs
      have hwπ : Real.cos w < Real.cos w' :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hw'0 (by linarith) hww'
      have hs' : Real.cos (s - m) - Real.cos w ≤ 0 := sub_nonpos.2 (le_of_lt hs)
      have hden : 0 ≤ Real.cos w' - Real.cos w := by linarith
      rw [hχ, StandardCap.cutoff, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hs' hden), zero_mul]
  · simp only [hχ, hrep, StandardCap.periodic_cutoff m w w' t, toIcoMod_add_right]
  · simp only
    rw [hχ, StandardCap.cutoff_eq_one hw'0 hww' (by linarith) (hw' t ht), one_mul, hrep,
      (toIcoMod_eq_self _).2 ⟨by linarith [ht.1], by linarith [ht.2]⟩]

/-- The arc cosine of the cosine of a small angle is its absolute value. -/
theorem arccos_cos_abs {u : ℝ} (hu : |u| ≤ Real.pi) : Real.arccos (Real.cos u) = |u| := by
  rw [← Real.cos_abs, Real.arccos_cos (abs_nonneg u) hu]

/-- The angle branch: `arccos x`, `2π - arccos x` and `2π + arccos x` on the three intervals. -/
noncomputable def angleBranch (x : ℝ → ℝ) (tq tP t : ℝ) : ℝ :=
  if t ≤ tq then Real.arccos (x t)
  else if t ≤ tP then 2 * Real.pi - Real.arccos (x t) else 2 * Real.pi + Real.arccos (x t)

section Branch

variable {x : ℝ → ℝ} {a b tq tP : ℝ}

/-- Near the minimum the branch is linear. -/
theorem angleBranch_eventuallyEq_min (hqP : tq < tP)
    (hq : ∀ᶠ t in 𝓝 tq, x t = -Real.cos (t - tq)) :
    angleBranch x tq tP =ᶠ[𝓝 tq] fun t => Real.pi + (t - tq) := by
  have hπ := Real.pi_pos
  filter_upwards [hq, Ioo_mem_nhds (show tq - Real.pi < tq by linarith)
    (show tq < tq + Real.pi by linarith), Iio_mem_nhds hqP] with t ht ht' htP
  have hu : |t - tq| ≤ Real.pi := abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  simp only [angleBranch, ht, Real.arccos_neg, arccos_cos_abs hu]
  split_ifs with h1 h2
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_pos (by linarith [not_le.1 h1])]
    ring
  · exact absurd (le_of_lt htP) h2

/-- Near the maximum the branch is linear. -/
theorem angleBranch_eventuallyEq_max (hqP : tq < tP)
    (hP : ∀ᶠ t in 𝓝 tP, x t = Real.cos (t - tP)) :
    angleBranch x tq tP =ᶠ[𝓝 tP] fun t => 2 * Real.pi + (t - tP) := by
  have hπ := Real.pi_pos
  filter_upwards [hP, Ioo_mem_nhds (show tP - Real.pi < tP by linarith)
    (show tP < tP + Real.pi by linarith), Ioi_mem_nhds hqP] with t ht ht' htq
  have hu : |t - tP| ≤ Real.pi := abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  simp only [angleBranch, ht, arccos_cos_abs hu]
  split_ifs with h1 h2
  · exact absurd h1 (not_le.2 htq)
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_pos (by linarith [not_le.1 h2])]

/-- The branch is smooth with positive derivative, and its cosine is `x`. -/
theorem angleBranch_spec (hxs : ContDiff ℝ ∞ x) (haq : a < tq) (hqP : tq < tP) (hPb : tP < b)
    (hxa : x a < 1) (hxb : -1 < x b)
    (hq : ∀ᶠ t in 𝓝 tq, x t = -Real.cos (t - tq)) (hP : ∀ᶠ t in 𝓝 tP, x t = Real.cos (t - tP))
    (h₁ : ∀ t ∈ Ico a tq, deriv x t < 0) (h₂ : ∀ t ∈ Ioo tq tP, 0 < deriv x t)
    (h₃ : ∀ t ∈ Ioc tP b, deriv x t < 0) :
    ∀ t ∈ Ioo a b, ContDiffAt ℝ ∞ (angleBranch x tq tP) t ∧
      0 < deriv (angleBranch x tq tP) t ∧ Real.cos (angleBranch x tq tP t) = x t := by
  have hπ := Real.pi_pos
  have hxq : x tq = -1 := by simpa using hq.self_of_nhds
  have hxP : x tP = 1 := by simpa using hP.self_of_nhds
  have m₁ : StrictAntiOn x (Icc a tq) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hxs.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact h₁ t (Ioo_subset_Ico_self ht)
  have m₂ : StrictMonoOn x (Icc tq tP) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hxs.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact h₂ t ht
  have m₃ : StrictAntiOn x (Icc tP b) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hxs.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact h₃ t (Ioo_subset_Ioc_self ht)
  intro t ht
  rcases eq_or_ne t tq with rfl | hne
  · have h := angleBranch_eventuallyEq_min hqP hq
    refine ⟨(contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq h,
      ?_, ?_⟩
    · rw [h.deriv_eq, deriv_const_add, deriv_sub_const, deriv_id'']
      exact one_pos
    · rw [h.self_of_nhds, hxq]
      simp
  rcases eq_or_ne t tP with rfl | hne'
  · have h := angleBranch_eventuallyEq_max hqP hP
    refine ⟨(contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq h,
      ?_, ?_⟩
    · rw [h.deriv_eq, deriv_const_add, deriv_sub_const, deriv_id'']
      exact one_pos
    · rw [h.self_of_nhds, hxP]
      simp
  -- away from the two extrema the value is strictly between `-1` and `1`
  have hx1 : -1 < x t ∧ x t < 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h4 := m₁ ⟨ht.1.le, h.le⟩ (right_mem_Icc.2 haq.le) h
      have h5 := m₁ (left_mem_Icc.2 haq.le) ⟨ht.1.le, h.le⟩ ht.1
      constructor <;> linarith
    rcases lt_or_gt_of_ne hne' with h' | h'
    · have h4 := m₂ (left_mem_Icc.2 hqP.le) ⟨h.le, h'.le⟩ h
      have h5 := m₂ ⟨h.le, h'.le⟩ (right_mem_Icc.2 hqP.le) h'
      constructor <;> linarith
    · have h4 := m₃ (left_mem_Icc.2 hPb.le) ⟨h'.le, ht.2.le⟩ h'
      have h5 := m₃ ⟨h'.le, ht.2.le⟩ (right_mem_Icc.2 hPb.le) ht.2
      constructor <;> linarith
  have hac : ContDiffAt ℝ ∞ (fun t => Real.arccos (x t)) t :=
    (Real.contDiffAt_arccos hx1.1.ne' hx1.2.ne).comp t hxs.contDiffAt
  have hs : 0 < Real.sin (Real.arccos (x t)) := by
    rw [Real.sin_arccos]
    exact Real.sqrt_pos.2 (by nlinarith [hx1.1, hx1.2])
  have hd := (hac.differentiableAt (by simp)).hasDerivAt
  have hcx : Real.cos (Real.arccos (x t)) = x t := Real.cos_arccos hx1.1.le hx1.2.le
  have hkey : -Real.sin (Real.arccos (x t)) * deriv (fun t => Real.arccos (x t)) t =
      deriv x t := by
    refine hd.cos.unique (((hxs.differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq ?_)
    filter_upwards [hxs.continuous.continuousAt.eventually (Ioo_mem_nhds hx1.1 hx1.2)] with s hs
    exact Real.cos_arccos hs.1.le hs.2.le
  rcases lt_or_gt_of_ne hne with h | h
  · have hev : angleBranch x tq tP =ᶠ[𝓝 t] fun t => Real.arccos (x t) := by
      filter_upwards [Iio_mem_nhds h] with s hs'
      exact if_pos (le_of_lt hs')
    refine ⟨hac.congr_of_eventuallyEq hev, ?_, by rw [hev.self_of_nhds, hcx]⟩
    rw [hev.deriv_eq]
    have := h₁ t ⟨ht.1.le, h⟩
    nlinarith
  rcases lt_or_gt_of_ne hne' with h' | h'
  · have hev : angleBranch x tq tP =ᶠ[𝓝 t] fun t => 2 * Real.pi - Real.arccos (x t) := by
      filter_upwards [Ioo_mem_nhds h h'] with s hs'
      simp only [angleBranch, if_neg (not_le.2 hs'.1), if_pos hs'.2.le]
    refine ⟨(contDiffAt_const.sub hac).congr_of_eventuallyEq hev, ?_,
      by rw [hev.self_of_nhds, Real.cos_two_pi_sub, hcx]⟩
    rw [hev.deriv_eq, deriv_const_sub]
    have := h₂ t ⟨h, h'⟩
    nlinarith
  · have hev : angleBranch x tq tP =ᶠ[𝓝 t] fun t => 2 * Real.pi + Real.arccos (x t) := by
      filter_upwards [Ioi_mem_nhds h'] with s hs'
      simp only [angleBranch, if_neg (not_le.2 (lt_trans hqP (mem_Ioi.1 hs'))),
        if_neg (not_le.2 (mem_Ioi.1 hs'))]
    refine ⟨(contDiffAt_const.add hac).congr_of_eventuallyEq hev, ?_,
      by
        rw [hev.self_of_nhds]
        simp only
        rw [add_comm, Real.cos_add_two_pi, hcx]⟩
    rw [hev.deriv_eq, deriv_const_add]
    have := h₃ t ⟨h', ht.2.le⟩
    nlinarith

end Branch

/-- **The angle parameter.**  A change of parameter of the circle after which `x` is the cosine
between the parameters of its values `-13/20` before the minimum and `-7/25` after the maximum. -/
theorem exists_angle_reparam {x : ℝ → ℝ} (hxs : ContDiff ℝ ∞ x) {a a' tq tP b' b : ℝ}
    (hab : b - a < 2 * Real.pi) (ha : a < a') (haq : a' < tq) (hqP : tq < tP) (hPb : tP < b')
    (hb : b' < b) (hxa : x a < 1) (hxb : -1 < x b) (hxa' : x a' = -(13 / 20))
    (hxb' : x b' = -(7 / 25))
    (hq : ∀ᶠ t in 𝓝 tq, x t = -Real.cos (t - tq)) (hP : ∀ᶠ t in 𝓝 tP, x t = Real.cos (t - tP))
    (h₁ : ∀ t ∈ Ico a tq, deriv x t < 0) (h₂ : ∀ t ∈ Ioo tq tP, 0 < deriv x t)
    (h₃ : ∀ t ∈ Ioc tP b, deriv x t < 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
      φ (Real.arccos (-(13 / 20))) = a' ∧ φ Real.pi = tq ∧ φ (2 * Real.pi) = tP ∧
      φ (2 * Real.pi + Real.arccos (-(7 / 25))) = b' ∧
      ∀ s ∈ Icc (Real.arccos (-(13 / 20))) (2 * Real.pi + Real.arccos (-(7 / 25))),
        x (φ s) = Real.cos s := by
  have hπ := Real.pi_pos
  have hspec := angleBranch_spec hxs (ha.trans haq) hqP (hPb.trans hb) hxa hxb hq hP h₁ h₂ h₃
  obtain ⟨a₁, ha₁, ha₁x⟩ : ∃ a₁ ∈ Ioo a a', x a₁ < -(1 / 2) :=
    (((hxs.continuous.continuousAt.eventually (gt_mem_nhds (show x a' < -(1 / 2) by linarith))
      ).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ha)).exists.imp fun _ h => ⟨h.2, h.1⟩
  obtain ⟨b₁, hb₁, hb₁x⟩ : ∃ b₁ ∈ Ioo b' b, -(1 / 2) < x b₁ :=
    (((hxs.continuous.continuousAt.eventually (lt_mem_nhds (show -(1 / 2) < x b' by linarith))
      ).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hb)).exists.imp fun _ h => ⟨h.2, h.1⟩
  obtain ⟨a₂, ha₂, ha₂'⟩ := exists_between ha₁.1
  obtain ⟨b₂, hb₂', hb₂⟩ := exists_between hb₁.2
  obtain ⟨θ, hθs, hθper, hθ⟩ := exists_periodic_eqOn hab ha₂
    (show a₂ ≤ b₂ by linarith [ha₁.2, hb₁.1]) hb₂ fun t ht => (hspec t ht).1
  have hev : ∀ t ∈ Icc a₁ b₁, θ =ᶠ[𝓝 t] angleBranch x tq tP := fun t ht => by
    filter_upwards [Icc_mem_nhds (show a₂ < t by linarith [ht.1])
      (show t < b₂ by linarith [ht.2])] with s hs using hθ hs
  have hin : ∀ t ∈ Icc a₁ b₁, t ∈ Ioo a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos : ∀ t ∈ Icc a₁ b₁, 0 < deriv θ t := fun t ht => by
    rw [(hev t ht).deriv_eq]
    exact (hspec t (hin t ht)).2.1
  have hval : ∀ t ∈ Icc a₁ b₁, θ t = angleBranch x tq tP t := fun t ht => (hev t ht).self_of_nhds
  have hθa₁ : θ a₁ = Real.arccos (x a₁) := by
    rw [hval a₁ ⟨le_rfl, by linarith [ha₁.2, hb₁.1]⟩, angleBranch, if_pos (by linarith [ha₁.2])]
  have hθb₁ : θ b₁ = 2 * Real.pi + Real.arccos (x b₁) := by
    rw [hval b₁ ⟨by linarith [ha₁.2, hb₁.1], le_rfl⟩, angleBranch,
      if_neg (by linarith [hb₁.1]), if_neg (by linarith [hb₁.1])]
  have hrange : θ b₁ - θ a₁ < 2 * Real.pi := by
    have hxa₁ : -1 ≤ x a₁ := by
      rw [← (hspec a₁ ⟨ha₁.1, by linarith [ha₁.2]⟩).2.2]
      exact Real.neg_one_le_cos _
    have hxb₁ : x b₁ ≤ 1 := by
      rw [← (hspec b₁ ⟨by linarith [hb₁.1], hb₁.2⟩).2.2]
      exact Real.cos_le_one _
    have := Real.arccos_lt_arccos hxa₁ (show x a₁ < x b₁ by linarith) hxb₁
    linarith
  obtain ⟨φ, hφs, hφpos, hφper, hφ⟩ := StandardCap.exists_reparam hθs hθper
    (show b₁ - a₁ < 2 * Real.pi by linarith [ha₁.1, hb₁.2]) ha₁.2 (by linarith) hb₁.1 hpos hrange
  have hmono : StrictMonoOn θ (Icc a₁ b₁) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hθs.continuous.continuousOn fun t ht => hpos t (interior_subset ht)
  have hsub : Icc a' b' ⊆ Icc a₁ b₁ := Icc_subset_Icc ha₁.2.le hb₁.1.le
  have hA : θ a' = Real.arccos (-(13 / 20)) := by
    rw [hval a' (hsub ⟨le_rfl, by linarith⟩), angleBranch, if_pos haq.le, hxa']
  have hB : θ b' = 2 * Real.pi + Real.arccos (-(7 / 25)) := by
    rw [hval b' (hsub ⟨by linarith, le_rfl⟩), angleBranch, if_neg (by linarith),
      if_neg (by linarith), hxb']
  have hinv : ∀ t ∈ Icc a' b', φ (θ t) = t := by
    intro t ht
    have hmem : θ t ∈ Icc (θ a') (θ b') :=
      ⟨hmono.monotoneOn (hsub ⟨le_rfl, by linarith⟩) (hsub ht) ht.1,
        hmono.monotoneOn (hsub ht) (hsub ⟨by linarith, le_rfl⟩) ht.2⟩
    obtain ⟨h4, h5⟩ := hφ _ hmem
    exact hmono.injOn (hsub h4) (hsub ht) h5
  refine ⟨φ, hφs, hφpos, hφper, hA ▸ hinv a' ⟨le_rfl, by linarith⟩, ?_, ?_,
    hB ▸ hinv b' ⟨by linarith, le_rfl⟩, fun s hs => ?_⟩
  · have h := hinv tq ⟨haq.le, by linarith⟩
    rw [hval tq (hsub ⟨haq.le, by linarith⟩),
      (angleBranch_eventuallyEq_min hqP hq).self_of_nhds] at h
    simpa using h
  · have h := hinv tP ⟨by linarith, hPb.le⟩
    rw [hval tP (hsub ⟨by linarith, hPb.le⟩),
      (angleBranch_eventuallyEq_max hqP hP).self_of_nhds] at h
    simpa using h
  · rw [← hA, ← hB] at hs
    obtain ⟨h4, h5⟩ := hφ s hs
    rw [← (hspec _ (hin _ (hsub h4))).2.2, ← hval _ (hsub h4), h5]

end BridgePosition

end Knot
