/-
Loops in a strip of a surface and over bridges.
-/
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopSystem
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopTime

/-!
# Loops over bridges

Arcs on a surface that begin and end on one edge of a strip are bridges.  From a point of the strip
near this edge a loop leads over each of them.  In the strip the loops bend towards the point, and
they meet nowhere else.

## Main definitions

* `FurtherProofs.ContactClass.IsBridges C x₀ x₁ h₀ m ξ`: the arcs `m` are bridges of the strip
  `C`.

## Main results

* `FurtherProofs.ContactClass.IsBridges.exists_isLoopSystem`: the loops.
-/

open Set Function Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- A curve followed by an immersion into a manifold is smooth and immersed. -/
theorem curve_comp_immersed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → X}
    {γ : ℝ → F} {s : ℝ} {v : F} (hf : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f (γ s))
    (hf' : Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f (γ s))) (hγ : ContDiffAt ℝ ∞ γ s)
    (hv : HasDerivAt γ v s) (h0 : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => f (γ s)) s ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => f (γ s)) s (1 : ℝ) ≠ 0 := by
  refine ⟨hf.comp s hγ.contMDiffAt, fun h => h0 ?_⟩
  have h2 := (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp s hv.hasFDerivAt.hasMFDerivAt
  rw [show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => f (γ s)) s = _ from h2.mfderiv] at h
  have h1 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f (γ s) ((1 : ℝ) • v) = 0 := h
  rw [one_smul] at h1
  exact hf' (h1.trans (map_zero _).symm)

/-- The arcs `m k` of a surface are *bridges* of the strip `C`: near their ends they run in it
from its edge of height `0`, along graphs over the height, and they meet neither it nor one another
elsewhere. -/
structure IsBridges {κ : Type*} (C : ℝ × ℝ → X) (x₀ x₁ h₀ : ℝ) (m : κ → ℝ → X)
    (ξ : κ × Bool → ℝ → ℝ) : Prop where
  isLocalDiffeomorphAt : ∀ p ∈ Ioo x₀ x₁ ×ˢ Ioo 0 h₀,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ C p
  injOn : InjOn C (Ioo x₀ x₁ ×ˢ Ioo 0 h₀)
  pos : 0 < h₀
  le_one : h₀ ≤ 1
  immersed : ∀ k, ∀ s ∈ Ioo (-1 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (m k) s ∧
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (m k) s (1 : ℝ) ≠ 0
  eq_of_eq : ∀ i k, ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, m i s = m k t → i = k ∧ s = t
  contDiffOn_foot : ∀ p, ContDiffOn ℝ ∞ (ξ p) (Ioo (-h₀) h₀)
  foot_mem : ∀ p, ∀ r ∈ Ioo 0 h₀, ξ p r ∈ Ioo x₀ x₁
  injective_foot : Injective fun p => ξ p 0
  apply_end : ∀ k, ∀ r ∈ Ioo 0 h₀,
    m k (r - 1) = C (ξ (k, false) r, r) ∧ m k (1 - r) = C (ξ (k, true) r, r)
  notMem : ∀ k s, |s| ≤ 1 - h₀ → m k s ∉ C '' (Ioo x₀ x₁ ×ˢ Ioo 0 h₀)

namespace IsBridges

variable {κ : Type*} {C : ℝ × ℝ → X} {x₀ x₁ h₀ : ℝ} {m : κ → ℝ → X} {ξ : κ × Bool → ℝ → ℝ}
  (h : IsBridges (E := E) C x₀ x₁ h₀ m ξ)
include h

/-- Near its ends a bridge is in the strip. -/
theorem apply_eq {k : κ} {s : ℝ} (hs : 1 - h₀ < |s|) (hs' : |s| < 1) :
    m k s = C (ξ (k, decide (0 < s)) (1 - |s|), 1 - |s|) := by
  rcases lt_or_ge 0 s with h0 | h0
  · rw [abs_of_pos h0] at hs hs' ⊢
    have h1 := (h.apply_end k (1 - s) ⟨sub_pos.2 hs', sub_lt_comm.1 hs⟩).2
    rw [sub_sub_cancel] at h1
    rw [h1, decide_eq_true h0]
  · rw [abs_of_nonpos h0] at hs hs' ⊢
    have h1 := (h.apply_end k (1 - -s) ⟨sub_pos.2 hs', sub_lt_comm.1 hs⟩).1
    rw [show 1 - -s - 1 = s from sub_eq_iff_eq_add'.2 (sub_neg_eq_add _ _)] at h1
    rw [h1, decide_eq_false h0.not_gt]

omit h in
/-- A number is given by its size and its sign. -/
theorem eq_of_abs_eq {s t : ℝ} (h1 : |s| = |t|) (h2 : decide (0 < s) = decide (0 < t)) : s = t := by
  rw [decide_eq_decide] at h2
  rcases lt_or_ge 0 s with h0 | h0
  · rwa [abs_of_pos h0, abs_of_pos (h2.1 h0)] at h1
  · rw [abs_of_nonpos h0, abs_of_nonpos (not_lt.1 fun h3 => h0.not_gt (h2.2 h3))] at h1
    linarith

/-- Different bridges have different places in the strip. -/
theorem foot_injective {r : ℝ} (hr : r ∈ Ioo 0 h₀) : Injective fun p => ξ p r := fun p q he => by
  have hr1 : r < 1 := hr.2.trans_le h.le_one
  have h1 : ∀ b : Bool, ∃ s : ℝ, |s| = 1 - r ∧ decide (0 < s) = b := fun b => by
    cases b
    · exact ⟨r - 1, by rw [abs_of_neg (sub_neg.2 hr1)]; exact neg_sub _ _, by simpa using hr1.le⟩
    · exact ⟨1 - r, abs_of_pos (sub_pos.2 hr1), by simpa using hr1⟩
  obtain ⟨s, hs, hsb⟩ := h1 p.2
  obtain ⟨t, ht, htb⟩ := h1 q.2
  have h2 := h.apply_eq (k := p.1) (s := s) ((sub_lt_sub_left hr.2 _).trans_eq hs.symm)
      (hs.trans_lt (sub_lt_self _ hr.1))
  have h3 := h.apply_eq (k := q.1) (s := t) ((sub_lt_sub_left hr.2 _).trans_eq ht.symm)
      (ht.trans_lt (sub_lt_self _ hr.1))
  rw [hs, hsb, sub_sub_cancel] at h2
  rw [ht, htb, sub_sub_cancel] at h3
  obtain ⟨h4, h5⟩ := h.eq_of_eq p.1 q.1 s (abs_lt.1 (hs.trans_lt (sub_lt_self _ hr.1))) t
    (abs_lt.1 (ht.trans_lt (sub_lt_self _ hr.1))) (by
      rw [h2, h3]
      exact congrArg (fun y => C (y, r)) he)
  exact Prod.ext h4 (by rw [← hsb, ← htb, h5])

/-- The places of the bridges stay apart near the edge. -/
theorem exists_apart [Finite κ] : ∃ h₁ ∈ Ioo 0 h₀, ∃ η > 0,
    (∀ p q, p ≠ q → 2 * η ≤ |ξ p 0 - ξ q 0|) ∧ ∀ p, ∀ r ∈ Icc 0 h₁, |ξ p r - ξ p 0| < η := by
  obtain ⟨η, hη, hη0⟩ : ∃ η : ℝ, (∀ p q, p ≠ q → 2 * η ≤ |ξ p 0 - ξ q 0|) ∧ 0 < η := by
    refine (((eventually_all.2 fun p => eventually_all.2 fun q => ?_).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    rcases eq_or_ne p q with rfl | hpq
    · exact Eventually.of_forall fun _ h1 => absurd rfl h1
    · have h1 : 0 < |ξ p 0 - ξ q 0| := abs_pos.2 (sub_ne_zero.2 fun h1 => hpq (h.injective_foot h1))
      filter_upwards [Iio_mem_nhds (half_pos h1)] with η hη _
      linarith [show η < |ξ p 0 - ξ q 0| / 2 from hη]
  have h0 : (0 : ℝ) ∈ Ioo (-h₀) h₀ := ⟨neg_lt_zero.2 h.pos, h.pos⟩
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p, |ξ p r - ξ p 0| < η := eventually_all.2 fun p => by
    have h2 := ((h.contDiffOn_foot p).continuousOn.continuousAt (Ioo_mem_nhds h0.1 h0.2))
    have h3 : Tendsto (fun r => |ξ p r - ξ p 0|) (𝓝 0) (𝓝 |ξ p 0 - ξ p 0|) :=
      (h2.sub continuousAt_const).abs
    rw [sub_self, abs_zero] at h3
    exact h3.eventually (gt_mem_nhds hη0)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min e h₀ / 2, ⟨half_pos (lt_min he h.pos), ?_⟩, η, hη0, hη, fun p r hr => hball ?_ p⟩
  · exact (half_lt_self (lt_min he h.pos)).trans_le (min_le_right e h₀)
  · rw [dist_zero_right, Real.norm_of_nonneg hr.1]
    linarith [hr.2, min_le_left e h₀, lt_min he h.pos]

/-- **The bend of the bridges.**  Near the edge they are bent to a point of the strip, which they
leave along straight lines. -/
theorem exists_bend [Finite κ] : ∃ h₁ ∈ Ioo 0 h₀, ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo 0 h₁,
    ∃ Y : κ × Bool → ℝ → ℝ, (∀ p, ContDiffOn ℝ ∞ (Y p) (Ioo (-h₀) h₀)) ∧
      (∀ p r, h₁ ≤ r → Y p r = ξ p r) ∧
      (∀ p, ∀ᶠ r in 𝓝 y, Y p r = x + (r - y) / (h₁ - y) * (ξ p y - x)) ∧
      (∀ p, ∀ r ∈ Ico y h₀, Y p r ∈ Ioo x₀ x₁) ∧ ∀ r ∈ Ioo y h₀, Injective fun p => Y p r := by
  obtain ⟨h₁, hh₁, η, hη, hpq, hball⟩ := h.exists_apart
  refine ⟨h₁, hh₁, fun x hx y hy => ?_⟩
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = (y + h₁) / 2 := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, χ = fun r => Real.smoothTransition ((r - r₁) / (h₁ - r₁)) :=
    ⟨_, rfl⟩
  have hr₁y : y < r₁ := by linarith [hy.2]
  have hr₁h : r₁ < h₁ := by linarith [hy.2]
  have hχs : ContDiff ℝ ∞ χ := hχ ▸ Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 : ∀ r ≤ r₁, χ r = 0 := fun r hr => by
    rw [hχ]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr)
      (by linarith))
  have hχ1 : ∀ r, h₁ ≤ r → χ r = 1 := fun r hr => by
    rw [hχ]
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (sub_le_sub hr le_rfl))
  have hχI : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1 := fun r => by
    rw [hχ]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun r => (1 - χ r) * ((r - y) / (h₁ - y)) + χ r := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : κ × Bool → ℝ → ℝ, Z = fun p r => (1 - χ r) * ξ p y + χ r * ξ p r :=
    ⟨_, rfl⟩
  have hφs : ContDiff ℝ ∞ φ := hφ ▸ ((contDiff_const.sub hχs).mul (by fun_prop)).add hχs
  have hφ1 : ∀ r, h₁ ≤ r → φ r = 1 := fun r hr => by
    rw [hφ]
    simp [hχ1 r hr]
  have hφI : ∀ r ∈ Icc y h₁, φ r ∈ Icc (0 : ℝ) 1 ∧ (y < r → 0 < φ r) := fun r hr => by
    have h1 : 0 ≤ (r - y) / (h₁ - y) := div_nonneg (sub_nonneg.2 hr.1) (by linarith [hy.2])
    have h2 : (r - y) / (h₁ - y) ≤ 1 := (div_le_one (by linarith [hy.2])).2 (sub_le_sub hr.2 le_rfl)
    obtain ⟨h3, h4⟩ := hχI r
    rw [hφ]
    refine ⟨⟨?_, ?_⟩, fun h5 => ?_⟩
    · have := mul_nonneg (sub_nonneg.2 h4) h1
      simp only
      linarith
    · have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h4)
      simp only
      linarith
    · have h6 : 0 < (r - y) / (h₁ - y) := div_pos (sub_pos.2 h5) (by linarith [hy.2])
      simp only
      rcases h3.eq_or_lt with h7 | h7
      · rw [← h7]
        linarith
      · have := mul_nonneg (sub_nonneg.2 h4) h1
        exact add_pos_of_nonneg_of_pos this h7
  have hyh : y ∈ Ioo 0 h₀ := ⟨hy.1, hy.2.trans hh₁.2⟩
  have hZm : ∀ p, ∀ r ∈ Ico y h₀, Z p r ∈ Ioo x₀ x₁ := fun p r hr => by
    obtain ⟨h3, h4⟩ := hχI r
    rw [hZ]
    exact (convex_Ioo x₀ x₁) (h.foot_mem p y hyh) (h.foot_mem p r ⟨hy.1.trans_le hr.1, hr.2⟩)
      (sub_nonneg.2 h4) h3 (sub_add_cancel _ _)
  have hZb : ∀ p, ∀ r ∈ Icc y h₁, |Z p r - ξ p 0| < η := fun p r hr => by
    obtain ⟨h3, h4⟩ := hχI r
    have h5 := hball p y ⟨hy.1.le, hy.2.le⟩
    have h6 := hball p r ⟨hy.1.le.trans hr.1, hr.2⟩
    rw [← Real.dist_eq, ← Metric.mem_ball] at h5 h6 ⊢
    rw [hZ]
    exact (convex_ball (ξ p 0) η) h5 h6 (sub_nonneg.2 h4) h3 (sub_add_cancel _ _)
  refine ⟨fun p r => x + φ r * (Z p r - x), fun p => ?_, fun p r hr => ?_, fun p => ?_,
    fun p r hr => ?_, fun r hr p q he => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (Z p) (Ioo (-h₀) h₀) := by
      rw [hZ]
      exact ((contDiff_const.sub hχs).mul contDiff_const).contDiffOn.add
        (hχs.contDiffOn.mul (h.contDiffOn_foot p))
    exact contDiffOn_const.add (hφs.contDiffOn.mul (h1.sub contDiffOn_const))
  · simp [hφ1 r hr, hZ, hχ1 r hr]
  · filter_upwards [Iio_mem_nhds hr₁y] with r hr
    simp [hφ, hZ, hχ0 r (le_of_lt hr)]
  · rcases le_total r h₁ with h1 | h1
    · obtain ⟨⟨h2, h3⟩, -⟩ := hφI r ⟨hr.1, h1⟩
      have := (convex_Ioo x₀ x₁) hx (hZm p r hr) (sub_nonneg.2 h3) h2 (sub_add_cancel _ _)
      simp only [smul_eq_mul] at this
      convert this using 1
      ring
    · change x + φ r * (Z p r - x) ∈ _
      rw [hφ1 r h1, one_mul, add_sub_cancel]
      exact hZm p r hr
  · simp only at he
    rcases le_total r h₁ with h1 | h1
    · by_contra hne
      have h2 := (hφI r ⟨hr.1.le, h1⟩).2 hr.1
      have h3 : Z p r = Z q r := by
        have := mul_left_cancel₀ h2.ne' (add_left_cancel he)
        linarith
      have h4 := abs_lt.1 (hZb p r ⟨hr.1.le, h1⟩)
      have h5 := abs_lt.1 (hZb q r ⟨hr.1.le, h1⟩)
      refine (hpq p q hne).not_gt (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [h4.1, h4.2, h5.1, h5.2]
    · have h2 : ∀ p, x + φ r * (Z p r - x) = ξ p r := fun p => by
        simp [hφ1 r h1, hZ, hχ1 r h1]
      rw [h2, h2] at he
      exact h.foot_injective ⟨hy.1.trans hr.1, hr.2⟩ he

/-- **Loops over bridges.**  From each point of the strip near its edge loops lead over the bridges,
in the strip no lower than the point. -/
theorem exists_isLoopSystem [Finite κ] {T : κ → ℝ × ℝ → X}
    (hT : ∀ k, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (T k) (1 / 2, 0))
    (hmT : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝 0, m k s = T k (1 / 2, c * s)) :
    ∃ h₁ ∈ Ioo 0 h₀, ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo 0 h₁, ∃ g χ a,
      IsLoopSystem (E := E) g (C (x, y)) χ a T ∧ ∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
        (∃ p ∈ Ioo x₀ x₁ ×ˢ Ico y h₁, g k u = C p) ∨
          ∃ s, |s| ≤ 1 - h₁ ∧ g k u = m k s ∧ (s = 0 → u = 1 / 2) := by
  obtain ⟨h₁, hh₁, hbend⟩ := h.exists_bend
  refine ⟨h₁, hh₁, fun x hx y hy => ?_⟩
  obtain ⟨Y, hYs, hY1, hY2, hY3, hY4⟩ := hbend x hx y hy
  have hle := h.le_one
  have hyh : y < h₀ := hy.2.trans hh₁.2
  -- the bent bridges
  obtain ⟨c, hc⟩ : ∃ c : κ → ℝ → X, c = fun k s => if |s| ≤ 1 - h₁ then m k s else
    C (Y (k, decide (0 < s)) (1 - |s|), 1 - |s|) := ⟨_, rfl⟩
  have hc1 : ∀ k s, |s| ≤ 1 - h₁ → c k s = m k s := fun k s hs => by
    rw [hc]
    exact if_pos hs
  have hc2 : ∀ k s, 1 - h₀ < |s| → c k s = C (Y (k, decide (0 < s)) (1 - |s|), 1 - |s|) :=
      fun k s hs => by
    by_cases h1 : |s| ≤ 1 - h₁
    · rw [hc1 k s h1, h.apply_eq hs (by linarith [hh₁.1]), hY1 _ _ (by linarith)]
    · rw [hc]
      exact if_neg h1
  -- they are defined a little beyond the point
  obtain ⟨ε, hε, hεy, hεY⟩ : ∃ ε > 0, ε < y ∧ ∀ p, ∀ r ∈ Ioo (y - ε) h₀, Y p r ∈ Ioo x₀ x₁ := by
    have h1 : ∀ᶠ r in 𝓝 y, ∀ p, Y p r ∈ Ioo x₀ x₁ := eventually_all.2 fun p =>
      ((hYs p).continuousOn.continuousAt (Ioo_mem_nhds (by linarith [hy.1]) hyh)).eventually
        (Ioo_mem_nhds (hY3 p y ⟨le_rfl, hyh⟩).1 (hY3 p y ⟨le_rfl, hyh⟩).2)
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min e y / 2, half_pos (lt_min he hy.1), ?_, fun p r hr => ?_⟩
    · linarith [min_le_right e y, lt_min he hy.1]
    · rcases lt_or_ge r y with h2 | h2
      · refine hball ?_ p
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith [hr.1, min_le_left e y, lt_min he hy.1]
      · exact hY3 p r ⟨h2, hr.2⟩
  have hc3 : ∀ k s, |s| < 1 - y + ε → ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (c k) s ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c k) s (1 : ℝ) ≠ 0 := fun k s hs => by
    rcases lt_or_ge |s| (1 - h₁) with h1 | h1
    · have h2 : c k =ᶠ[𝓝 s] m k := by
        filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h1)] with s' hs'
        exact hc1 k s' (le_of_lt hs')
      obtain ⟨h3, h4⟩ := h.immersed k s (abs_lt.1 (by linarith [hh₁.1]))
      exact ⟨h3.congr_of_eventuallyEq h2, by rwa [h2.mfderiv_eq]⟩
    · have hs0 : s ≠ 0 := fun h2 => by
        rw [h2, abs_zero] at h1
        linarith [hh₁.2]
      obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ᶠ s' in 𝓝 s, |s'| = σ * s' ∧
          decide (0 < s') = decide (0 < s) := by
        rcases hs0.lt_or_gt with h2 | h2
        · refine ⟨-1, by norm_num, ?_⟩
          filter_upwards [Iio_mem_nhds h2] with s' hs'
          rw [abs_of_neg hs', decide_eq_false (not_lt.2 (le_of_lt hs')), decide_eq_false h2.not_gt]
          exact ⟨by ring, rfl⟩
        · refine ⟨1, one_ne_zero, ?_⟩
          filter_upwards [Ioi_mem_nhds h2] with s' hs'
          rw [mem_Ioi] at hs'
          rw [abs_of_pos hs', decide_eq_true hs', decide_eq_true h2]
          exact ⟨by ring, rfl⟩
      have hσ1 : |s| = σ * s := hσs.self_of_nhds.1
      obtain ⟨p, hp⟩ : ∃ p : κ × Bool, p = (k, decide (0 < s)) := ⟨_, rfl⟩
      have h2 : c k =ᶠ[𝓝 s] fun s' => C (Y p (1 - σ * s'), 1 - σ * s') := by
        filter_upwards [hσs, continuous_abs.continuousAt.eventually
          (lt_mem_nhds (show 1 - h₀ < |s| by linarith [hh₁.2]))] with s' h3 h4
        rw [hc2 k s' h4, h3.1, h3.2, hp]
      have h3 : 1 - σ * s ∈ Ioo (y - ε) h₀ := by
        rw [← hσ1]
        constructor <;> linarith [hh₁.2]
      have h4 : ContDiffAt ℝ ∞ (fun s' => Y p (1 - σ * s')) s :=
        ((hYs p).contDiffAt (Ioo_mem_nhds (by linarith [h3.1]) h3.2)).comp
          (f := fun s' => 1 - σ * s') s (by fun_prop)
      have h5 : HasDerivAt (fun s' => 1 - σ * s') (-σ) s :=
        (((hasDerivAt_id s).const_mul σ).const_sub 1).congr_deriv (by simp)
      have h6 := h.isLocalDiffeomorphAt (Y p (1 - σ * s), 1 - σ * s)
        ⟨hεY p _ h3, by linarith [h3.1], h3.2⟩
      have h7 := curve_comp_immersed (γ := fun s' => (Y p (1 - σ * s'), 1 - σ * s'))
        h6.contMDiffAt (h6.mfderivToContinuousLinearEquiv (by simp)).injective
        (h4.prodMk (by fun_prop)) ((h4.differentiableAt (by simp)).hasDerivAt.prodMk h5)
        fun h8 => hσ (neg_eq_zero.1 (Prod.mk.inj h8).2)
      exact ⟨h7.1.congr_of_eventuallyEq h2, by rw [h2.mfderiv_eq]; exact h7.2⟩
  have hc4 : ∀ i k s t, |s| < 1 - y → |t| ≤ 1 - y → c i s = c k t → i = k ∧ s = t :=
      fun i k s t hs ht he => by
    have hout : ∀ i k s t, |s| < 1 - y → |t| ≤ 1 - h₀ → 1 - h₀ < |s| → c i s ≠ c k t :=
        fun i k s t hs h1 h2 he => by
      rw [hc2 i s h2, hc1 k t (by linarith [hh₁.2])] at he
      exact h.notMem k t h1 ⟨_, ⟨hY3 _ _ ⟨by linarith, by linarith⟩, by linarith [hy.1],
        by linarith⟩, he⟩
    rcases le_or_gt |s| (1 - h₀) with h1 | h1 <;> rcases le_or_gt |t| (1 - h₀) with h2 | h2
    · rw [hc1 i s (by linarith [hh₁.2]), hc1 k t (by linarith [hh₁.2])] at he
      exact h.eq_of_eq i k s (abs_lt.1 (by linarith [h.pos])) t (abs_lt.1 (by linarith [h.pos])) he
    · rcases ht.lt_or_eq with h3 | h3
      · exact absurd he.symm (hout k i t s h3 h1 h2)
      · rw [hc1 i s (by linarith [hh₁.2]), hc2 k t h2] at he
        exact absurd ⟨_, ⟨hY3 _ _ ⟨by linarith, by linarith⟩, by linarith [hy.1], by linarith⟩,
          he.symm⟩ (h.notMem i s h1)
    · exact absurd he (hout i k s t hs h2 h1)
    · rw [hc2 i s h1, hc2 k t h2] at he
      obtain ⟨h3, h4⟩ := Prod.mk.inj (h.injOn
        ⟨hY3 _ _ ⟨by linarith, by linarith⟩, by linarith [hy.1], by linarith⟩
        ⟨hY3 _ _ ⟨by linarith, by linarith⟩, by linarith [hy.1], by linarith⟩ he)
      have h5 : |s| = |t| := by linarith
      rw [← h5] at h3
      obtain ⟨h6, h7⟩ := Prod.mk.inj (hY4 (1 - |s|) ⟨by linarith, by linarith⟩ h3)
      exact ⟨h6, eq_of_abs_eq h5 h7⟩
  have hYy : ∀ p, Y p y = x := fun p => by simpa using (hY2 p).self_of_nhds
  -- the directions at the point
  obtain ⟨v, hv⟩ : ∃ v : κ × Bool → ℂ, v = fun p => ⟨(ξ p y - x) / (h₁ - y), 1⟩ := ⟨_, rfl⟩
  have hv0 : ∀ p, 0 < ‖v p‖ := fun p => norm_pos_iff.2 fun h0 => by
    have := congrArg Complex.im h0
    simp [hv] at this
  choose τ hτs hτ' hτL hτ using fun k => exists_loopTime (L := 1 - y) (ε := ε) (by linarith) hε
    (inv_pos.2 (hv0 (k, false))) (inv_pos.2 (hv0 (k, true)))
  have hτm : ∀ k, StrictMono (τ k) := fun k => strictMono_of_deriv_pos (hτ' k)
  have hτ0 : ∀ k, τ k 0 = -(1 - y) := fun k => by simpa using (hτ k).self_of_nhds.1
  have hτ1 : ∀ k, τ k 1 = 1 - y := fun k => by simpa using (hτ k).self_of_nhds.2.1
  have hτ2 : ∀ k, τ k (1 / 2) = 0 := fun k => by simpa using (hτ k).self_of_nhds.2.2
  have hτI : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, |τ k u| ≤ 1 - y := fun k u hu =>
    abs_le.2 ⟨hτ0 k ▸ (hτm k).monotone hu.1, hτ1 k ▸ (hτm k).monotone hu.2⟩
  have hstar : ∀ p : κ × Bool, ∀ᶠ r in 𝓝 (0 : ℝ), C (Y p (y + ‖v p‖⁻¹ * r), y + ‖v p‖⁻¹ * r) =
      C (x + (r * (v p / ‖v p‖) : ℂ).re, y + (r * (v p / ‖v p‖) : ℂ).im) := fun p => by
    have h1 : Tendsto (fun r : ℝ => y + ‖v p‖⁻¹ * r) (𝓝 0) (𝓝 y) := by
      have h2 : Continuous fun r : ℝ => y + ‖v p‖⁻¹ * r := by fun_prop
      exact h2.tendsto' _ _ (by simp)
    filter_upwards [h1.eventually (hY2 p)] with r hr
    have h3 : (r * (v p / ‖v p‖) : ℂ) = ((r / ‖v p‖ : ℝ) : ℂ) * v p := by
      push_cast
      ring
    rw [hr, h3, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hv]
    congr 2
    · simp only
      ring
    · simp only
      ring
  refine ⟨fun k u => c k (τ k u), fun z => C (x + z.re, y + z.im), fun p => v p / ‖v p‖,
    { contMDiff := fun k u => (hc3 k _ (hτL k u)).1.comp u (hτs k).contMDiff.contMDiffAt
      mfderiv_ne_zero := fun k u => ?_
      apply_zero := fun k => ?_
      apply_one := fun k => ?_
      eq_of_eq := fun i k u hu w hw he => ?_
      isLocalDiffeomorphAt_star := ?_
      injective_ray := fun p q he => ?_
      norm_ray := fun p => ?_
      apply_ray := fun k => ?_
      isLocalDiffeomorphAt_strip := hT
      exists_apply_half := fun k => ?_ }, fun k u hu => ?_⟩
  · exact (curve_comp_immersed (hc3 k _ (hτL k u)).1
      (Manifold.clm_real_injective_of_ne_zero (E := E) fun h1 => (hc3 k _ (hτL k u)).2 (by
        rw [h1]
        rfl)) (hτs k).contDiffAt ((hτs k).differentiable (by simp) u).hasDerivAt (hτ' k u).ne').2
  · have h1 : |-(1 - y)| = 1 - y := by rw [abs_neg, abs_of_pos (by linarith)]
    rw [hτ0, hc2 k _ (by rw [h1]; linarith), h1, sub_sub_cancel, hYy]
  · have h1 : |1 - y| = 1 - y := abs_of_pos (by linarith)
    rw [hτ1, hc2 k _ (by rw [h1]; linarith), h1, sub_sub_cancel, hYy]
  · obtain ⟨rfl, h2⟩ := hc4 i k _ _ (abs_lt.2 ⟨hτ0 i ▸ hτm i hu.1, hτ1 i ▸ hτm i hu.2⟩)
      (hτI k w hw) he
    exact ⟨rfl, (hτm i).injective h2⟩
  · have h1 : HasFDerivAt (fun z : ℂ => (x + z.re, y + z.im))
        (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) 0 :=
      (Complex.reCLM.hasFDerivAt.const_add x).prodMk (Complex.imCLM.hasFDerivAt.const_add y)
    have h2 : ContDiff ℝ ∞ fun z : ℂ => (x + z.re, y + z.im) :=
      (contDiff_const.add Complex.reCLM.contDiff).prodMk (contDiff_const.add Complex.imCLM.contDiff)
    have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℂ => (x + z.re, y + z.im)) 0 :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z => h2.contMDiff z) (by
          rw [mfderiv_eq_fderiv, h1.fderiv]
          exact Complex.equivRealProdCLM.bijective)
    exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) X h3
      (h.isLocalDiffeomorphAt _ (by simpa using ⟨hx, hy.1, hyh⟩))
  · have h1 : ∀ p, (v p / ‖v p‖ : ℂ).re = (ξ p y - x) / (h₁ - y) / ‖v p‖ ∧
        (v p / ‖v p‖ : ℂ).im = 1 / ‖v p‖ := fun p => by
      rw [Complex.div_ofReal_re, Complex.div_ofReal_im, hv]
      exact ⟨rfl, rfl⟩
    replace he : (v p / ‖v p‖ : ℂ) = v q / ‖v q‖ := he
    have h2 : 1 / ‖v p‖ = 1 / ‖v q‖ := by rw [← (h1 p).2, ← (h1 q).2, he]
    have h3 : (ξ p y - x) / (h₁ - y) / ‖v p‖ = (ξ q y - x) / (h₁ - y) / ‖v q‖ := by
      rw [← (h1 p).1, ← (h1 q).1, he]
    rw [div_eq_mul_one_div, div_eq_mul_one_div _ ‖v q‖, h2] at h3
    have h4 := mul_right_cancel₀ (one_div_pos.2 (hv0 q)).ne' h3
    rw [div_left_inj' (by linarith [hy.2])] at h4
    exact h.foot_injective ⟨hy.1, hyh⟩ (sub_left_inj.1 h4)
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (hv0 p).ne']
  · have h1 : ∀ r : ℝ, Tendsto (fun u => r * u) (𝓝 0) (𝓝 0) := fun r => by
      have h2 : Continuous fun u => r * u := by fun_prop
      exact h2.tendsto' _ _ (mul_zero r)
    have h2 : ∀ r : ℝ, ∀ᶠ u in 𝓝 0, |r * u| < min (1 - y) (h₀ - y) := fun r => by
      have h3 := (h1 r).abs
      rw [abs_zero] at h3
      exact h3.eventually (gt_mem_nhds (lt_min (by linarith) (by linarith)))
    filter_upwards [hτ k, hstar (k, false), hstar (k, true), h2 ‖v (k, false)‖⁻¹,
      h2 ‖v (k, true)‖⁻¹] with u hu h3 h4 h5 h6
    rw [lt_min_iff] at h5 h6
    have h7 := abs_lt.1 h5.1
    have h8 := abs_lt.1 h6.1
    have h9 := abs_lt.1 h5.2
    have h10 := abs_lt.1 h6.2
    constructor
    · have h11 : |τ k u| = 1 - (y + ‖v (k, false)‖⁻¹ * u) := by
        rw [hu.1, abs_of_neg (by linarith)]
        ring
      rw [hc2 k _ (by rw [h11]; linarith), h11, sub_sub_cancel,
        decide_eq_false (by rw [hu.1]; linarith), h3]
    · have h11 : |τ k (1 - u)| = 1 - (y + ‖v (k, true)‖⁻¹ * u) := by
        rw [hu.2.1, abs_of_pos (by linarith)]
        ring
      rw [hc2 k _ (by rw [h11]; linarith), h11, sub_sub_cancel,
        decide_eq_true (by rw [hu.2.1]; linarith), h4]
  · obtain ⟨e, he, h1⟩ := hmT k
    refine ⟨e, he, ?_⟩
    have h2 : ∀ᶠ u : ℝ in 𝓝 0, |u| < 1 - h₁ :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by rw [abs_zero]; linarith [hh₁.2]))
    filter_upwards [h1, h2, hτ k] with u h3 h4 h5
    rw [h5.2.2, hc1 k u h4.le, h3]
  · rcases le_or_gt |τ k u| (1 - h₁) with h1 | h1
    · exact Or.inr ⟨τ k u, h1, hc1 k _ h1, fun h2 => (hτm k).injective (h2.trans (hτ2 k).symm)⟩
    · have h2 := hτI k u hu
      exact Or.inl ⟨_, ⟨hY3 _ _ ⟨by linarith, by linarith [hh₁.2]⟩, by linarith, by linarith⟩,
        hc2 k _ (by linarith [hh₁.2])⟩

end IsBridges

end FurtherProofs.ContactClass
