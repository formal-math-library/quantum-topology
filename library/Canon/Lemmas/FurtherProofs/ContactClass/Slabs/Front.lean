/-
Slabs of a front in which no strand hides behind another.
-/
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Slabs of a front

On the product of a line with a surface that carries a one-form `v dy`, the kernel of `dt + v dy`
is seen in the coordinates `(y, t)`: away from finitely many points a Legendrian curve is a union
of graphs `t = U y` with slope `-v y`.  The trajectory of the Liouville field through a point is the
line of constant `y` on which `v` increases.

Here we choose heights such that in each slab between two of them no trajectory that starts on the
curve at one of the two heights meets the curve again within the slab.

## Main definitions

* `FurtherProofs.ContactClass.IsFront`: finitely many graphs that do not meet in the surface.
* `FurtherProofs.ContactClass.IsClearSlab`: a slab in which the trajectories miss the curve.

## Main results

* `FurtherProofs.ContactClass.IsFront.exists_isClearSlab`: thin slabs about a height are clear.
* `FurtherProofs.ContactClass.IsFront.exists_levels`: heights that cut a front into clear slabs.
-/

open Set Filter Topology

namespace FurtherProofs.ContactClass

variable {ι : Type*} {a b : ι → ℝ} {U v : ι → ℝ → ℝ} {η : ℝ}

/-- The graphs of the functions `U i` over the intervals from `a i` to `b i`, with slopes `-v i`,
are the strands of a *front*: `v` is positive, and two points of the same direction `y` modulo `2π`
with the same `v` have heights that differ by `η` or more, unless they are one point. -/
structure IsFront (a b : ι → ℝ) (U v : ι → ℝ → ℝ) (η : ℝ) : Prop where
  continuousOn : ∀ i, ContinuousOn (U i) (Icc (a i) (b i))
  hasDerivAt : ∀ i, ∀ y ∈ Ioo (a i) (b i), HasDerivAt (U i) (-v i y) y
  pos : ∀ i, ∀ y ∈ Ioo (a i) (b i), 0 < v i y
  eq_of_eq : ∀ i k, ∀ y ∈ Ioo (a i) (b i), ∀ z ∈ Ioo (a k) (b k), (y : Real.Angle) = z →
    v i y = v k z → |U i y - U k z| < η → i = k ∧ y = z

/-- The slab of heights from `l` to `r` is *clear*: the trajectory that leaves the front at a point
of height `l` or `r` meets no point of the front in the slab. -/
def IsClearSlab (a b : ι → ℝ) (U v : ι → ℝ → ℝ) (l r : ℝ) : Prop :=
  ∀ i k, ∀ y ∈ Ioo (a i) (b i), ∀ z ∈ Ioo (a k) (b k), U i y = l ∨ U i y = r →
    U k z ∈ Icc l r → (y : Real.Angle) = z → v i y ≤ v k z → i = k ∧ y = z

namespace IsFront

/-- A front read upside down. -/
theorem neg (h : IsFront a b U v η) :
    IsFront (-b) (-a) (fun i y => -U i (-y)) (fun i y => v i (-y)) η := by
  have hm : ∀ i, ∀ y ∈ Ioo ((-b) i) ((-a) i), -y ∈ Ioo (a i) (b i) := fun i y hy =>
    ⟨by linarith [hy.2, Pi.neg_apply a i], by linarith [hy.1, Pi.neg_apply b i]⟩
  refine ⟨fun i => ?_, fun i y hy => ?_, fun i y hy => h.pos i _ (hm i y hy),
    fun i k y hy z hz hyz hv hU => ?_⟩
  · refine ((h.continuousOn i).comp continuousOn_neg fun y hy => ?_).neg
    exact ⟨by linarith [hy.2, Pi.neg_apply a i], by linarith [hy.1, Pi.neg_apply b i]⟩
  · have := ((h.hasDerivAt i _ (hm i y hy)).comp y (hasDerivAt_neg y)).neg
    simp only [mul_neg_one, neg_neg] at this
    exact this
  · have := h.eq_of_eq i k _ (hm i y hy) _ (hm k z hz) (by simp [hyz]) hv (by
      rwa [neg_sub_neg, abs_sub_comm] at hU)
    exact ⟨this.1, neg_injective this.2⟩

/-- Along a strand the height decreases. -/
theorem strictAntiOn (h : IsFront a b U v η) (i : ι) : StrictAntiOn (U i) (Icc (a i) (b i)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (h.continuousOn i) fun y hy => ?_
  rw [interior_Icc] at hy
  rw [(h.hasDerivAt i y hy).deriv]
  linarith [h.pos i y hy]

/-- Above a height `τ` and near it, a trajectory meets the front only further up. -/
theorem eventually_lt (h : IsFront a b U v η) (hη : 0 < η) (τ : ℝ) (i k : ι) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ y ∈ Ioo (a i) (b i), ∀ z ∈ Ioo (a k) (b k), U i y ∈ Ioo τ (τ + δ) →
      τ - δ ≤ U k z → (y : Real.Angle) = z → v i y ≤ v k z → U k z ≤ U i y → i = k ∧ y = z := by
  by_contra hcon
  obtain ⟨δ, hδ, hδP⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  have hδ0 : Tendsto δ atTop (𝓝 0) := hδ.mono_right nhdsWithin_le_nhds
  push Not at hδP
  choose y hy z hz hUy hUz hyz hv hle hne using hδP
  obtain ⟨y₀, hy₀, φ, hφ, hφy⟩ := isCompact_Icc.tendsto_subseq fun n => Ioo_subset_Icc_self (hy n)
  obtain ⟨z₀, hz₀, ψ, hψ, hψz⟩ := isCompact_Icc.tendsto_subseq
    fun n => Ioo_subset_Icc_self (hz (φ n))
  have hχ : Tendsto (fun n => φ (ψ n)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hyl : Tendsto (fun n => y (φ (ψ n))) atTop (𝓝 y₀) := hφy.comp hψ.tendsto_atTop
  have hzl : Tendsto (fun n => z (φ (ψ n))) atTop (𝓝 z₀) := hψz
  have hδl : Tendsto (fun n => δ (φ (ψ n))) atTop (𝓝 0) := hδ0.comp hχ
  -- the limits have height `τ` and one direction
  have hUl : Tendsto (fun n => U i (y (φ (ψ n)))) atTop (𝓝 (U i y₀)) :=
    ((h.continuousOn i) y₀ hy₀).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hyl, Eventually.of_forall fun n => Ioo_subset_Icc_self (hy _)⟩)
  have hUl' : Tendsto (fun n => U k (z (φ (ψ n)))) atTop (𝓝 (U k z₀)) :=
    ((h.continuousOn k) z₀ hz₀).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hzl, Eventually.of_forall fun n => Ioo_subset_Icc_self (hz _)⟩)
  have hτ : U i y₀ = τ := by
    refine tendsto_nhds_unique hUl (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hδl) (fun n => (hUy _).1.le) fun n => (hUy _).2.le)
  have hτ' : U k z₀ = τ := by
    refine tendsto_nhds_unique hUl' (tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hδl) (hτ ▸ hUl) (fun n => hUz _) fun n => hle _)
  have hang : (y₀ : Real.Angle) = z₀ := by
    refine tendsto_nhds_unique ((Real.Angle.continuous_coe.tendsto _).comp hyl) ?_
    exact ((Real.Angle.continuous_coe.tendsto _).comp hzl).congr fun n => (hyz _).symm
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  -- near the limits the heights differ by less than `η`
  obtain ⟨ρ, hρ, hρy⟩ := Metric.continuousWithinAt_iff.1 ((h.continuousOn i) y₀ hy₀) (η / 2)
    (half_pos hη)
  obtain ⟨ρ', hρ', hρz⟩ := Metric.continuousWithinAt_iff.1 ((h.continuousOn k) z₀ hz₀) (η / 2)
    (half_pos hη)
  obtain ⟨n, hn, hn', hnπ, hnπ'⟩ := ((Metric.tendsto_nhds.1 hyl _ (lt_min hρ hρ')).and
    ((Metric.tendsto_nhds.1 hzl _ (lt_min hρ hρ')).and
    ((Metric.tendsto_nhds.1 hyl _ Real.pi_pos).and (Metric.tendsto_nhds.1 hzl _
      Real.pi_pos)))).exists
  set y₁ := y (φ (ψ n))
  set z₁ := z (φ (ψ n))
  rw [Real.dist_eq] at hn hn' hnπ hnπ'
  have hc : z₁ - y₁ = z₀ - y₀ := by
    obtain ⟨m₁, hm₁⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (hyz (φ (ψ n)))
    have h1 : |2 * Real.pi * ((m₁ : ℝ) - m)| < 2 * Real.pi := by
      rw [mul_sub, ← hm₁, ← hm]
      calc |y₁ - z₁ - (y₀ - z₀)| = |(y₁ - y₀) - (z₁ - z₀)| := by ring_nf
        _ ≤ |y₁ - y₀| + |z₁ - z₀| := abs_sub _ _
        _ < 2 * Real.pi := by linarith
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_right Real.two_pi_pos] at h1
    have h2 : m₁ - m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [sub_eq_zero.1 h2] at hm₁
    linarith
  have hlt : y₁ < y₀ := by
    by_contra hge
    have := (h.strictAntiOn i).antitoneOn hy₀ (Ioo_subset_Icc_self (hy (φ (ψ n)))) (not_lt.1 hge)
    linarith [(hUy (φ (ψ n))).1]
  -- the difference of the heights on the way from `y₁` to `y₀`
  set c := z₀ - y₀ with hc₀
  have hyI : ∀ x ∈ Ico y₁ y₀, x ∈ Ioo (a i) (b i) := fun x hx =>
    ⟨(hy (φ (ψ n))).1.trans_le hx.1, hx.2.trans_le hy₀.2⟩
  have hzI : ∀ x ∈ Ico y₁ y₀, x + c ∈ Ioo (a k) (b k) := fun x hx =>
    ⟨(hz (φ (ψ n))).1.trans_le (by linarith [hx.1]), by linarith [hx.2, hz₀.2]⟩
  have hd : ∀ x ∈ Ico y₁ y₀,
      HasDerivAt (fun x => U k (x + c) - U i x) (-v k (x + c) + v i x) x := fun x hx => by
    have := (HasDerivAt.comp_add_const x c (h.hasDerivAt k _ (hzI x hx))).sub
      (h.hasDerivAt i x (hyI x hx))
    rwa [sub_neg_eq_add] at this
  have hnear : ∀ x ∈ Ico y₁ y₀, |U i x - U k (x + c)| < η := fun x hx => by
    have h1 := hρy (Ioo_subset_Icc_self (hyI x hx)) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hx.2)]
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hn
      linarith [hx.1, min_le_left ρ ρ'])
    have h2 := hρz (Ioo_subset_Icc_self (hzI x hx)) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hx.2])]
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hn
      linarith [hx.1, min_le_right ρ ρ'])
    rw [hτ, Real.dist_eq] at h1
    rw [hτ', Real.dist_eq] at h2
    calc |U i x - U k (x + c)| = |(U i x - τ) - (U k (x + c) - τ)| := by ring_nf
      _ ≤ |U i x - τ| + |U k (x + c) - τ| := abs_sub _ _
      _ < η := by linarith
  have hz₁ : y₁ + c = z₁ := by linarith
  have hne0 : ∀ x ∈ Ico y₁ y₀, -v k (x + c) + v i x ≠ 0 := fun x hx h0 => by
    have hcx : (x : Real.Angle) = ((x + c : ℝ) : Real.Angle) :=
      Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, by linarith⟩
    obtain ⟨hik, hxc⟩ := h.eq_of_eq i k x (hyI x hx) _ (hzI x hx) hcx (by linarith) (hnear x hx)
    exact hne (φ (ψ n)) hik (by show y₁ = z₁; linarith)
  have hneg : ∀ x ∈ Ico y₁ y₀, -v k (x + c) + v i x < 0 := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ico y₁ y₀)
      (fun x hx => (hd x hx).hasDerivWithinAt) hne0 with h' | h'
    · exact h'
    · have h1 := h' y₁ ⟨le_rfl, hlt⟩
      have h2 := hv (φ (ψ n))
      rw [hz₁] at h1
      change v i y₁ ≤ v k z₁ at h2
      linarith
  have hanti : StrictAntiOn (fun x => U k (x + c) - U i x) (Icc y₁ y₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ fun x hx => ?_
    · refine ContinuousOn.sub ((h.continuousOn k).comp (by fun_prop) fun x hx => ?_)
        ((h.continuousOn i).mono fun x hx => ?_)
      · exact ⟨by linarith [(hz (φ (ψ n))).1, hx.1, show y₁ + c = z (φ (ψ n)) from hz₁],
          by linarith [hz₀.2, hx.2]⟩
      · exact ⟨(hy (φ (ψ n))).1.le.trans hx.1, hx.2.trans hy₀.2⟩
    · rw [interior_Icc] at hx
      rw [(hd x (Ioo_subset_Ico_self hx)).deriv]
      exact hneg x (Ioo_subset_Ico_self hx)
  have h1 := hanti (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  have h2 := hle (φ (ψ n))
  simp only [hz₁, show y₀ + c = z₀ by linarith, hτ, hτ', sub_self] at h1
  change U k z₁ ≤ U i y₁ at h2
  linarith

/-- **Thin slabs are clear.**  For every height `τ` the slabs near `τ` that contain `τ` in their
interior are clear. -/
theorem exists_isClearSlab [Finite ι] (h : IsFront a b U v η) (hη : 0 < η) (τ : ℝ) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ l ∈ Ioo (τ - δ) τ, ∀ r ∈ Ioo τ (τ + δ), IsClearSlab a b U v l r := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun k => h.eventually_lt hη τ i k,
    eventually_all.2 fun i => eventually_all.2 fun k => h.neg.eventually_lt hη (-τ) i k]
    with δ h1 h2 l hl r hr i k y hy z hz hU hUk hyz hv
  rcases hU with hU | hU
  · have := h2 i k (-y) ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩ (-z) ⟨neg_lt_neg hz.2, neg_lt_neg hz.1⟩
      (by simp only [neg_neg, hU]; exact ⟨neg_lt_neg hl.2, by linarith [hl.1]⟩)
      (by simp only [neg_neg]; linarith [hUk.2, hr.2]) (by simp [hyz]) (by simpa using hv)
      (by simp only [neg_neg, hU]; linarith [hUk.1])
    exact ⟨this.1, neg_injective this.2⟩
  · exact h1 i k y hy z hz (hU ▸ hr) (by linarith [hUk.1, hl.1]) hyz hv (hU ▸ hUk.2)

end IsFront

/-- If every number `τ` is inside all short intervals of a family that contain it and lie near it,
then an interval is covered by a chain of members of the family, with ends off a finite set. -/
theorem exists_chain {P : ℝ → ℝ → Prop}
    (hP : ∀ τ, ∀ᶠ δ in 𝓝[>] 0, ∀ l ∈ Ioo (τ - δ) τ, ∀ r ∈ Ioo τ (τ + δ), P l r) {F : Set ℝ}
    (hF : F.Finite) (m M : ℝ) :
    ∃ (n : ℕ) (l : ℕ → ℝ), l 0 < m ∧ M < l n ∧ (∀ k ≤ n, l k ∉ F) ∧
      ∀ k < n, l k < l (k + 1) ∧ P (l k) (l (k + 1)) := by
  let R : ℝ → Prop := fun r => ∃ (n : ℕ) (l : ℕ → ℝ), l 0 < m ∧ l n = r ∧ (∀ k ≤ n, l k ∉ F) ∧
    ∀ k < n, l k < l (k + 1) ∧ P (l k) (l (k + 1))
  have hstep : ∀ x y, R x → y ∉ F → x < y → P x y → R y := by
    rintro _ y ⟨n, l, h0, rfl, hl, hl'⟩ hy hlt hp
    refine ⟨n + 1, Function.update l (n + 1) y, by simpa, by simp, fun k hk => ?_, fun k hk => ?_⟩
    · rcases hk.eq_or_lt with rfl | hk
      · simpa
      · rw [Function.update_of_ne hk.ne]
        exact hl k (Nat.lt_succ_iff.1 hk)
    · rw [Function.update_of_ne hk.ne]
      rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hk'
      · simpa using ⟨hlt, hp⟩
      · rw [Function.update_of_ne (by omega)]
        exact hl' k hk'
  let S : Set ℝ := {x | ∃ ε > 0, ∀ r ∈ Ioo x (x + ε), r ∉ F → R r}
  have hS : ∀ τ, ∃ δ > 0, ∀ l ∈ Ioo (τ - δ) τ, R l → τ ∈ S := fun τ => by
    obtain ⟨δ, hδ, hδ0⟩ := ((hP τ).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ0, fun l hl hR => ⟨δ, hδ0, fun r hr hrF =>
      hstep l r hR hrF (hl.2.trans hr.1) (hδ l hl r hr)⟩⟩
  have hmS : m ∈ S := by
    obtain ⟨δ, hδ, h⟩ := hS m
    obtain ⟨l, hl, hlF⟩ := (Ioo_infinite (sub_lt_self m hδ)).exists_notMem_finite hF
    exact h l hl ⟨0, fun _ => l, hl.2, rfl, fun _ _ => hlF, by simp⟩
  suffices ∃ r, M < r ∧ R r by
    obtain ⟨r, hr, n, l, h0, rfl, h⟩ := this
    exact ⟨n, l, h0, hr, h⟩
  by_contra! hcon
  have hbdd : ∀ x ∈ S, x ≤ M := by
    rintro x ⟨ε, hε, hx⟩
    obtain ⟨r, hr, hrF⟩ := (Ioo_infinite (lt_add_of_pos_right x hε)).exists_notMem_finite hF
    exact hr.1.le.trans (not_lt.1 fun hlt => hcon r hlt (hx r hr hrF))
  have hs : sSup S ∈ S := by
    obtain ⟨δ, hδ, h⟩ := hS (sSup S)
    obtain ⟨x, ⟨ε, hε, hx⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨m, hmS⟩ (sub_lt_self (sSup S) hδ)
    rcases (le_csSup ⟨M, hbdd⟩ (⟨ε, hε, hx⟩ : x ∈ S)).eq_or_lt with heq | hlt'
    · exact heq ▸ ⟨ε, hε, hx⟩
    · obtain ⟨l, hl, hlF⟩ := (Ioo_infinite (lt_min (lt_add_of_pos_right x hε)
        hlt')).exists_notMem_finite hF
      exact h l ⟨hlt.trans hl.1, hl.2.trans_le (min_le_right _ _)⟩
        (hx l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩ hlF)
  obtain ⟨ε, hε, hx⟩ := hs
  obtain ⟨δ, hδ, h⟩ := hS (sSup S + ε / 2)
  obtain ⟨l, hl, hlF⟩ := (Ioo_infinite (max_lt (sub_lt_self (sSup S + ε / 2) hδ)
    (lt_add_of_pos_right (sSup S) (half_pos hε)))).exists_notMem_finite hF
  have := le_csSup ⟨M, hbdd⟩ (h l ⟨(le_max_left _ _).trans_lt hl.1, hl.2⟩
    (hx l ⟨(le_max_right _ _).trans_lt hl.1, by linarith [hl.2]⟩ hlF))
  linarith

/-- **Heights that cut a front into clear slabs.** -/
theorem IsFront.exists_levels [Finite ι] (h : IsFront a b U v η) (hη : 0 < η) {ε : ℝ} (hε : 0 < ε)
    {F : Set ℝ} (hF : F.Finite) (m M : ℝ) :
    ∃ (n : ℕ) (l : ℕ → ℝ), l 0 < m ∧ M < l n ∧ (∀ k ≤ n, l k ∉ F) ∧
      ∀ k < n, l k < l (k + 1) ∧ l (k + 1) < l k + ε ∧ IsClearSlab a b U v (l k) (l (k + 1)) := by
  refine exists_chain (P := fun l r => r < l + ε ∧ IsClearSlab a b U v l r) (fun τ => ?_) hF m M
  filter_upwards [h.exists_isClearSlab hη τ, Ioo_mem_nhdsGT (half_pos hε)] with δ h1 h2 l hl r hr
  exact ⟨by linarith [hl.1, hr.2, h2.2], h1 l hl r hr⟩

end FurtherProofs.ContactClass
