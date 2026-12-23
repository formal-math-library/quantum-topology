/-
The legs of straight bands at different cuts.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.ShellCone
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellStep

/-!
# The legs at different cuts

The coupons in the two feet of a handle that is cut along one sphere have the same numbers of legs.
The legs of a coupon are as many as the places at which the cores cross the spheres near it.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.of_eq_or_eq`: cuts composed of two cuts.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.legCount_not`: the numbers of legs at the two feet of
  a handle.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsRadialZone.ncard_legPlaces`: the places of the
  legs.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A vector in the plane of the picture has the direction of a place. -/
theorem exists_eq_smul_boxDirection {top : Bool} {v : Space} (h1 : v 1 = 0)
    (h2 : 0 < outward top * v 2) : ∃ y, v = ‖v‖ • boxDirection top (1 / 2, y) := by
  obtain ⟨q, hq, -, h3⟩ := exists_shellBox_eq (a := 1) (b := 2) one_pos one_lt_two h2
  have h4 : q.1 = 1 / 2 := by
    have h5 : (2 - 4 * q.1) * (outward top * v 2) = 0 := by rw [← h3, h1]
    have := (mul_eq_zero.1 h5).resolve_right h2.ne'
    linarith
  refine ⟨q.2.1, ?_⟩
  conv_rhs => rw [← hq, norm_shellBox]
  rw [← h4, ← hq, shellBox]

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {φ : AttachingMap} {e top : Bool} {v : Space} {ρ ρ' : AttachingMap → Bool → ℝ}

/-- The number of legs depends only on the radius at the foot. -/
theorem legCount_congr (h : ρ φ e = ρ' φ e) (top : Bool) :
    V.legCount ρ g φ e top = V.legCount ρ' g φ e top := by
  simp only [legCount, legs, h]

/-- Bands that are straight at two cuts are straight at the cuts composed of the two. -/
theorem IsStraight.of_eq_or_eq (hg : V.IsStraight ρ g) (hg' : V.IsStraight ρ' g)
    {σ : AttachingMap → Bool → ℝ} (hσ : ∀ φ ∈ V.region.feet, ∀ e, σ φ e = ρ φ e ∨ σ φ e = ρ' φ e)
    (h1 : ∀ φ ∈ V.region.feet, 1 ≤ σ φ false * σ φ true) : V.IsStraight σ g := by
  obtain ⟨h, hc, δ, hδ, hr⟩ := hg
  obtain ⟨-, hc', δ', hδ', hr'⟩ := hg'
  refine ⟨h, ⟨fun φ hφ e => ?_, h1⟩, min δ δ', lt_min hδ hδ', fun φ hφ e v τ ν hv => ?_⟩
  · obtain h | h := hσ φ hφ e <;> rw [h]
    exacts [hc.mem φ hφ e, hc'.mem φ hφ e]
  · obtain h | h := hσ φ hφ e <;> rw [h] at hv
    exacts [hr φ hφ e v τ ν (hv.trans_le (min_le_left _ _)),
      hr' φ hφ e v τ ν (hv.trans_le (min_le_right _ _))]

/-- A core that passes a point of a collar passes the corresponding point of the other collar. -/
theorem exists_isFrame_invert (hg : IsBandGerm (𝓡 3) g) (hφ : φ ∈ V.region.feet) {τ ν : Space}
    (hv : v ∈ shell) (h : V.region.IsFrame (φ e) g v τ ν) :
    ∃ τ' ν', V.region.IsFrame (φ (!e)) g (invert v) τ' ν' := by
  obtain ⟨i, s, k, -, hk, rfl, -⟩ := h
  have h1 := hk.self_of_nhds
  have h2 : φ (!e) (invert (k (s, 0))) ∈ V.region.outside :=
    apply_mem_outside hφ (invert_mem_shell hv) (apply_invert_mem_carrier hφ e hv h1.1.1)
  have h3 : φ (!e) (invert (k (s, 0))) ∈ V.region.trace {g i (s, 0)} :=
    ⟨h2, (Region.toFront_eq_toFront_iff.2 (Region.Rel.symm
      (Or.inr ⟨φ, hφ, e, _, hv, rfl, rfl⟩))).trans h1.2⟩
  exact exists_isFrame hg hφ (mem_closedBall_of_mem_shell (invert_mem_shell hv)) h3

/-- The coupons in the two feet of a handle have the same numbers of legs. -/
theorem legCount_not (hg : IsBandGerm (𝓡 3) g) (hφ : φ ∈ V.region.feet)
    (h : ρ φ e ∈ Ioo (1 / 2 : ℝ) 2) (h' : ρ' φ (!e) = (ρ φ e)⁻¹) (top : Bool) :
    V.legCount ρ' g φ (!e) top = V.legCount ρ g φ e top := by
  have key : ∀ {ρ ρ' : AttachingMap → Bool → ℝ} {e : Bool}, ρ φ e ∈ Ioo (1 / 2 : ℝ) 2 →
      ρ' φ (!e) = (ρ φ e)⁻¹ → ∀ v ∈ V.legs ρ g φ e top, invert v ∈ V.legs ρ' g φ (!e) top := by
    intro ρ ρ' e h h' v hv
    obtain ⟨h1, h2, τ, ν, h3⟩ := hv
    have h4 : v ∈ shell := by
      rw [shell, mem_ofPred_eq, h1]
      exact h
    refine ⟨by rw [norm_invert, h1, h'], ?_, exists_isFrame_invert hg hφ h4 h3⟩
    rw [invert_apply, mul_left_comm]
    exact mul_pos (inv_pos.2 (pow_pos (norm_pos_iff.2 (ne_zero_of_mem_shell h4)) 2)) h2
  have h4 : ρ' φ (!e) ∈ Ioo (1 / 2 : ℝ) 2 := by
    rw [h']
    have h5 : 0 < ρ φ e := by linarith [h.1]
    exact ⟨by rw [lt_inv_comm₀ (by norm_num) h5]; linarith [h.2],
      by rw [inv_lt_comm₀ h5 (by norm_num)]; linarith [h.1]⟩
  rw [legCount, legCount]
  congr 1
  refine (ncard_congr (fun v _ => invert v) (key h h') (fun v w _ _ h => ?_) fun v hv =>
    ⟨invert v, ?_, invert_invert v⟩).symm
  · rw [← invert_invert v, h, invert_invert]
  · have h5 := key (e := !e) (ρ' := ρ) h4 (by rw [Bool.not_not, h', inv_inv]) v hv
    rwa [Bool.not_not] at h5

/-- Cores in a cone have no legs in the other half of the ball. -/
theorem legs_not_eq_empty (h : ∀ v τ ν, ‖v‖ = ρ φ e → V.region.IsFrame (φ e) g v τ ν →
    ‖v‖ < 2 * (outward top * v 2)) : V.legs ρ g φ e (!top) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro v ⟨h1, h2, τ, ν, h3⟩
  rw [outward_not] at h2
  linarith [h v τ ν h1 h3, norm_nonneg v]

/-- Where the cores are radial they cross all spheres at the same places. -/
theorem IsRadialZone.legPlaces_subset {J : Set ℝ} (hz : V.IsRadialZone g φ e J) {r r' : ℝ}
    (hr : r ∈ J) (hr' : r' ∈ J) (h0 : 0 < r) (h0' : 0 < r') :
    V.legPlaces g φ e top r ⊆ V.legPlaces g φ e top r' := by
  rintro ⟨y, σ⟩ ⟨k, hk, ν, hf⟩
  have hn : ∀ {r : ℝ}, 0 < r → ‖mirror e (r • boxDirection top (1 / 2, y))‖ = r := fun h => by
    rw [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg h.le]
  have h1 : (r' / r) • mirror e (r • boxDirection top (1 / 2, y)) =
      mirror e (r' • boxDirection top (1 / 2, y)) := by
    rw [← mirror_smul, smul_smul, div_mul_cancel₀ _ h0.ne']
  obtain ⟨x, hx, z, -, l, h2⟩ := (hz _ _ _ (by rwa [hn h0]) hf).2 (r' / r) (div_pos h0' h0)
    (by rwa [h1, hn h0'])
  rw [h1, ← mirror_smul, smul_smul, ← mul_assoc] at h2
  exact ⟨x * k, mul_pos hx hk, _, h2⟩

/-- Where the cores are radial they cross the spheres at as many places as there are legs. -/
theorem IsRadialZone.ncard_legPlaces {J : Set ℝ} (hz : V.IsRadialZone g φ e J)
    (hg : IsBandGerm (𝓡 3) g) (hφ : φ ∈ V.region.feet) (h0 : 0 < ρ φ e) (h2 : ρ φ e < 2)
    (hρ : ρ φ e ∈ J) {r : ℝ} (hr : r ∈ J) (hr0 : 0 < r) :
    (V.legPlaces g φ e top r).ncard = (V.legs ρ g φ e top).ncard := by
  rw [(hz.legPlaces_subset hr hρ hr0 h0).antisymm (hz.legPlaces_subset hρ hr h0 hr0)]
  have hv2 : ∀ v : Space, mirror e v 2 = v 2 := fun _ => rfl
  have hn : ∀ y, ‖mirror e (ρ φ e • boxDirection top (1 / 2, y))‖ = ρ φ e := fun y => by
    rw [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg h0.le]
  refine ncard_congr (fun x _ => mirror e (ρ φ e • boxDirection top (1 / 2, x.1))) ?_ ?_ ?_
  · rintro ⟨y, σ⟩ ⟨k, hk, ν, hf⟩
    refine ⟨hn y, ?_, _, ν, hf⟩
    rw [hv2]
    show 0 < outward top * (ρ φ e * ((√_)⁻¹ * outward top))
    have h3 := inv_pos.2 (sqrt_box_pos (1 / 2, y))
    have h4 := mul_pos h0 h3
    have h5 := outward_mul_self top
    calc (0 : ℝ) < _ := h4
      _ = _ := by linear_combination (-(ρ φ e * (√_)⁻¹)) * h5
  · rintro ⟨y, σ⟩ ⟨y', σ'⟩ ⟨k, hk, ν, hf⟩ ⟨k', hk', ν', hf'⟩ h
    have h3 : ρ φ e • boxDirection top (1 / 2, y) = ρ φ e • boxDirection top (1 / 2, y') := by
      rw [← mirror_mirror e (ρ φ e • _), show mirror e (ρ φ e • boxDirection top (1 / 2, y)) = _
        from h, mirror_mirror]
    obtain rfl : y = y' := congrArg Prod.snd (eq_of_smul_boxVector_eq
      (inv_pos.2 (sqrt_box_pos (1 / 2, y))) (smul_right_injective _ h0.ne' h3))
    have h4 := congrArg (mirror e) (hf.unique hg hφ (by rw [hn]; exact h2) hf').1
    rw [mirror_mirror, mirror_mirror] at h4
    have h5 : boxDirection top (1 / 2, y) ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_boxDirection])
    have h6 : k * (outward σ * outward top) = k' * (outward σ' * outward top) :=
      smul_left_injective ℝ h5 h4
    have h7 : k * outward σ = k' * outward σ' := by
      have h8 := outward_mul_self top
      linear_combination outward top * h6 - (k * outward σ - k' * outward σ') * h8
    cases σ <;> cases σ' <;> simp [outward] at h7 ⊢ <;> linarith
  · rintro v ⟨h3, h4, τ, ν, hf⟩
    obtain ⟨⟨h5, -, ⟨a, ha, rfl⟩, -⟩, -⟩ := hz v τ ν (by rwa [h3]) hf
    obtain ⟨y, hy⟩ := exists_eq_smul_boxDirection (v := mirror e v) h5 h4
    rw [norm_mirror, h3] at hy
    have hv : mirror e (ρ φ e • boxDirection top (1 / 2, y)) = v := by rw [← hy, mirror_mirror]
    have key : ∀ σ, 0 < a * (outward σ * outward top) →
        ∃ x, ∃ _ : x ∈ V.legPlaces g φ e top (ρ φ e),
          mirror e (ρ φ e • boxDirection top (1 / 2, x.1)) = v := fun σ hσ => by
      refine ⟨(y, σ), ⟨a * (outward σ * outward top) * ρ φ e, mul_pos hσ h0, ν, ?_⟩, hv⟩
      rw [hv]
      convert hf using 1
      rw [← hv, ← mirror_smul, smul_smul]
      congr 2
      linear_combination (a * ρ φ e * outward top * outward top) * outward_mul_self σ +
        a * ρ φ e * outward_mul_self top
    rcases lt_or_gt_of_ne ha with h6 | h6
    · exact key (!top) (by
        rw [outward_not, neg_mul, outward_mul_self]
        linarith)
    · exact key top (by rwa [outward_mul_self, mul_one])

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
