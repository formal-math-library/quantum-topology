/-
The contact volume of the twisted form in a tube.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.TwistedLeaves

/-!
# The contact volume of the twisted form

The twist goes from one homeomorphism of the line to another that is nowhere above (or nowhere
below) the first.  So the twisted form has a non-negative contact volume, and the volume is positive
where the two homeomorphisms differ.

## Main results

* `FurtherProofs.TautFoliation.IsTwistedTube.hasNonnegVolumeAt`,
  `FurtherProofs.TautFoliation.IsTwistedTube.hasPositiveVolumeAt`.
-/

open Set Filter
open scoped Manifold ContDiff Topology NNReal
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Two increasing functions, the first not below the second at `m`, are compared at points with the
same interpolation between the point and its image. -/
theorem sub_le_mul_of_eq {k k' : ℝ → ℝ} {L e m m' : ℝ} (hL : 0 ≤ L) (hk : StrictMono k')
    (hkL : ∀ x y, x ≤ y → k' y - k' x ≤ L * (y - x)) (he : e ∈ Icc (0 : ℝ) 1)
    (h : (1 - e) * m + e * k m = (1 - e) * m' + e * k' m') (h0 : 0 ≤ k m - k' m) :
    k m - k' m ≤ (1 + L) * (k m - m - (k' m' - m')) := by
  obtain ⟨he0, he1⟩ := he
  have h1 : m' - m = e * (k m - m - (k' m' - m')) := by linarith
  have h2 : k m - k' m = (1 - e) * (k m - m - (k' m' - m')) + (k' m' - k' m) := by linarith
  rcases le_or_gt 0 (k m - m - (k' m' - m')) with h3 | h3
  · have h4 : m ≤ m' := by nlinarith
    have h5 := hkL m m' h4
    rw [h1] at h5
    have h6 : L * (e * (k m - m - (k' m' - m'))) ≤ L * (k m - m - (k' m' - m')) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h3 he1) hL
    nlinarith
  · exfalso
    have h4 : m' ≤ m := by nlinarith
    have h5 := hk.monotone h4
    have h6 : (1 - e) * (k m - m - (k' m' - m')) ≤ 0 := by nlinarith
    have h7 : e = 1 := by nlinarith
    rw [h7, one_mul] at h1
    have h8 := hk (show m' < m by linarith)
    nlinarith

/-- The same for a difference with a given sign. -/
theorem exists_mul_sub_le {k k' : ℝ → ℝ} {L e m m' σ : ℝ} (hL : 0 ≤ L) (hσ : σ = 1 ∨ σ = -1)
    (hk : StrictMono k) (hk' : StrictMono k') (hkL : ∀ x y, x ≤ y → k y - k x ≤ L * (y - x))
    (hkL' : ∀ x y, x ≤ y → k' y - k' x ≤ L * (y - x)) (he : e ∈ Icc (0 : ℝ) 1)
    (h : (1 - e) * m + e * k m = (1 - e) * m' + e * k' m') (h0 : ∀ x, 0 ≤ σ * (k x - k' x)) :
    ∃ x, (x = m ∨ x = m') ∧ σ * (k x - k' x) ≤ (1 + L) * (σ * (k m - m - (k' m' - m'))) := by
  rcases hσ with rfl | rfl
  · have := sub_le_mul_of_eq hL hk' hkL' he h (by linarith [h0 m])
    exact ⟨m, .inl rfl, by linarith⟩
  · have := sub_le_mul_of_eq hL hk hkL he h.symm (by linarith [h0 m'])
    exact ⟨m', .inr rfl, by linarith⟩

/-- What holds near a point holds a little further on. -/
theorem eventually_add_smul {p : Space3 → Prop} {w : Space3} (hw : ∀ᶠ x in 𝓝 w, p x) (e : Space3) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), p (w + τ • e) := by
  have h1 : ContinuousAt (fun τ : ℝ => w + τ • e) 0 := by fun_prop
  refine (h1.eventually (p := p) ?_).filter_mono nhdsWithin_le_nhds
  beta_reduce
  rwa [zero_smul, add_zero]

namespace IsTwistedTube

variable {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {r ρ κ κ' : ℝ} {H : ℝ × ℝ → ℝ → ℝ}
  {g f k : ℝ ≃o ℝ} {σ : ℝ} {J : Set ℝ} (h : IsTwistedTube a r ρ κ κ' H g f k σ J)

include h

/-- The coefficient of the twisted form near the beginning of the tube. -/
def shift (z : Space3) : ℝ :=
  (turning f k r (z 0) (h.label z) - h.label z) * deriv (step σ κ) (z 1)

/-- Near the beginning of the tube the twisted form is `dz₂ - v dz₁`. -/
theorem form_eq_of_mem {z : Space3} (hz : z ∈ region r κ κ') (ht : z 0 < 4 * r) :
    h.form z = coordForm 2 - h.shift z • coordForm 1 := by
  have hy : z 1 ∈ Ioo (-ρ) ρ := Ioo_subset_Ioo (neg_le_neg h.le) h.le hz.2.1
  have e0 := h.isLeafFamily.eq_self (z 0) ⟨hz.1.1, ht⟩ (z 1) hy
  have e1 : h.first z = h.label z := e0 _
  have e2 : h.second z = turning f k r (z 0) (h.label z) := e0 _
  obtain ⟨hl, hm⟩ := h.label_mem_Ioo hz
  rw [form, blend, e1, e2, atHeight_eq, atHeight_eq,
    h.isLeafFamily.apply_flat (z 0) ⟨hz.1.1, ht⟩ (z 1) hy _ hl,
    h.isLeafFamily.apply_flat (z 0) ⟨hz.1.1, ht⟩ (z 1) hy _ hm, ← add_smul, sub_add_cancel,
    one_smul]
  rfl

/-- Near the beginning of the tube the coefficient decreases along the loop. -/
theorem exists_shift_sub_le : ∃ C > 0, ∀ z : Space3, ∀ τ ≥ 0, -r < z 0 → z 0 + τ < 4 * r →
    z 1 ∈ Ioo (-κ) κ → ∃ x, (x = h.label z ∨ x = h.label (z + τ • EuclideanSpace.single 0 1)) ∧
      C * (σ * deriv (step σ κ) (z 1) * ((ramp r (z 0 + τ) - ramp r (z 0)) * (σ * (k x - f x)))) ≤
        h.shift z - h.shift (z + τ • EuclideanSpace.single 0 1) := by
  have hK := h.isTwist.isBilipschitzFamily_turning (r := r) h.pos
  obtain ⟨L, hL, -⟩ := id hK
  have hkL : ∀ t x y, x ≤ y → turning f k r t y - turning f k r t x ≤ L * (y - x) :=
    fun t x y hxy => by
      have h1 := hL.dist_le_mul (t, y) (t, x)
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 hxy)] at h1
      exact (le_abs_self _).trans h1
  refine ⟨1 / (1 + L), by positivity, fun z τ hτ ht0 ht hy => ?_⟩
  set z' := z + τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hz'
  have hz0 : z' 0 = z 0 + τ := by simp [hz']
  have hz1 : z' 1 = z 1 := by simp [hz']
  have hz2 : z' 2 = z 2 := by simp [hz']
  have hy' : z 1 ∈ Ioo (-ρ) ρ := Ioo_subset_Ioo (neg_le_neg h.le) h.le hy
  have hr := h.isLeafFamily.pos
  have e0 := h.isLeafFamily.eq_self (z 0) ⟨ht0, by linarith⟩ (z 1) hy'
  have e1 := h.isLeafFamily.eq_self (z 0 + τ) ⟨by linarith, ht⟩ (z 1) hy'
  have h1 := h.twistedHeight_label z
  have h2 := h.twistedHeight_label z'
  simp only [twistedHeight, e0] at h1
  simp only [twistedHeight, hz0, hz1, hz2, e1] at h2
  obtain ⟨x, hx, hle⟩ := exists_mul_sub_le L.coe_nonneg h.isTwist.sign (hK.strictMono _)
    (hK.strictMono _) (hkL (z 0)) (hkL (z 0 + τ)) (step_mem_Icc (σ := σ) (κ := κ) (y := z 1))
    (h1.trans h2.symm) fun x => by
      rw [IsTwist.mul_turning_sub]
      exact mul_nonneg (sub_nonneg.2 (ramp_mono hr (by linarith))) (h.isTwist.nonneg x)
  refine ⟨x, hx, ?_⟩
  rw [IsTwist.mul_turning_sub] at hle
  have hσ2 : σ * σ = 1 := by rcases h.isTwist.sign with rfl | rfl <;> norm_num
  have h3 := mul_le_mul_of_nonneg_left hle (mul_deriv_step_nonneg (σ := σ) (y := z 1) h.pos)
  have h4 : h.shift z - h.shift z' = (turning f k r (z 0) (h.label z) - h.label z -
      (turning f k r (z 0 + τ) (h.label z') - h.label z')) * deriv (step σ κ) (z 1) := by
    rw [shift, shift, hz0, hz1]
    ring
  rw [h4, one_div, inv_mul_le_iff₀ (by positivity)]
  refine h3.trans_eq ?_
  linear_combination (1 + (L : ℝ)) * (turning f k r (z 0) (h.label z) - h.label z -
      (turning f k r (z 0 + τ) (h.label z') - h.label z')) * deriv (step σ κ) (z 1) * hσ2

/-- The coefficient is Lipschitz where it is that of the form. -/
theorem exists_lipschitzOnWith_coefficient (z : Space3) : ∃ K, ∃ U ∈ 𝓝 z,
    LipschitzOnWith K (fun z => -h.form z fun _ => EuclideanSpace.single 1 1) U := by
  have hF := h.exists_lipschitzOnWith_form z
  have hc : ContinuousAt h.form z := by
    obtain ⟨K, U, hU, hK⟩ := hF
    exact hK.continuousOn.continuousAt hU
  let e : (Space3 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    -ContinuousAlternatingMap.apply ℝ Space3 ℝ fun _ => EuclideanSpace.single 1 1
  exact exists_lipschitzOnWith_comp (f := e) hc hF e.contDiff.contDiffAt.exists_lipschitzOnWith

theorem form_eq_of_mem' {z : Space3} (hz : z ∈ region r κ κ') (ht : z 0 < 4 * r) :
    -h.form z (fun _ => EuclideanSpace.single 1 1) = h.shift z := by
  rw [h.form_eq_of_mem hz ht]
  simp

/-- The contact volume of the twisted form is non-negative. -/
theorem hasNonnegVolumeAt {z : Space3} (hz : z ∈ region r κ κ') :
    HasNonnegVolumeAt (M := Space3) (Manifold.Orientation.euclidean 3) h.form z := by
  rcases lt_or_ge (3 * r) (z 0) with ht | ht
  · exact h.hasNonnegVolumeAt_of_lt hz ht
  have hr := h.isLeafFamily.pos
  have hc : Continuous fun z : Space3 => z 0 := by fun_prop
  have hU : ∀ᶠ w in 𝓝 z, w ∈ region r κ κ' ∧ w 0 < 4 * r := by
    filter_upwards [isOpen_region.mem_nhds hz, hc.continuousAt.eventually
      (gt_mem_nhds (by linarith : z 0 < 4 * r))] with w h1 h2 using ⟨h1, h2⟩
  refine hasNonnegVolumeAt_twist (h.exists_lipschitzOnWith_coefficient z) ?_ ?_
  · filter_upwards [hU] with w hw
    rw [h.form_eq_of_mem' hw.1 hw.2, h.form_eq_of_mem hw.1 hw.2]
  · obtain ⟨C, hC, hle⟩ := h.exists_shift_sub_le
    filter_upwards [hU.eventually_nhds] with w hw
    filter_upwards [eventually_add_smul hw (EuclideanSpace.single 0 1), self_mem_nhdsWithin]
      with τ h1 h2
    rw [h.form_eq_of_mem' h1.1 h1.2, h.form_eq_of_mem' hw.self_of_nhds.1 hw.self_of_nhds.2]
    obtain ⟨x, -, h3⟩ := hle w τ (le_of_lt h2) hw.self_of_nhds.1.1.1 (by simpa using h1.2)
      hw.self_of_nhds.1.2.1
    refine sub_nonneg.1 (le_trans ?_ h3)
    exact mul_nonneg hC.le (mul_nonneg (mul_deriv_step_nonneg h.pos) (mul_nonneg
      (sub_nonneg.2 (ramp_mono hr (by linarith [show (0 : ℝ) < τ from h2]))) (h.isTwist.nonneg x)))

/-- The contact volume of the twisted form is positive where the twist changes. -/
theorem hasPositiveVolumeAt {z : Space3} (hz : z ∈ region r κ κ') (ht : z 0 ∈ Ioo (2 * r) (3 * r))
    (hy : 0 < σ * deriv (step σ κ) (z 1)) (hl : 0 < σ * (k (h.label z) - f (h.label z))) :
    HasPositiveVolumeAt (M := Space3) (Manifold.Orientation.euclidean 3) h.form z := by
  have hr := h.isLeafFamily.pos
  obtain ⟨C, hC, hle⟩ := h.exists_shift_sub_le
  obtain ⟨D, hD⟩ := h.exists_lipschitzWith_label
  set p := σ * deriv (step σ κ) (z 1)
  set q := σ * (k (h.label z) - f (h.label z))
  have hc : ∀ i : Fin 3, Continuous fun z : Space3 => z i := fun i => by fun_prop
  have hp : Continuous fun z : Space3 => σ * deriv (step σ κ) (z 1) :=
    continuous_const.mul ((contDiff_step.continuous_deriv (by simp)).comp (hc 1))
  have hq : Continuous fun z => σ * (k (h.label z) - f (h.label z)) :=
    continuous_const.mul ((k.continuous.comp hD.continuous).sub (f.continuous.comp hD.continuous))
  have hU : ∀ᶠ w in 𝓝 z, w ∈ region r κ κ' ∧ w 0 ∈ Ioo (2 * r) (3 * r) ∧
      p / 2 < σ * deriv (step σ κ) (w 1) ∧ q / 2 < σ * (k (h.label w) - f (h.label w)) := by
    filter_upwards [isOpen_region.mem_nhds hz,
      (hc 0).continuousAt.eventually (isOpen_Ioo.mem_nhds ht),
      hp.continuousAt.eventually (lt_mem_nhds (half_lt_self hy)),
      hq.continuousAt.eventually (lt_mem_nhds (half_lt_self hl))] with w h1 h2 h3 h4
      using ⟨h1, h2, h3, h4⟩
  refine hasPositiveVolumeAt_twist (δ := C * (p / 2 * (1 / r * (q / 2))))
    (h.exists_lipschitzOnWith_coefficient z) ?_ (by positivity) ?_
  · filter_upwards [hU] with w hw
    have hw4 : w 0 < 4 * r := by linarith [hw.2.1.2]
    rw [h.form_eq_of_mem' hw.1 hw4, h.form_eq_of_mem hw.1 hw4]
  · filter_upwards [hU.eventually_nhds] with w hw
    filter_upwards [eventually_add_smul hw (EuclideanSpace.single 0 1), self_mem_nhdsWithin]
      with τ h1 h2
    have h2 : 0 < τ := h2
    have hw := hw.self_of_nhds
    have e0 : (w + τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = w 0 + τ := by simp
    have ht1 := h1.2.1
    rw [e0] at ht1
    rw [h.form_eq_of_mem' h1.1 (by rw [e0]; linarith [ht1.2]),
      h.form_eq_of_mem' hw.1 (by linarith [hw.2.1.2])]
    obtain ⟨x, hx, h3⟩ := hle w τ h2.le hw.1.1.1 (by linarith [ht1.2]) hw.1.2.1
    have h4 : q / 2 < σ * (k x - f x) := by
      rcases hx with rfl | rfl
      exacts [hw.2.2.2, h1.2.2.2]
    have h5 : ramp r (w 0 + τ) - ramp r (w 0) = 1 / r * τ := by
      rw [ramp_eq hr (Ioo_subset_Icc_self ht1), ramp_eq hr (Ioo_subset_Icc_self hw.2.1)]
      ring
    rw [h5] at h3
    have h6 : C * (p / 2 * (1 / r * τ * (q / 2))) ≤ C * (σ * deriv (step σ κ) (w 1) *
        (1 / r * τ * (σ * (k x - f x)))) := by
      have h7 := hw.2.2.1.le
      gcongr
      exact mul_deriv_step_nonneg h.pos
    linarith [h6.trans h3]

end IsTwistedTube

end FurtherProofs.TautFoliation
