/-
Motions of the half plane in other coordinates, and the scales at which they are seen.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Transform
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Motion

/-!
# Motions at small scales

Maps of the half plane in the coordinates `(z - x) / r`, bijections that move the points of disjoint
sets only, and the discs outside of which the motions of a finite family are trivial.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace KnotContact.Gluing

section Coordinates

variable {p : ℂ → ℂ} {x r : ℝ}

theorem mapsTo_upperHalf_div (hr : 0 < r) : MapsTo (fun z : ℂ => (z - x) / r) upperHalf upperHalf :=
  fun z hz => by
    have hz : 0 ≤ z.im := hz
    show 0 ≤ ((z - x) / r).im
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_nonneg hz hr.le

/-- A bijection of the half plane in other real affine coordinates. -/
theorem bijOn_coordinates (hr : 0 < r) (hp : BijOn p upperHalf upperHalf) :
    BijOn (fun z => x + r * p ((z - x) / r)) upperHalf upperHalf := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h1 : MapsTo (fun z : ℂ => x + r * z) upperHalf upperHalf := fun z hz => by
    have hz : 0 ≤ z.im := hz
    show 0 ≤ (x + r * z).im
    simpa using mul_nonneg hr.le hz
  have h2 : InvOn (fun z : ℂ => (z - x) / r) (fun z => x + r * z) upperHalf upperHalf :=
    ⟨fun z _ => by simp [hr'], fun z _ => by simp [mul_div_cancel₀, hr']⟩
  exact (h2.bijOn h1 (mapsTo_upperHalf_div hr)).comp
    (hp.comp (h2.symm.bijOn (mapsTo_upperHalf_div hr) h1))

theorem hasFDerivWithinAt_coordinates {b c : ℝ} (hr : 0 < r) {z : ℂ}
    (hp : DifferentiableWithinAt ℝ p upperHalf ((z - x) / r)) :
    HasFDerivWithinAt (fun w => b + c * p ((w - x) / r))
      ((c / r) • fderivWithin ℝ p upperHalf ((z - x) / r)) upperHalf z := by
  have h1 : HasFDerivWithinAt (fun w : ℂ => (w - x) / r) (r⁻¹ • .id ℝ ℂ) upperHalf z := by
    simpa [div_eq_inv_mul] using
      (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (x : ℂ)).fun_const_smul r⁻¹).hasFDerivWithinAt
  have h2 := ((hp.hasFDerivWithinAt.comp z h1 (mapsTo_upperHalf_div hr)).fun_const_smul c).const_add
    (b : ℂ)
  simp only [Function.comp_apply, Complex.real_smul] at h2
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [div_eq_mul_inv, mul_assoc]

theorem contDiffOn_coordinates {b c : ℝ} (hr : 0 < r) (hp : ContDiffOn ℝ ∞ p upperHalf) :
    ContDiffOn ℝ ∞ (fun w => b + c * p ((w - x) / r)) upperHalf :=
  contDiffOn_const.add (contDiffOn_const.mul (hp.comp
    ((contDiff_id.sub contDiff_const).div_const _).contDiffOn (mapsTo_upperHalf_div hr)))

end Coordinates

/-- A scale at which a motion is seen near the marked points. -/
theorem Motion.IsMotion.exists_scale {U : Type*} {m : Motion U} {X : Finset ℝ} (h : m.IsMotion X) :
    ∃ δ > 0, ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∉ K, m.part z = 0) ∧ ∀ a ∈ X,
      (∀ z ∈ K, δ ≤ ‖z - a‖) ∧ (∀ b ∈ X, b ≠ a → 2 * δ ≤ |b - a|) ∧
      ∀ q, m.IsSmall q → ∃ b c : ℝ, 0 < c ∧
        ∀ z ∈ upperHalf, ‖z - a‖ ≤ δ → m.map q z = b + c * (z - a) := by
  obtain ⟨K, hK, hX, h0⟩ := h.support
  have key : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a ∈ X, (∀ z ∈ K, δ ≤ ‖z - a‖) ∧
      (∀ b ∈ X, b ≠ a → 2 * δ ≤ |b - a|) ∧ ∀ q, m.IsSmall q → ∃ b c : ℝ, 0 < c ∧
        ∀ z ∈ upperHalf, ‖z - a‖ ≤ δ → m.map q z = b + c * (z - a) := by
    refine (Filter.eventually_all_finset X).2 fun a ha => .and ?_ (.and ?_ ?_)
    · obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds (hX a ha))
      filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ z hz
      by_contra h2
      exact h1 (mem_ball_iff_norm.2 ((not_le.1 h2).trans_le hδ.2)) hz
    · refine (Filter.eventually_all_finset X).2 fun b _ => ?_
      by_cases hb : b = a
      · exact .of_forall fun _ h => absurd hb h
      filter_upwards [Ioc_mem_nhdsGT (half_pos (abs_pos.2 (sub_ne_zero.2 hb)))] with δ hδ _
      linarith [hδ.2]
    · obtain ⟨ρ, hρ, h1⟩ := h.affine a ha
      filter_upwards [Ioc_mem_nhdsGT hρ] with δ hδ q hq
      obtain ⟨b, c, hc, h2⟩ := h1 q hq
      exact ⟨b, c, hc, fun z hz h3 => h2 z hz (h3.trans hδ.2)⟩
  obtain ⟨δ, h1, hδ⟩ := (key.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, K, hK, h0, h1⟩

/-- A radius within which motions are seen. -/
theorem Motion.IsMotion.exists_radius {ι : Type*} [Finite ι] {U' : ι → Type*}
    {m' : ∀ i, Motion (U' i)} {X' : ι → Finset ℝ} (h' : ∀ i, (m' i).IsMotion (X' i)) (R : ℝ) :
    ∃ R' > 0, R < R' ∧ ∃ K : ι → Set ℂ, ∀ i, IsCompact (K i) ∧ (∀ z ∉ K i, (m' i).part z = 0) ∧
      (∀ z ∈ K i, ‖z‖ < R') ∧ ∀ a ∈ X' i, (a : ℂ) ∉ K i ∧ |a| < R' := by
  choose K hK hX h0 using fun i => (h' i).support
  have key : ∀ᶠ R' : ℝ in atTop, ∀ i, (∀ z ∈ K i, ‖z‖ < R') ∧ ∀ a ∈ X' i, |a| < R' := by
    refine eventually_all.2 fun i => .and ?_ ?_
    · obtain ⟨C, hC⟩ := (hK i).isBounded.exists_norm_le
      filter_upwards [eventually_gt_atTop C] with R' h z hz
      exact (hC z hz).trans_lt h
    · exact (Filter.eventually_all_finset _).2 fun a _ => eventually_gt_atTop _
  obtain ⟨R', ⟨h1, h2⟩, h3⟩ :=
    ((key.and (eventually_gt_atTop R)).and (eventually_gt_atTop 0)).exists
  exact ⟨R', h3, h2, K, fun i => ⟨hK i, h0 i, (h1 i).1, fun a ha => ⟨hX i a ha, (h1 i).2 a ha⟩⟩⟩

section Disjoint

variable {E ι : Type*} [AddCommGroup E] [Fintype ι] {S : Set E} {D : ι → Set E} {f : ι → E → E}

omit [AddCommGroup E] in
theorem mapsTo_inter_of_bijOn {D : Set E} {f : E → E} (hf : BijOn f S S) (h : ∀ z ∉ D, f z = z) :
    MapsTo f (S ∩ D) D := fun z hz => by
  by_contra h1
  have h2 := hf.injOn (hf.mapsTo hz.1) hz.1 (h _ h1)
  exact h1 (mem_of_eq_of_mem h2 hz.2)

theorem add_sum_eq (hD : Pairwise (Function.onFun Disjoint D)) (h : ∀ i, ∀ z ∉ D i, f i z = z)
    {i : ι} {z : E} (hz : z ∈ D i) : z + ∑ i, (f i z - z) = f i z := by
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), add_sub_cancel]
  rw [h j z (disjoint_left.1 (hD hj.symm) hz), sub_self]

/-- Bijections that move points of disjoint sets only. -/
theorem bijOn_add_sum (hD : Pairwise (Function.onFun Disjoint D)) (h : ∀ i, ∀ z ∉ D i, f i z = z)
    (hf : ∀ i, BijOn (f i) S S) : BijOn (fun z => z + ∑ i, (f i z - z)) S S := by
  have hin {i : ι} {z : E} (hz : z ∈ D i) : z + ∑ i, (f i z - z) = f i z := add_sum_eq hD h hz
  have hout {z : E} (hz : ∀ i, z ∉ D i) : z + ∑ i, (f i z - z) = z := by
    rw [Finset.sum_eq_zero fun i _ => by rw [h i z (hz i), sub_self], add_zero]
  have hiff {i : ι} {z : E} (hz : z ∈ S) : z + ∑ i, (f i z - z) ∈ D i ↔ z ∈ D i := by
    refine ⟨fun h1 => ?_, fun h1 => hin h1 ▸ mapsTo_inter_of_bijOn (hf i) (h i) ⟨hz, h1⟩⟩
    by_cases h2 : ∃ j, z ∈ D j
    · obtain ⟨j, hj⟩ := h2
      rw [hin hj] at h1
      by_contra h3
      have h4 : j ≠ i := by
        rintro rfl
        exact h3 hj
      exact disjoint_left.1 (hD h4) (mapsTo_inter_of_bijOn (hf j) (h j) ⟨hz, hj⟩) h1
    · rwa [hout (not_exists.1 h2)] at h1
  refine ⟨fun z hz => ?_, fun z hz w hw hzw => ?_, fun w hw => ?_⟩
  · by_cases h2 : ∃ j, z ∈ D j
    · obtain ⟨j, hj⟩ := h2
      exact mem_of_eq_of_mem (hin hj) ((hf j).mapsTo hz)
    · exact mem_of_eq_of_mem (hout (not_exists.1 h2)) hz
  · simp only at hzw
    by_cases h2 : ∃ j, z ∈ D j
    · obtain ⟨j, hj⟩ := h2
      have hj' : w ∈ D j := (hiff hw).1 (hzw ▸ (hiff hz).2 hj)
      rw [hin hj, hin hj'] at hzw
      exact (hf j).injOn hz hw hzw
    · have h3 (j : ι) : w ∉ D j := fun hj => h2 ⟨j, (hiff hz).1 (hzw ▸ (hiff hw).2 hj)⟩
      rwa [hout (not_exists.1 h2), hout h3] at hzw
  · by_cases h2 : ∃ j, w ∈ D j
    · obtain ⟨j, hj⟩ := h2
      obtain ⟨z, hz, rfl⟩ := (hf j).surjOn hw
      have hj' : z ∈ D j := by
        by_contra h3
        exact h3 (h j z h3 ▸ hj)
      exact ⟨z, hz, hin hj'⟩
    · exact ⟨w, hw, hout (not_exists.1 h2)⟩

end Disjoint

end KnotContact.Gluing
