/-
The cylinders of one setting of compactness and the curves of another one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedStiffness
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniformLimits

/-!
# Cylinders of one setting and curves of another one

Curves for a target that the scalings keep, near translates of a homogeneous map on half annuli,
converge to it after a change of coordinates, so the map is a curve for this target.  A cylinder of
one setting is therefore stiff for the target of another one: either it is a cylinder there too, or
no curve comes near it.

## Main results

* `KnotContact.Compactness.exists_forall_not_isNearTranslate`: maps that are no curves.
* `KnotContact.Compactness.IsSetting.isStiff`: cylinders are stiff for other settings.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {ι ι' : Type*} {T T₀ : Target} {L : Set Phase} {R κ : ℝ} {W : ℂ → Phase}
  {V : Cylinders ι} {V' : Cylinders ι'}

/-- **Homogeneous maps that are no curves** have no curves nearby. -/
theorem exists_forall_not_isNearTranslate (h : IsFamily {S | S.IsSame T})
    (hL : IsLagrangianCone L) (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      W (a * z) = scaleFibre (a ^ κ) (W z)) (hWs : ContDiffOn ℝ ∞ W ({0}ᶜ ∩ upperHalf))
    (hW : ∀ z ∈ upperHalf, z ≠ 0 → (W z).2 ≠ 0) (hWR : ∀ z ∈ upperHalf, z ≠ 0 → ‖(W z).1‖ ≤ R)
    (hno : ¬ IsBoundedCurve T L R upperHalf {0}ᶜ W) :
    ∃ η > 0, ∀ (u : ℂ → Phase) (x r : ℝ), 0 < r →
      IsBoundedCurve T L R upperHalf {z | r < ‖z - x‖ ∧ ‖z - x‖ < 2 * r} u →
        ¬ IsNearTranslate W η u x r (2 * r) := by
  by_contra hcon
  push Not at hcon
  choose u x r hr hu hnear using fun n : ℕ => hcon (1 / (n + 1 : ℝ)) (by positivity)
  choose s hs hsu using hnear
  refine hno ?_
  set D : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 2} with hDdef
  have hD : IsOpen D :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hD0 {z : ℂ} (hz : z ∈ D) : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz.1)
  have hpow (n : ℕ) : 0 < r n ^ κ := Real.rpow_pos_of_pos (hr n) κ
  set c : ℕ → ℝ := fun n => (s n * r n ^ κ)⁻¹ with hc
  have hc0 (n : ℕ) : 0 < c n := inv_pos.2 (mul_pos (hs n) (hpow n))
  have hmul {a : ℝ} (ha : 0 < a) (z : ℂ) : (a : ℂ) * z ∈ upperHalf ↔ z ∈ upperHalf := by
    simp [upperHalf, mul_nonneg_iff_of_pos_left ha]
  set v : ℕ → ℂ → Phase := fun n z => scaleFibre (c n) (u n (x n + r n * z)) with hv
  have hnorm (n : ℕ) (z : ℂ) : ‖(x n : ℂ) + r n * z - x n‖ = r n * ‖z‖ := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr n).le]
  have hupper (n : ℕ) (z : ℂ) : (x n : ℂ) + r n * z ∈ upperHalf ↔ z ∈ upperHalf := by
    rw [← hmul (hr n) z]
    simp [upperHalf]
  have hvc (n : ℕ) : IsBoundedCurve (T.scale (c n)⁻¹) L R upperHalf D (v n) := by
    refine ((hu n).rescale hL (h.apply_apply T (.refl T)) uniqueDiffOn_upperHalf (hr n) (hc0 n) hD
      fun y hy => ⟨?_, hupper n y⟩).1
    show r n < ‖(x n : ℂ) + r n * y - x n‖ ∧ ‖(x n : ℂ) + r n * y - x n‖ < 2 * r n
    rw [hnorm]
    exact ⟨lt_mul_of_one_lt_right (hr n) hy.1, by
      rw [mul_comm]
      exact mul_lt_mul_of_pos_right hy.2 (hr n)⟩
  have hrel (n : ℕ) (z : ℂ) (hz : z ∈ D ∩ upperHalf) : relDist (v n z) (W z) ≤ 1 / (n + 1 : ℝ) := by
    have h1 := hsu n (x n + r n * z) ((hupper n z).2 hz.2)
    rw [hnorm, add_sub_cancel_left, hκ _ (hr n) z hz.2 (hD0 hz.1), scaleFibre_scaleFibre] at h1
    have h2 := h1 (le_mul_of_one_le_right (hr n).le hz.1.1.le) (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hz.1.2.le (hr n).le)
    rwa [← relDist_scaleFibre (hc0 n), scaleFibre_scaleFibre, hc,
      inv_mul_cancel₀ (mul_pos (hs n) (hpow n)).ne', show scaleFibre 1 (W z) = W z by
        simp [scaleFibre]] at h2
  -- the limit is a curve on the half annulus
  have hK : IsCompact ((closedBall (0 : ℂ) 2 \ ball 0 1) ∩ upperHalf) :=
    ((isCompact_closedBall _ _).diff isOpen_ball).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun z => (W z).2)
    ((hWs.continuousOn.mono fun z hz => ⟨by
      rintro rfl
      simpa using hz.1.2, hz.2⟩).snd)
  have hM' {z : ℂ} (hz : z ∈ D ∩ upperHalf) : ‖(W z).2‖ ≤ M :=
    hM z ⟨⟨by simpa using hz.1.2.le, by simpa using hz.1.1.le⟩, hz.2⟩
  have hWD : ContDiffOn ℝ ∞ W (D ∩ upperHalf) := hWs.mono fun z hz => ⟨hD0 hz.1, hz.2⟩
  have hWD' : MapsTo W (D ∩ upperHalf) punctured := fun z hz => hW z hz.2 (hD0 hz.1)
  have hunif : TendstoUniformlyOn v W atTop (D ∩ upperHalf) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have h1 : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) * (1 + |M|)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (1 + |M|)
    filter_upwards [h1.eventually_lt_const hε] with n hn z hz
    refine lt_of_le_of_lt ?_ hn
    have h2 := hrel n z hz
    have h3 := norm_snd_sub_le (hWD' hz) (v n z)
    have h4 : ‖(v n z).1 - (W z).1‖ ≤ relDist (v n z) (W z) :=
      le_add_of_nonneg_right (by positivity)
    have h5 := relDist_nonneg (v n z) (W z)
    have h6 := (hM' hz).trans (le_abs_self M)
    have h7 := abs_nonneg M
    rw [dist_comm, dist_eq_norm]
    refine max_le (?_ : ‖(v n z).1 - (W z).1‖ ≤ _) (?_ : ‖(v n z).2 - (W z).2‖ ≤ _)
    · nlinarith
    · nlinarith [norm_nonneg (W z).2]
  have hvD (z : ℂ) (hz : z ∈ D ∩ upperHalf) : ∃ r > 0, ∀ᶠ n in atTop,
      IsCurve (T.scale (c n)⁻¹).acs L upperHalf (ball z r) (v n) := by
    obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hD z hz.1
    exact ⟨ρ, hρ, .of_forall fun n => (hvc n).toIsCurve.mono isOpen_ball hρD⟩
  have hsame (n : ℕ) : (T.scale (c n)⁻¹).IsSame T :=
    h.scale_mem T (.refl T) _ (inv_pos.2 (hc0 n))
  have hWcurve : IsCurve T.acs L upperHalf D W :=
    (h.tendstoSmoothlyOn hL (.inr rfl) hD hsame hvD hWD.continuousOn hWD'
      hunif.tendstoLocallyUniformlyOn).isCurve hWD hWD' hD (.inr rfl) hL
        (Target.tendstoTarget_of_isSame hsame) (h.contDiffOn_acs T (.refl T)) hvD
  -- the map is homogeneous, so it is a curve everywhere
  have key (z : ℂ) (hz : z ≠ 0) : ∃ B, z ∈ B ∧ IsCurve T.acs L upperHalf B W := by
    have hz0 := norm_pos_iff.2 hz
    set a := 3 / (2 * ‖z‖)
    have ha : 0 < a := by positivity
    set B : Set ℂ := (fun w => ((0 : ℂ) + a * w)) ⁻¹' D
    have hB : IsOpen B := hD.preimage (by fun_prop)
    have h1 : IsBoundedCurve T L R upperHalf D W := ⟨hWcurve, fun w hw => hWR w hw.2 (hD0 hw.1)⟩
    have hs0 : 0 < (a ^ κ)⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos ha κ)
    have h2 := (h1.rescale hL (h.apply_apply T (.refl T)) uniqueDiffOn_upperHalf (b := 0) ha hs0
      hB fun y hy => ⟨hy, by rw [zero_add, hmul ha]⟩).1
    have h3 := h2.toIsCurve.congr (h.scale_mem T (.refl T) _ (inv_pos.2 hs0)).1
    have hB0 {w : ℂ} (hw : w ∈ B) : w ≠ 0 := by
      rintro rfl
      exact hD0 hw (by simp)
    have h4 : EqOn (fun ζ : ℂ => scaleFibre (a ^ κ)⁻¹ (W (0 + a * ζ))) W (B ∩ upperHalf) :=
      fun w hw => by
        simp only [zero_add]
        rw [hκ a ha w hw.2 (hB0 hw.1),
          scaleFibre_inv_scaleFibre (Real.rpow_pos_of_pos ha κ).ne']
    refine ⟨B, ?_, hB, h3.contDiffOn.congr fun w hw => (h4 hw).symm, h3.mapsTo.congr h4,
      fun w hw => ?_, fun w hw => ?_⟩
    · have h5 : ‖(0 : ℂ) + a * z‖ = 3 / 2 := by
        rw [zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
        simp only [a]
        field_simp
      exact ⟨by rw [h5]; norm_num, by rw [h5]; norm_num⟩
    · have h5 := h3.holomorphic w hw
      have h6 : (fun ζ : ℂ => scaleFibre (a ^ κ)⁻¹ (W (0 + a * ζ))) =ᶠ[𝓝[upperHalf] w] W := by
        filter_upwards [inter_mem_nhdsWithin _ (hB.mem_nhds hw.1)] with y hy
        exact h4 ⟨hy.2, hy.1⟩
      have h7 : scaleFibre (a ^ κ)⁻¹ (W (0 + a * w)) = W w := h4 hw
      rwa [h6.fderivWithin_eq h7, h7] at h5
    · rw [← h4 ⟨hw.1, (isClosed_le continuous_const Complex.continuous_im).frontier_subset hw.2⟩]
      exact h3.boundary hw
  refine ⟨⟨isOpen_compl_singleton, hWs, fun z hz => hW z hz.2 hz.1, fun z hz => ?_, fun z hz => ?_⟩,
    fun z hz => hWR z hz.2 hz.1⟩
  · obtain ⟨B, hzB, hB⟩ := key z hz.1
    exact hB.holomorphic z ⟨hzB, hz.2⟩
  · obtain ⟨B, hzB, hB⟩ := key z hz.1
    exact hB.boundary ⟨hzB, hz.2⟩

/-- **The cylinders of one setting are stiff for the target of another one.** -/
theorem IsSetting.isStiff (h₀ : IsSetting {S | S.IsSame T₀} L R V)
    (h : IsSetting {S | S.IsSame T} L R V') (i : ι) : IsStiff {S | S.IsSame T} L R (V.map i) := by
  obtain ⟨κ, hκ0, hκ⟩ := h₀.exists_exponent i
  obtain ⟨T', hT', hV, -⟩ := h₀.isBoundedCurve i
  have hW (z : ℂ) (hz : z ∈ upperHalf) (hz0 : z ≠ 0) := h₀.map_snd_ne_zero i hz hz0
  by_cases hcurve : IsBoundedCurve T L R upperHalf {0}ᶜ (V.map i)
  · have hd (z : ℂ) (hz : z ∈ upperHalf) (hz0 : z ≠ 0) :
        T.density upperHalf (V.map i) z = 0 := by
      have h1 := hV.contDiffOn.differentiableOn (by simp) z ⟨hz0, hz⟩
      rw [inter_comm, differentiableWithinAt_inter (hV.isOpen.mem_nhds hz0)] at h1
      exact T.density_eq_zero (fun c hc => h.isFamily.scale_mem T (.refl T) c hc)
        (((h.isFamily.contDiffOn_weight T (.refl T)).contDiffAt
          (isOpen_punctured.mem_nhds (hW z hz hz0))).differentiableAt (by simp)) (hW z hz hz0)
        (fun a ha => hκ a ha z hz hz0) h1 hz hz0
    obtain ⟨y, hy⟩ | ⟨j, -, s, hs, hj⟩ := h.exists_eq_or T (.refl T) _ hcurve hd
    · obtain ⟨z, hz, hz0, h1⟩ := h₀.exists_norm_eq i one_pos one_pos
      obtain ⟨z', hz', hz0', h2⟩ := h₀.exists_norm_eq i one_pos two_pos
      rw [hy z hz hz0] at h1
      rw [hy z' hz' hz0', h1] at h2
      norm_num at h2
    · have hnear {η r r' x : ℝ} {u : ℂ → Phase} (hr : 0 < r) :
          IsNearTranslate (V.map i) η u x r r' ↔ IsNearTranslate (V'.map j) η u x r r' := by
        have hz0 {z : ℂ} (h1 : r ≤ ‖z - x‖) : z - x ≠ 0 := norm_pos_iff.1 (hr.trans_le h1)
        have hz1 {z : ℂ} (hz : z ∈ upperHalf) : z - x ∈ upperHalf := by simpa [upperHalf] using hz
        constructor
        · rintro ⟨t, ht, h1⟩
          refine ⟨t * s, mul_pos ht hs, fun z hz h2 h3 => ?_⟩
          rw [← scaleFibre_scaleFibre, ← hj _ (hz1 hz) (hz0 h2)]
          exact h1 z hz h2 h3
        · rintro ⟨t, ht, h1⟩
          refine ⟨t / s, div_pos ht hs, fun z hz h2 h3 => ?_⟩
          rw [hj _ (hz1 hz) (hz0 h2), scaleFibre_scaleFibre, div_mul_cancel₀ t hs.ne']
          exact h1 z hz h2 h3
      intro η hη
      obtain ⟨η', hη', h1⟩ := h.stiff j η hη
      exact ⟨η', hη', fun S hS u x r r' hr hrr hu hwin => (hnear hr).2 (h1 S hS u x r r' hr hrr hu
        fun t ht ht' => (hnear (hr.trans_le ht)).1 (hwin t ht ht'))⟩
  · obtain ⟨η', hη', h1⟩ := exists_forall_not_isNearTranslate h.isFamily h.isLagrangianCone hκ
      hV.contDiffOn hW (fun z hz hz0 => hV.norm_le z ⟨hz0, hz⟩) hcurve
    refine fun η _ => ⟨η', hη', fun S hS u x r r' hr hrr hu hwin => ?_⟩
    have hn : Continuous fun z : ℂ => ‖z - x‖ := by fun_prop
    exact (h1 u x r hr ((hS.isBoundedCurve hu).mono ((isOpen_lt continuous_const hn).inter
      (isOpen_lt hn continuous_const)) fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        (hwin r le_rfl hrr)).elim

end KnotContact.Compactness
