/-
A line in the circle of times of a surgery triangle.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Clock

/-!
# The circle of times without a point

The circle of the times of a surgery triangle without the time of one level is a line.  Its
coordinate is chosen such that far out it gives the times of the ends into which the neck about the
level is cut.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.exists_coordinate`: coordinates from increasing functions.
* `FurtherProofs.InstantonKnot.Circuit.exists_lineCoordinate`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

/-- A step between the times one and two. -/
private def step (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

/-- An increasing function onto the interval from zero to three. -/
private def lineTime (t : ℝ) : ℝ :=
  3 / 2 + t / 2 + step t * (3 / 2 - t⁻¹ / 2 - t / 2) - step (-t) * (3 / 2 + t⁻¹ / 2 + t / 2)

private theorem step_eq_zero {t : ℝ} (h : t ≤ 1) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem step_eq_one {t : ℝ} (h : 2 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem lineTime_neg (t : ℝ) : lineTime (-t) = 3 - lineTime t := by
  rw [lineTime, lineTime, neg_neg, inv_neg]
  ring

private theorem lineTime_of_two_le {t : ℝ} (h : 2 ≤ t) : lineTime t = 3 - t⁻¹ / 2 := by
  rw [lineTime, step_eq_one h, step_eq_zero (by linarith)]
  ring

/-- The function is increasing at positive times. -/
private theorem exists_hasDerivAt_of_nonneg {t : ℝ} (h : 0 ≤ t) :
    ContDiffAt ℝ ∞ lineTime t ∧ ∃ u > 0, HasDerivAt lineTime u t := by
  rcases lt_or_ge t 1 with h1 | h1
  · have h2 : lineTime =ᶠ[𝓝 t] fun t => 3 / 2 + t / 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (-1) 1 from ⟨by linarith, h1⟩)] with s hs
      rw [lineTime, step_eq_zero hs.2.le, step_eq_zero (by linarith [hs.1])]
      ring
    exact ⟨ContDiffAt.congr_of_eventuallyEq (by fun_prop) h2, 1 / 2, by norm_num,
      HasDerivAt.congr_of_eventuallyEq (((hasDerivAt_id t).div_const 2).const_add _) h2⟩
  have h0 : t ≠ 0 := by linarith
  have h2 : lineTime =ᶠ[𝓝 t] fun t => 3 / 2 + t / 2 + step t * (3 / 2 - t⁻¹ / 2 - t / 2) := by
    filter_upwards [lt_mem_nhds (show -1 < t by linarith)] with s hs
    rw [lineTime, step_eq_zero (t := -s) (by linarith)]
    ring
  have h3 : ContDiff ℝ ∞ step := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨ContDiffAt.congr_of_eventuallyEq ?_ h2, ?_⟩
  · have h4 : ContDiffAt ℝ ∞ (fun t : ℝ => t⁻¹) t := contDiffAt_inv ℝ h0
    have h5 := h3.contDiffAt (x := t)
    fun_prop
  rcases lt_or_ge 2 t with h4 | h4
  · have h5 : lineTime =ᶠ[𝓝 t] fun t => 3 - t⁻¹ / 2 := by
      filter_upwards [lt_mem_nhds h4] with s hs using lineTime_of_two_le hs.le
    refine ⟨(t ^ 2)⁻¹ / 2, by positivity, HasDerivAt.congr_of_eventuallyEq
      ((((hasDerivAt_inv h0).div_const 2).const_sub 3).congr_deriv (by ring)) h5⟩
  have h5 := (h3.differentiable (by simp) t).hasDerivAt
  have h6 : 0 ≤ deriv step t := (Real.smoothTransition.monotone.comp
    fun a b h => sub_le_sub_right h 1).deriv_nonneg
  have h7 := (((hasDerivAt_id' t).div_const 2).const_add (3 / 2)).fun_add
    (h5.fun_mul ((((hasDerivAt_inv h0).div_const 2).const_sub (3 / 2)).fun_sub
      ((hasDerivAt_id' t).div_const 2)))
  refine ⟨_, ?_, h7.congr_of_eventuallyEq h2⟩
  have h7 : 0 ≤ step t := Real.smoothTransition.nonneg _
  have h8 : step t ≤ 1 := Real.smoothTransition.le_one _
  have h9 : 0 < (t ^ 2)⁻¹ := by positivity
  have h10 : 0 ≤ 3 / 2 - t⁻¹ / 2 - t / 2 := by
    have : t⁻¹ ≤ 3 - t := by
      rw [inv_le_comm₀ (by linarith) (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h11 := mul_nonneg h6 h10
  rcases h8.lt_or_eq with h12 | h12
  · nlinarith [mul_nonneg h7 h9.le]
  · rw [h12]
    linarith

/-- The function is increasing. -/
private theorem exists_hasDerivAt_lineTime (t : ℝ) :
    ContDiffAt ℝ ∞ lineTime t ∧ ∃ u > 0, HasDerivAt lineTime u t := by
  rcases le_total 0 t with h | h
  · exact exists_hasDerivAt_of_nonneg h
  obtain ⟨h1, u, hu, h2⟩ := exists_hasDerivAt_of_nonneg (neg_nonneg.2 h)
  have h3 : lineTime = fun s => 3 - lineTime (-s) := funext fun s => by rw [lineTime_neg]; ring
  rw [h3]
  refine ⟨contDiffAt_const.sub (h1.comp t contDiff_neg.contDiffAt), u, hu, ?_⟩
  exact ((h2.scomp t (hasDerivAt_neg t)).const_sub 3).congr_deriv (by simp)

private theorem lineTime_of_le {t : ℝ} (h : t ≤ -2) : lineTime t = (-t)⁻¹ / 2 := by
  rw [← neg_neg t, lineTime_neg, lineTime_of_two_le (by linarith), neg_neg]
  ring

private theorem deriv_lineTime_pos (t : ℝ) : 0 < deriv lineTime t := by
  obtain ⟨-, u, hu, h⟩ := exists_hasDerivAt_lineTime t
  exact h.deriv ▸ hu

private theorem strictMono_lineTime : StrictMono lineTime :=
  strictMono_of_deriv_pos deriv_lineTime_pos

private theorem range_lineTime : range lineTime = Ioo 0 3 := by
  have h1 (t : ℝ) : lineTime t < 3 := by
    refine (strictMono_lineTime.monotone (le_max_left t 2)).trans_lt ?_
    rw [lineTime_of_two_le (le_max_right t 2)]
    have : 0 < (max t 2)⁻¹ := inv_pos.2 (two_pos.trans_le (le_max_right t 2))
    linarith
  refine Subset.antisymm ?_ fun u hu => ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨by linarith [h1 (-t), lineTime_neg t], h1 t⟩
  have h2 : Continuous lineTime := continuous_iff_continuousAt.2 fun t =>
    (exists_hasDerivAt_lineTime t).1.continuousAt
  have h3 {v : ℝ} (hv : 0 < v) : ∃ t, 3 - v ≤ lineTime t := by
    refine ⟨max 2 v⁻¹, ?_⟩
    rw [lineTime_of_two_le (le_max_left _ _)]
    have h4 : (max 2 v⁻¹)⁻¹ ≤ v := inv_le_of_inv_le₀ hv (le_max_right _ _)
    have h5 : 0 < (max 2 v⁻¹)⁻¹ := inv_pos.2 (two_pos.trans_le (le_max_left _ _))
    linarith
  obtain ⟨a, ha⟩ := h3 hu.1
  obtain ⟨b, hb⟩ := h3 (sub_pos.2 hu.2)
  exact mem_range_of_exists_le_of_exists_ge h2 ⟨-a, by linarith [lineTime_neg a]⟩ ⟨b, by linarith⟩

theorem clock_natCast (k : Fin 3) : clock k = -root k := by
  have h := clock_add_half k 0
  rw [zero_div, add_zero, mul_zero, zero_add] at h
  rw [h]
  ext
  simp

/-- The times of one turn between two times of the level `k`. -/
theorem image_clock_Ioo_add_three (k : Fin 3) : clock '' Ioo k (k + 3) = {-root k}ᶜ := by
  rw [← clock_natCast]
  ext z
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨t, ht, rfl⟩ h
    exact ht.1.ne' (eq_of_clock_eq h (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  obtain ⟨u, rfl⟩ : ∃ u, clock u = z := by
    refine ⟨3 * (Complex.arg z / Real.pi - 1) / 2,
      (congrArg Circle.exp ?_).trans (Circle.exp_arg z)⟩
    field_simp
    ring
  have h1 := toIcoMod_mem_Ico (three_pos : (0 : ℝ) < 3) k u
  have h2 : clock u = clock (toIcoMod three_pos (k : ℝ) u) := clock_eq_clock_iff.2
    ⟨toIcoDiv three_pos (k : ℝ) u, by rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩
  rw [h2] at hz ⊢
  exact mem_image_of_mem _ ⟨h1.1.lt_of_ne fun h => hz (congrArg clock h.symm), h1.2⟩

/-- An increasing function onto the interval from zero to three is a coordinate of the circle of
times without the time of the level `k`. -/
theorem exists_coordinate (k : Fin 3) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, 0 < deriv f t) (hr : range f = Ioo 0 3) :
    ∃ c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞, c.source = univ ∧ c.target = {-root k}ᶜ ∧
      Manifold3.realLine.Preserves Surface.circleOrientation c ∧ ∀ t, c t = clock (k + f t) := by
  have h0 : (fun t => clock (k + f t)) = (fun t => clock (k + 1 * t)) ∘ f :=
    funext fun t => by simp
  have h (t : ℝ) : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
  have h1 (t : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t => clock (k + f t)) t := by
    have h2 : Function.Bijective fun a : ℝ => a * deriv f t :=
      ⟨mul_left_injective₀ (hf' t).ne', fun a => ⟨a / deriv f t, div_mul_cancel₀ a (hf' t).ne'⟩⟩
    have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f t := by
      refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (.of_forall hf.contMDiff) ?_
      rw [mfderiv_eq_fderiv, (h t).hasFDerivAt.fderiv]
      exact h2
    rw [h0]
    exact h3.comp _ _ (isLocalDiffeomorph_clock one_ne_zero _ _)
  have h2 (t : ℝ) : f t ∈ Ioo 0 3 := hr ▸ mem_range_self t
  have h3 : Function.Injective fun t => clock (k + f t) := fun s t hst => by
    refine (strictMono_of_deriv_pos hf').injective (add_left_cancel (eq_of_clock_eq hst ?_))
    rw [add_sub_add_left_eq_sub, abs_lt]
    exact ⟨by linarith [(h2 s).1, (h2 t).2], by linarith [(h2 s).2, (h2 t).1]⟩
  obtain ⟨c, hc, hc', h4⟩ :=
    exists_partialDiffeomorph_of_injOn (fun t _ => h1 t) h3.injOn isOpen_univ
  refine ⟨c, hc, ?_, ?_, congrFun h4⟩
  · have h5 : range (fun t => clock (k + f t)) = clock '' ((fun u => (k : ℝ) + u) '' range f) := by
      rw [← range_comp, ← range_comp]
      rfl
    rw [hc', image_univ, h5, hr, image_const_add_Ioo, add_zero, image_clock_Ioo_add_three]
  · rw [h4, h0]
    exact fun t => Orientation.PreservesAt.comp (preserves_clock one_pos _ _)
      (Orientation.preservesAt_ofModel_of_hasDerivAt_pos (h t) (hf' t) _)
      ((isLocalDiffeomorph_clock one_ne_zero _).contMDiff.mdifferentiableAt (n := ∞) (by simp))
      (h t).differentiableAt.mdifferentiableAt

/-- **The line coordinate** of the circle of times without the time of the level `k`. -/
theorem exists_lineCoordinate (k : Fin 3) :
    ∃ c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞, c.source = univ ∧ c.target = {-root k}ᶜ ∧
      Manifold3.realLine.Preserves Surface.circleOrientation c ∧
      (∀ t ≤ -2, c t = clock (k + (-t)⁻¹ / 2)) ∧ ∀ t ≥ 2, c t = clock (k - t⁻¹ / 2) := by
  obtain ⟨c, hc, hc', ho, h⟩ := exists_coordinate k
    (contDiff_iff_contDiffAt.2 fun t => (exists_hasDerivAt_lineTime t).1)
    deriv_lineTime_pos range_lineTime
  refine ⟨c, hc, hc', ho, fun t ht => ?_, fun t ht => ?_⟩
  · rw [h, lineTime_of_le ht]
  · rw [h]
    refine clock_eq_clock_iff.2 ⟨1, ?_⟩
    rw [lineTime_of_two_le ht]
    push_cast
    ring

end FurtherProofs.InstantonKnot.Circuit
