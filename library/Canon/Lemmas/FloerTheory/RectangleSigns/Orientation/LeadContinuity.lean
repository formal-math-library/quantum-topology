/-
Continuity of the coefficient of the time derivative along a path of sections.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.FrameBounds
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.FieldOperators
import Canon.Lemmas.FloerTheory.RectangleSigns.Setting
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeff

/-!
# Structures along continuous sections in a frame

The fibre bounds of the coefficient of the time derivative make it, along translations and
sections that vary continuously, a field that is continuous uniformly in the point; so is its
conjugate by a bounded field of frames along the same sections.

## Main results

* `FloerTheory.RectangleSigns.isFieldContinuous_framedLead`: the continuity.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h ρ R r : ℝ} {U : Set (EuclideanSpace ℝ (Fin 0) × ℝ)}
  {a : TR.LeadCoeff d (EuclideanSpace ℝ (Fin 0) × ℝ)}
  {b : TR.ZeroCoeff d (EuclideanSpace ℝ (Fin 0) × ℝ)}

/-- Near a parameter the coefficient is bounded and Lipschitz in the parameter and the value,
uniformly in the point. -/
theorem exists_lead_lipschitz (hab : Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R a b)
    (hr : r < ρ) {δ₀ : ℝ} (hδ₀ : ((0, δ₀) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈ U) :
    ∃ η > 0, ∃ B, 0 ≤ B ∧ ∀ x ∈ openStrip, ∀ δ ∈ closedBall δ₀ η,
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        ‖a x (((0, δ) : EuclideanSpace ℝ (Fin 0) × ℝ), w)‖ ≤ B ∧
        ∀ δ' ∈ closedBall δ₀ η, ∀ w' ∈ closedBall (0 : Fin d → ℂ) r,
          ‖a x (((0, δ) : EuclideanSpace ℝ (Fin 0) × ℝ), w) -
              a x (((0, δ') : EuclideanSpace ℝ (Fin 0) × ℝ), w')‖ ≤
            B * (|δ - δ'| + ‖w - w'‖) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hab.isOpen _ hδ₀
  set K : Set (EuclideanSpace ℝ (Fin 0) × ℝ) := {0} ×ˢ closedBall δ₀ (ε / 2) with hKdef
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hKc : Convex ℝ (K ×ˢ closedBall (0 : Fin d → ℂ) r) :=
    ((convex_singleton _).prod (convex_closedBall _ _)).prod (convex_closedBall _ _)
  have hKU : K ⊆ U := by
    rintro ⟨u, δ⟩ ⟨hu, hδ⟩
    obtain rfl : u = 0 := hu
    refine hball ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simp [hε], (mem_closedBall.1 hδ).trans_lt (half_lt_self hε)⟩
  obtain ⟨B₀, hB₀⟩ := hab.bounded_lead K hKU hK r hr 0
  obtain ⟨B₁, hB₁⟩ := hab.bounded_lead K hKU hK r hr 1
  refine ⟨ε / 2, half_pos hε, |B₀| + |B₁|, by positivity, fun x hx δ hδ w hw => ?_⟩
  have hxp : x ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ) :=
    Punctured.interior_strip_subset (Punctured.interior_strip_eq_openStrip ▸ hx)
  have hz : (((0, δ) : EuclideanSpace ℝ (Fin 0) × ℝ), w) ∈ K ×ˢ closedBall (0 : Fin d → ℂ) r :=
    ⟨⟨rfl, hδ⟩, hw⟩
  refine ⟨?_, fun δ' hδ' w' hw' => ?_⟩
  · have := hB₀ x hxp _ hz
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hz' : (((0, δ') : EuclideanSpace ℝ (Fin 0) × ℝ), w') ∈ K ×ˢ closedBall (0 : Fin d → ℂ) r :=
    ⟨⟨rfl, hδ'⟩, hw'⟩
  have hd : ∀ z ∈ K ×ˢ closedBall (0 : Fin d → ℂ) r, DifferentiableAt ℝ (a x) z := fun z hz => by
    have hmem : z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ := ⟨hKU hz.1, closedBall_subset_ball hr hz.2⟩
    have h1 : ContDiffOn ℝ ∞ (a x) (U ×ˢ ball (0 : Fin d → ℂ) ρ) :=
      hab.contDiffOn_lead.comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq => ⟨hxp, hq⟩
    exact (h1.contDiffAt ((hab.isOpen.prod isOpen_ball).mem_nhds hmem)).differentiableAt (by simp)
  refine (hKc.norm_image_sub_le_of_norm_fderiv_le hd (C := |B₀| + |B₁|) (fun z hz => ?_) hz'
    hz).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · have := hB₁ x hxp z hz
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  · rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self, Prod.norm_mk, Prod.norm_mk, norm_zero,
      Real.norm_eq_abs, max_le_iff, max_le_iff]
    exact ⟨⟨by positivity, le_add_of_nonneg_right (norm_nonneg _)⟩,
      le_add_of_nonneg_left (abs_nonneg _)⟩

variable {Z : Type*} [TopologicalSpace Z] {s : Set Z} {δ : Z → ℝ} {hh : 1 / 5 ≤ h}
  {ξ : Z → RectangleW d hh} {Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d} {L L' : ℝ}

/-- A bounded field along continuous sections is continuous, uniformly in the point, and
bounded. -/
theorem IsBoundedField.isFieldContinuous (hQ : IsBoundedField h r Q L) (hξ : ContinuousOn ξ s)
    (hle : ∀ z ∈ s, ∀ x, ‖Punctured.rep (ξ z) x‖ ≤ r) :
    IsFieldContinuous (fun z x => Q (x, Punctured.rep (ξ z) x)) s ∧
      ∀ z ∈ s, ∃ B, ∀ x ∈ interior strip, ‖Q (x, Punctured.rep (ξ z) x)‖ ≤ B := by
  obtain ⟨K, -, hK'⟩ := Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_pair hh) (p := 4)
    (by norm_num) (by norm_num)
  refine ⟨fun z₀ hz₀ ε hε => ?_, fun z hz => ⟨L, fun x hx => hQ.value x
    (Punctured.interior_strip_eq_openStrip ▸ hx) _ (mem_closedBall_zero_iff.2 (hle z hz x))⟩⟩
  have h1 : Tendsto (fun z => L * (K * ‖ξ z - ξ z₀‖)) (𝓝[s] z₀) (𝓝 0) := by
    simpa using (((tendsto_iff_norm_sub_tendsto_zero.1 (hξ z₀ hz₀)).const_mul K)).const_mul L
  filter_upwards [h1.eventually_le_const hε, self_mem_nhdsWithin] with z hz hzs x hx
  refine ((hQ.lip x (Punctured.interior_strip_eq_openStrip ▸ hx) _
    (mem_closedBall_zero_iff.2 (hle z hzs x)) _ (mem_closedBall_zero_iff.2 (hle z₀ hz₀ x))).trans
      (mul_le_mul_of_nonneg_left ?_ hQ.nonneg)).trans hz
  refine le_trans (le_of_eq ?_) (hK' (ξ z - ξ z₀) x)
  rw [map_sub, Pi.sub_apply]

/-- The coefficient along continuous sections and translations is continuous, uniformly in the
point, and bounded. -/
theorem isFieldContinuous_lead
    (hab : Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R a b) (hr : r < ρ)
    (hδ : ContinuousOn δ s) (hδU : ∀ z ∈ s, ((0, δ z) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈ U)
    (hξ : ContinuousOn ξ s) (hle : ∀ z ∈ s, ∀ x, ‖Punctured.rep (ξ z) x‖ ≤ r) :
    IsFieldContinuous
        (fun z x => a x (((0, δ z) : EuclideanSpace ℝ (Fin 0) × ℝ), Punctured.rep (ξ z) x)) s ∧
      ∀ z ∈ s, ∃ B, ∀ x ∈ interior strip,
        ‖a x (((0, δ z) : EuclideanSpace ℝ (Fin 0) × ℝ), Punctured.rep (ξ z) x)‖ ≤ B := by
  obtain ⟨K, -, hK'⟩ := Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_pair hh) (p := 4)
    (by norm_num) (by norm_num)
  refine ⟨fun z₀ hz₀ ε hε => ?_, fun z hz => ?_⟩
  · obtain ⟨η, hη, B, hB, hlip⟩ := exists_lead_lipschitz hab hr (hδU z₀ hz₀)
    have h1 : Tendsto (fun z => B * (|δ z - δ z₀| + K * ‖ξ z - ξ z₀‖)) (𝓝[s] z₀) (𝓝 0) := by
      have h2 : Tendsto (fun z => |δ z - δ z₀|) (𝓝[s] z₀) (𝓝 0) := by
        simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.1 (hδ z₀ hz₀)
      simpa using (h2.add
        ((tendsto_iff_norm_sub_tendsto_zero.1 (hξ z₀ hz₀)).const_mul K)).const_mul B
    filter_upwards [h1.eventually_le_const hε, self_mem_nhdsWithin,
      (hδ z₀ hz₀).tendsto.eventually (closedBall_mem_nhds (δ z₀) hη)] with z hz hzs hδz x hx
    refine (((hlip x (Punctured.interior_strip_eq_openStrip ▸ hx) _ hδz _
      (mem_closedBall_zero_iff.2 (hle z hzs x))).2 _ (mem_closedBall_self hη.le) _
      (mem_closedBall_zero_iff.2 (hle z₀ hz₀ x))).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hB)).trans hz
    refine le_trans (le_of_eq ?_) (hK' (ξ z - ξ z₀) x)
    rw [map_sub, Pi.sub_apply]
  · obtain ⟨η, hη, B, -, hlip⟩ := exists_lead_lipschitz hab hr (hδU z hz)
    exact ⟨B, fun x hx => (hlip x (Punctured.interior_strip_eq_openStrip ▸ hx) _
      (mem_closedBall_self hη.le) _ (mem_closedBall_zero_iff.2 (hle z hz x))).1⟩

/-- **Structures in a frame along continuous sections** depend continuously on the parameter,
uniformly in the point. -/
theorem isFieldContinuous_framedLead
    (hab : Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R a b) (hr : r < ρ)
    (hδ : ContinuousOn δ s) (hδU : ∀ z ∈ s, ((0, δ z) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈ U)
    (hξ : ContinuousOn ξ s) (hle : ∀ z ∈ s, ∀ x, ‖Punctured.rep (ξ z) x‖ ≤ r)
    (hQ : IsBoundedField h r Q L) (hQ' : IsBoundedField h r (fun q => Ring.inverse (Q q)) L') :
    IsFieldContinuous (fun z x => Ring.inverse (Q (x, Punctured.rep (ξ z) x)) *
      a x (((0, δ z) : EuclideanSpace ℝ (Fin 0) × ℝ), Punctured.rep (ξ z) x) *
        Q (x, Punctured.rep (ξ z) x)) s := by
  obtain ⟨hi, hib⟩ := hQ'.isFieldContinuous hξ hle
  obtain ⟨hA, hAb⟩ := isFieldContinuous_lead hab hr hδ hδU hξ hle
  obtain ⟨hf, hfb⟩ := hQ.isFieldContinuous hξ hle
  refine (hi.mul hA hib hAb).mul hf (fun z hz => ?_) hfb
  obtain ⟨B₁, hB₁⟩ := hib z hz
  obtain ⟨B₂, hB₂⟩ := hAb z hz
  exact ⟨B₁ * B₂, fun x hx => (norm_mul_le _ _).trans (mul_le_mul (hB₁ x hx) (hB₂ x hx)
    (norm_nonneg _) ((norm_nonneg _).trans (hB₁ x hx)))⟩

end FloerTheory.RectangleSigns

end
