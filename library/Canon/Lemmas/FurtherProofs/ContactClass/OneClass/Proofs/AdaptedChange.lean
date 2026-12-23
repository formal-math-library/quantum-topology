/-
Changes of a one-form adapted to an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.CoreForm
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.GreatCircleFix

/-!
# Changes of an adapted form

A one-form whose differential vanishes on the pages outside a compact part of the tubes about the
binding can be added to an adapted form, if a large multiple of the core form is added too.  An
adapted form becomes a contact form without a change of its values on the pages.

## Main results

* `ContactClass.exists_coreFunction_eq_zero`: the core form vanishes on a compact set.
* `ContactClass.exists_isAdapted_add`: the sum is adapted.
* `ContactClass.exists_isContactForm_of_isAdapted`: the contact form.
-/

open Set Filter Module Manifold3 GaugeAnalysis.ContactExistence FarFloer.Contact
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L}

/-- The scaled tube keeps its angle. -/
theorem angle_scale {r : ℝ} (hr : 0 < r)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (i : Fin n) (t : ℝ) {w : ℂ}
    (hw : w ≠ 0) : π (T.scale r hr.ne' i (t, w)) = w / (‖w‖ : ℂ) := by
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [Knot.Tube.scale_apply, hπ i t _ (mul_ne_zero hc hw), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Complex.ofReal_mul, mul_div_mul_left _ _ hc]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {α ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The differential of the core form is positive on the half planes of the tubes near the
binding. -/
theorem extDeriv_core_tube_pos (i : Fin n) {p : ℝ × ℂ} (hp : p.2 ≠ 0) (hp1 : ‖p.2‖ < 1 / 2) :
    0 < Manifold.extDeriv (𝓡 3) (turningForm (coreFunction T)) (T i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), p.2)] := by
  have h1 : 0 < 1 / 4 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  rw [extDeriv_turningForm_coreFunction_apply, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]
  exact mul_pos (mul_pos four_pos (pow_pos (norm_pos_iff.2 hp) 2))
    (pow_pos (mul_pos (inv_pos.2 h1) (expNegInvGlue.pos_of_pos h1)) 2)

/-- The differential of the core form is not negative on the pages. -/
theorem extDeriv_core_nonneg (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)}
    (hb : b.orientation = o.toFun x) (h0 : (conj (π x) * dC π x (frame b 0)).im = 0)
    (h1 : (conj (π x) * dC π x (frame b 1)).im = 0)
    (h2 : 0 < (conj (π x) * dC π x (frame b 2)).im) :
    0 ≤ Manifold.extDeriv (𝓡 3) (turningForm (coreFunction T)) x ![frame b 0, frame b 1] := by
  by_cases hxT : x ∈ T.closedTube
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hxT
    have hp : p.2 ≠ 0 := fun hp => hx (mem_iUnion.2 ⟨i, p.1, by rw [← T.core i, ← hp]⟩)
    obtain ⟨r, hr, h4⟩ := exists_extDeriv_tube hB hT hπ i hp hb h0 h1 h2
    rw [h4, extDeriv_turningForm_coreFunction_apply, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
    positivity
  · have h4 : coreFunction T =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hxT] with y hy
      exact coreFunction_of_notMem fun hy' => hy <| iUnion_mono (fun i => image_mono
        (Set.prod_mono le_rfl Metric.ball_subset_closedBall))
          (T.closedTube_scale_subset_openTube _ (by norm_num [abs_of_pos]) hy')
    have h5 : ∀ v, dC (coreFunction T) x v = 0 := fun v =>
      congrArg (fun A : Space3 →L[ℝ] ℂ => A v) (h4.mfderiv_eq.trans mfderiv_const)
    rw [extDeriv_turningForm_apply contMDiff_coreFunction, h5, h5]
    simp

/-- On a compact set off the binding the core function of thin tubes vanishes. -/
theorem exists_coreFunction_eq_zero (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {G : Set M} (hG : IsCompact G)
    (hGL : ∀ x ∈ G, x ∉ ⋃ i, range (L i)) :
    ∃ (r : ℝ) (hr : 0 < r), ∀ x ∈ G, coreFunction (T.scale r hr.ne') x = 0 := by
  have hF := contMDiff_bookFunction (fun x hx => (hB.1 x hx).1) hπ
  obtain ⟨m, hm, hmG⟩ := hG.exists_forall_le' (a := 0) hF.continuous.norm.continuousOn fun x hx =>
    norm_pos_iff.2 (bookFunction_eq_norm_mul (fun x hx => (hB.1 x hx).2.1) hπ (hGL x hx)).2
  have hr : 0 < min m 1 := lt_min hm one_pos
  refine ⟨min m 1, hr, fun x hx => coreFunction_of_notMem fun h => ?_⟩
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
  have hn : ‖((min m 1 : ℝ) : ℂ) * ((1 / 2 : ℝ) * w)‖ ≤ min m 1 / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg one_half_pos.le]
    nlinarith [mem_closedBall_zero_iff.1 hw]
  have h1 := hmG _ hx
  rw [Knot.Tube.scale_apply, Knot.Tube.scale_apply, bookFunction_apply,
    radialMap_of_le (hn.trans (div_le_div_of_nonneg_right (min_le_right m 1) zero_le_two))] at h1
  linarith [min_le_left m 1]

/-- **Changing an adapted form.**  A one-form that vanishes on the binding and whose differential
vanishes on the pages outside a compact part of the tubes can be added to an adapted form together
with a multiple of the core form. -/
theorem exists_isAdapted_add (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hα' : IsSupportingOpenBook.IsAdapted o L π α)
    (hν : Manifold.IsSmoothForm (𝓡 3) ν) (h0 : ∀ x ∈ ⋃ i, range (L i), ν x = 0) {S : Set M}
    (hS : IsCompact S) (hST : ∀ x ∈ S, ∃ i, ∃ p : ℝ × ℂ, T i p = x ∧ p.2 ≠ 0 ∧ ‖p.2‖ < 1 / 2)
    (h1 : ∀ x ∉ S, x ∉ ⋃ i, range (L i) → ∀ a b, dC π x a = 0 → dC π x b = 0 →
      Manifold.extDeriv (𝓡 3) ν x ![a, b] = 0) :
    ∃ K : ℝ, IsSupportingOpenBook.IsAdapted o L π (α + ν + K • turningForm (coreFunction T)) := by
  have hζ := isSmoothForm_turningForm (contMDiff_coreFunction (T := T))
  have hF := isSmoothForm_turningForm (contMDiff_bookFunction (fun x hx => (hB.1 x hx).1) hπ)
  obtain ⟨K, hK, hKS⟩ := exists_isPositiveAt_add_smul_of_isCompact (o := o) hS
    (hF.wedgeOne (ContinuousLinearMap.mul ℝ ℝ) (hα.add hν).extDeriv)
    (hF.wedgeOne (ContinuousLinearMap.mul ℝ ℝ) hζ.extDeriv) fun x hx => by
      obtain ⟨i, p, rfl, hp, hp1⟩ := hST x hx
      obtain ⟨b, hb, r, hr, h⟩ := exists_pageVolume_tube hB hT hπ i hp
      exact (isPositiveAt_iff _ hb).2 ((mul_pos hr (extDeriv_core_tube_pos i hp hp1)).trans_eq
        (h _).symm)
  refine ⟨K, fun i t => ?_, fun x hx b hb h01 h2 => ?_⟩
  · have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((1 : ℝ), (0 : ℂ)) := by
      rw [show L i = T i ∘ fun r : ℝ => (r, (0 : ℂ)) from funext fun r => (T.core' i r).symm]
      exact congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) (HasMFDerivAt.comp t
        ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt
          (hasFDerivAt_prodMk_left t (0 : ℂ)).hasMFDerivAt).mfderiv
    have h3 := turningForm_coreFunction_apply (T := T) i (t, 0) ((1 : ℝ), (0 : ℂ))
    rw [← hd, T.core] at h3
    have h4 : ∀ v : TangentSpace (𝓡 3) (L i t), (fun _ => v) = ![v] := fun v =>
      funext fun k => by fin_cases k; rfl
    have h5 := hα'.1 i t
    rw [h4] at h5 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, h0 _ (mem_iUnion.2 ⟨i, t, rfl⟩), h3, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (h5.trans_eq (add_zero _).symm) (by positivity)
  · have e0 := h01 0 (by norm_num)
    have e1 := h01 1 (by norm_num)
    have h3 := extDeriv_core_nonneg hB hT hπ hx hb e0 e1 h2
    have hadd : Manifold.extDeriv (𝓡 3) (α + ν + K • turningForm (coreFunction T)) x
        ![frame b 0, frame b 1] = Manifold.extDeriv (𝓡 3) α x ![frame b 0, frame b 1] +
          Manifold.extDeriv (𝓡 3) ν x ![frame b 0, frame b 1] + K * Manifold.extDeriv (𝓡 3)
            (turningForm (coreFunction T)) x ![frame b 0, frame b 1] := by
      rw [Manifold.extDeriv_add (hα.add hν) (hζ.const_smul K), Manifold.extDeriv_add hα hν,
        Manifold.extDeriv_smul]
      rfl
    refine lt_of_lt_of_eq ?_ hadd.symm
    by_cases hxS : x ∈ S
    · obtain ⟨r, hr, h5⟩ := exists_pageVolume_apply hB hπ hx e0 e1 h2
      refine (mul_pos_iff_of_pos_left hr).1 ((hKS x hxS b hb).trans_eq ?_)
      refine (congrArg₂ (fun a b => a + K * b) (h5 (α + ν))
        (h5 (turningForm (coreFunction T)))).trans ?_
      rw [Manifold.extDeriv_add hα hν, Pi.add_apply, ContinuousAlternatingMap.add_apply]
      ring
    · have h4 : Manifold.extDeriv (𝓡 3) ν x ![frame b 0, frame b 1] = 0 := h1 x hxS hx _ _
        (dC_eq_zero_of_im_eq_zero hB hx e0) (dC_eq_zero_of_im_eq_zero hB hx e1)
      rw [h4, add_zero]
      exact add_pos_of_pos_of_nonneg (hα'.2 x hx b hb h01 h2) (mul_nonneg hK.le h3)

/-- **An adapted form becomes a contact form** without a change of its values on the pages. -/
theorem exists_isContactForm_of_isAdapted [CompactSpace M]
    (hB : IsSupportingOpenBook.IsOpenBook o L π) (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hα' : IsSupportingOpenBook.IsAdapted o L π α) :
    ∃ β, IsContactForm o β ∧ IsSupportingOpenBook.IsAdapted o L π β ∧
      ∀ x ∉ ⋃ i, range (L i), ∀ v, dC π x v = 0 → β x ![v] = α x ![v] := by
  obtain ⟨T, hT, hπ⟩ := hB.2.2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_pos_tube hα T hα'.1)
  have hr2 : 0 < r / 2 := half_pos hr
  have hπ' := fun i t w => angle_scale hr2 hπ i t (w := w)
  obtain ⟨C, hC⟩ := exists_isContactForm_add_smul hB (Knot.Tube.scale_preservesOrientation' hT hr2)
    hπ' hα hα' fun w hw i t ht => by
      have h := hball ((r / 2 : ℝ) * w) (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr2.le]
        nlinarith [mem_closedBall_zero_iff.1 hw]) i t ht
      have hs := T.mfderiv_scale (r / 2) hr2.ne' i (t, w) ((1 : ℝ), (0 : ℂ))
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mul_zero] at hs
      exact lt_of_lt_of_eq h
        (congrArg (fun v => α (T.scale (r / 2) hr2.ne' i (t, w)) ![v]) hs.symm)
  refine ⟨_, hC C le_rfl, isAdapted_add_smul_turningForm hB hπ' hα hα' C, fun x hx v hv => ?_⟩
  have h1 := turningForm_bookFunction_apply hB hπ' hx v
  rw [hv, mul_zero, Complex.zero_im, mul_zero] at h1
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, h1, smul_zero, add_zero]

end ContactClass
