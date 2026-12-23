/-
One-forms adapted to an open book become contact forms.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedForms

/-!
# Existence of adapted contact forms

A smooth one-form that is positive along the binding of an open book and whose differential is
positive on the pages need not be a contact form.  It becomes one, adapted to the same book,
when a large multiple of the turning form of the book function is added (Thurston and
Winkelnkemper).

## Main results

* `ContactClass.isAdapted_add_smul_turningForm`: the sum is adapted.
* `ContactClass.exists_isContactForm_add_smul`: for large multiples it is a contact form.
-/

open Set Filter Module GaugeAnalysis.ContactExistence FarFloer.Contact Manifold3
open scoped Manifold ContDiff Topology ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- Off the binding the book function is its norm times the angle. -/
theorem bookFunction_eq_norm_mul (hone : ∀ x ∉ ⋃ i, range (L i), ‖π x‖ = 1)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) :
    bookFunction π T x = (‖bookFunction π T x‖ : ℂ) * π x ∧ bookFunction π T x ≠ 0 := by
  by_cases h : x ∈ T.closedTube
  · obtain ⟨i, ⟨t, w⟩, -, rfl⟩ := mem_iUnion.1 h
    have hw : w ≠ 0 := fun h => hx (mem_iUnion.2 ⟨i, t, by rw [h, T.core]⟩)
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hc : 0 < radialWeight ‖w‖ / ‖w‖ := div_pos (radialWeight_pos hn) hn
    rw [bookFunction_apply, hπ i t w hw, radialMap, norm_smul, Real.norm_of_nonneg hc.le]
    refine ⟨?_, smul_ne_zero hc.ne' hw⟩
    have hn' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Complex.real_smul]
    push_cast
    field_simp
  · rw [bookFunction_of_notMem hπ h, hone x hx]
    refine ⟨by simp, norm_ne_zero_iff.1 ?_⟩
    rw [hone x hx]
    exact one_ne_zero

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}

/-- Off the binding the differential of the book function is a positive multiple of that of the
angle, up to real multiples of the angle. -/
theorem exists_dC_bookFunction_eq_add (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (a : TangentSpace (𝓡 3) x) :
    ∃ r : ℝ, dC (bookFunction π T) x a = ‖bookFunction π T x‖ • dC π x a + r • π x := by
  have hone := fun x hx => (hB.1 x hx).2.1
  have hF := contMDiff_bookFunction (fun x hx => (hB.1 x hx).1) hπ
  have hd := (hF.mdifferentiable (by simp) x)
  have hne := (bookFunction_eq_norm_mul hone hπ hx).2
  have hn : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ‖bookFunction π T y‖) x :=
    ((contDiffAt_norm (n := 1) ℝ hne).differentiableAt
      (by simp)).mdifferentiableAt.comp x hd
  have hg : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => ((‖bookFunction π T y‖ : ℝ) : ℂ)) x
      (Complex.ofRealCLM.comp (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ‖bookFunction π T y‖) x)) :=
    HasMFDerivAt.comp x (Complex.ofRealCLM.hasMFDerivAt) hn.hasMFDerivAt
  have hp := hg.mul (((hB.1 x hx).1.mdifferentiableAt (by simp)).hasMFDerivAt)
  have he : bookFunction π T =ᶠ[𝓝 x] (fun y => ((‖bookFunction π T y‖ : ℝ) : ℂ)) * π := by
    filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hx] with y hy
    exact (bookFunction_eq_norm_mul hone hπ hy).1
  have h := (hp.congr_of_eventuallyEq he).mfderiv
  refine ⟨show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ‖bookFunction π T y‖) x a, ?_⟩
  rw [dC, h, Complex.real_smul, Complex.real_smul, mul_comm _ (π x)]
  rfl

/-- On vectors tangent to a page the differential of the book function is a real multiple of the
angle. -/
theorem exists_dC_bookFunction_eq (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) {a : TangentSpace (𝓡 3) x} (ha : dC π x a = 0) :
    ∃ r : ℝ, dC (bookFunction π T) x a = r • π x :=
  (exists_dC_bookFunction_eq_add hB hπ hx a).imp fun r hr => by
    rw [hr, ha, smul_zero, zero_add]

/-- The turning form of the book function does not see the pages: adding it keeps a form
adapted. -/
theorem isAdapted_add_smul_turningForm (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {μ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hμ : Manifold.IsSmoothForm (𝓡 3) μ)
    (hμ' : IsSupportingOpenBook.IsAdapted o L π μ) (C : ℝ) :
    IsSupportingOpenBook.IsAdapted o L π (μ + C • turningForm (bookFunction π T)) := by
  have hF := contMDiff_bookFunction (fun x hx => (hB.1 x hx).1) hπ
  refine ⟨fun i t => ?_, fun x hx b hb h01 h2 => ?_⟩
  · have h0 : bookFunction π T (L i t) = 0 := by
      rw [← T.core i t, bookFunction_apply, radialMap_of_le (by norm_num)]
    have h1 := turningForm_apply hF (L i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ))
    rw [h0, map_zero, zero_mul, Complex.zero_im] at h1
    refine lt_of_lt_of_eq (hμ'.1 i t) ?_
    have h2 : turningForm (bookFunction π T) (L i t)
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)) = 0 :=
      (congrArg _ (funext fun k => by rw [Subsingleton.elim k 0]; rfl)).trans h1
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, h2, smul_zero, add_zero]
  · have hd : ∀ k : Fin 3, (k : ℕ) < 2 → dC π x (frame b k) = 0 := fun k hk =>
      dC_eq_zero_of_im_eq_zero hB hx (h01 k hk)
    obtain ⟨r, hr⟩ := exists_dC_bookFunction_eq hB hπ hx (hd 0 (by norm_num))
    obtain ⟨s, hs⟩ := exists_dC_bookFunction_eq hB hπ hx (hd 1 (by norm_num))
    refine lt_of_lt_of_eq (hμ'.2 x hx b hb h01 h2) ?_
    have h3 := extDeriv_turningForm_apply hF x (frame b 0) (frame b 1)
    have h4 : (conj (r • π x) * s • π x).im = 0 := by
      simp [Complex.mul_im]
      ring
    rw [hr, hs, h4, mul_zero] at h3
    rw [Manifold.extDeriv_add hμ ((isSmoothForm_turningForm hF).const_smul C),
      Manifold.extDeriv_smul]
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply]
    exact ((congrArg (fun z => _ + C • z) h3).trans (by rw [smul_zero, add_zero])).symm

/-- **A form adapted to an open book becomes a contact form** when a large multiple of the turning
form of the book function is added. -/
theorem exists_isContactForm_add_smul [CompactSpace M] (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {μ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hμ : Manifold.IsSmoothForm (𝓡 3) μ)
    (hμ' : IsSupportingOpenBook.IsAdapted o L π μ)
    (hpos : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ∀ i, ∀ t ∈ Icc 0 (2 * Real.pi),
      0 < μ (T i (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ))]) :
    ∃ C₀ : ℝ, ∀ C, C₀ ≤ C → IsContactForm o (μ + C • turningForm (bookFunction π T)) := by
  have hF := contMDiff_bookFunction (fun x hx => (hB.1 x hx).1) hπ
  have hη := isSmoothForm_turningForm hF
  obtain ⟨C₀, hC₀⟩ := exists_isPositiveAt_add_smul (o := o) (isSmoothForm_contactVolume hμ)
    (isSmoothForm_crossTerm hμ hη) (isPositiveAt_crossTerm_bookFunction hB hμ' hT hπ hpos)
  refine ⟨C₀, fun C hC => isContactForm_iff.2 ⟨hμ.add (hη.const_smul C), fun x b hb => ?_⟩⟩
  rw [contactVolume_add_smul hμ hη, contactVolume_turningForm hF, mul_zero, add_zero]
  exact hC₀ C hC x b hb

end ContactClass
