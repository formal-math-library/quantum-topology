/-
The jumps of a function read through a partial diffeomorphism of surfaces.
-/
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.Reparametrisation
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.MOV.VelocityComp

/-!
# Jumps read through a partial diffeomorphism

A partial diffeomorphism of surfaces carries a circle to one with the points of another.  A function
that is locally constant off the second circle near a point has the same jump there, up to sign, as
the function read back has across the first circle.

## Main results

* `FurtherNotions.SuturedTransfer.hasJump_comp_or_neg`: the jump read back.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- The side point at distance zero is the point of the curve. -/
theorem sidePoint_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (c : Circle → S)
    (θ : ℝ) : sidePoint c θ 0 = c (Circle.exp θ) := by
  simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
  exact (chartAt ℂ (c (Circle.exp θ))).left_inv (mem_chart_source ℂ _)

/-- **The jump read back** through a partial diffeomorphism, up to sign. -/
theorem hasJump_comp_or_neg {ι : OpenPartialHomeomorph X Y}
    (hι : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ι ι.source)
    (hι' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ι.symm ι.target) {c : Circle → X} {c' : Circle → Y}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hιc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (ι ∘ c))
    (hc' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c') (hr : range c' = range (ι ∘ c))
    {s s' : ℝ} (hs : c (Circle.exp s) ∈ ι.source) (hss' : ι (c (Circle.exp s)) = c' (Circle.exp s'))
    {F : Y → ℤ} (hF : ∀ᶠ y in 𝓝 (c' (Circle.exp s')), y ∉ range c' → ∀ᶠ z in 𝓝 y, F z = F y)
    {n : ℤ} (hn : HasJump F c' s' n) :
    HasJump (F ∘ ι) c s n ∨ HasJump (F ∘ ι) c s (-n) := by
  have hfam : IsCurveFamily fun _ : Fin 1 => c' :=
    Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hc')
      fun i j hij => absurd (Subsingleton.elim i j) hij
  set x := c (Circle.exp s) with hx
  set v := velocity c (Circle.exp s) with hv
  -- the derivative of the map
  have hdι : ι.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨hι.mdifferentiableOn (by simp), hι'.mdifferentiableOn (by simp)⟩
  have hda : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι x := hdι.mdifferentiableAt hs
  set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι x with hA
  have hdet : A.det ≠ 0 := fun h0 => by
    exact (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
      (LinearMap.ker_eq_bot.2 (hdι.mfderiv_injective hs))
  -- the velocity of the second circle
  obtain ⟨ε, hε, hvel⟩ := FloerTheory.MirrorDegree.exists_sign_velocity hιc hc' hr
  obtain ⟨t, r, ht, hr', hvr⟩ := hvel (Circle.exp s')
  obtain rfl : t = Circle.exp s := hιc.isEmbedding.injective (ht.symm.trans hss'.symm)
  have hr0 : r ≠ 0 := fun h0 => hε (by rw [← hr', h0, sign_zero])
  rw [MOV.velocity_comp_at hc.contMDiff hda] at hvr
  -- the two sides of the second circle
  have hsrc : c' (Circle.exp s') ∈ (chartAt ℂ (ι x)).source := hss' ▸ mem_chart_source ℂ _
  obtain ⟨L, R, hLR⟩ := exists_sides (hfam.injective 0) (hfam.contMDiff 0)
    (hfam.velocity_ne_zero 0) hsrc hF
  obtain ⟨-, hσ⟩ := hLR.self_of_nhds
  have key : ∀ {σ : ℝ → Y} {w : ℂ}, σ 0 = c' (Circle.exp s') → ContinuousAt σ 0 →
      HasDerivAt (fun t => chartAt ℂ (ι x) (σ t)) w 0 →
      0 < (conj (coordVelocity c' (ι x) (Circle.exp s')) * w).im →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), F (σ t) - F (σ (-t)) = L - R := fun h0 hcont hd hpos => by
    filter_upwards [hσ _ h0 hcont _ hd hpos] with t ht
    rw [ht.2.2.1, ht.2.2.2]
  obtain rfl : n = L - R := by
    refine hn.unique (key (sidePoint_zero c' s') ?_ (hasDerivAt_chartAt_sidePoint hsrc) ?_)
    · rw [ContinuousAt, sidePoint_zero]
      exact tendsto_sidePoint _ _
    · rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
      exact Complex.normSq_pos.2 (coordVelocity_ne_zero (hfam.velocity_ne_zero 0 _) hsrc)
  -- the image of the line across the first circle
  have hl : HasDerivAt (fun t : ℝ => chartAt ℂ x x + (t : ℂ) * (Complex.I * v)) (Complex.I * v) 0 :=
    (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (Complex.I * v)).const_add (chartAt ℂ x x)).congr_deriv (by simp)
  have hw : HasDerivAt (fun t => chartAt ℂ (ι x) (ι (sidePoint c s t))) (A (Complex.I * v)) 0 := by
    have hF' := hda.hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at hF'
    exact (hF'.hasFDerivAt univ_mem).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp [hx])
  have h0 : ι (sidePoint c s 0) = c' (Circle.exp s') := by rw [sidePoint_zero, hss']
  have hcont : ContinuousAt (fun t => ι (sidePoint c s t)) 0 := by
    refine ContinuousAt.comp (g := ι) (f := sidePoint c s) ?_ ?_
    · rw [sidePoint_zero]
      exact ι.continuousAt hs
    · rw [ContinuousAt, sidePoint_zero]
      exact tendsto_sidePoint _ _
  have him : (conj (coordVelocity c' (ι x) (Circle.exp s')) * A (Complex.I * v)).im =
      r * A.det * Complex.normSq v := by
    have hcv : coordVelocity c' (ι x) (Circle.exp s') = r * A v := by
      rw [hss', coordVelocity, tangentCoordChange_self (mem_extChartAt_source _), hvr]
      rfl
    rw [hcv, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, MOV.im_conj_mul_apply,
      mul_left_comm (conj v), ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im,
      Complex.ofReal_re, mul_assoc]
  have hv0 : 0 < Complex.normSq v := Complex.normSq_pos.2 ((Diag.isCurveFamily_of_isSmoothEmbedding
    (c := fun _ : Fin 1 => c) (fun _ => hc) fun i j hij =>
      absurd (Subsingleton.elim i j) hij).velocity_ne_zero 0 _)
  rcases lt_or_gt_of_ne (mul_ne_zero hr0 hdet) with hneg | hpos
  · right
    have hneg' : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (ι (sidePoint c s (-t))) - F (ι (sidePoint c s (- -t))) =
        L - R := by
      refine key (σ := fun t => ι (sidePoint c s (-t))) (w := -A (Complex.I * v))
        (by simpa using h0) (hcont.comp_of_eq continuousAt_neg neg_zero) ?_ ?_
      · exact (hw.scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm).congr_deriv (by simp)
      · rw [mul_neg, Complex.neg_im, him]
        nlinarith
    filter_upwards [hneg'] with t ht
    rw [neg_neg] at ht
    simp only [comp_apply]
    omega
  · left
    refine key h0 hcont hw ?_
    rw [him]
    positivity

end FurtherNotions.SuturedTransfer

end
