/-
Small energy on small discs for strips on which the taming form is exact.
-/
import Canon.Lemmas.FloerAnalysis.CPT.SmallEnergy
import Canon.Lemmas.FloerAnalysis.CPT.TamedStrip
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Small discs carry little energy

Let `θ₀` and `θ₁` be one-forms on a normed space, and `u` a map of the strip whose derivative is
bounded by the values of `dθ₀` and of `dθ₁` on it.  If `θ₀` vanishes on the velocities of the left
edge and `θ₁` on those of the right one, the energy of `u` on discs tends to zero with their
radius, uniformly in all such maps: no bubbles form.

## Main definitions

* `SeidelSmith.curl θ y v w`: the exterior derivative of the one-form `θ`.
* `SeidelSmith.IsTamedStrip θ B C u`: the derivative of `u` is bounded by `curl θ`.

## Main results

* `SeidelSmith.exists_small_energy`: the uniform bound.
-/

open Set Filter MeasureTheory Metric FloerAnalysis FloerAnalysis.Cutoff
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The exterior derivative of the one-form `θ` at `y`, on two vectors. -/
def curl (θ : W → W →L[ℝ] ℝ) (y v w : W) : ℝ :=
  fderiv ℝ θ y v w - fderiv ℝ θ y w v

/-- The derivative of the map `u` of the closed strip in the direction `ξ`. -/
def stripDeriv (u : ℝ × ℝ → W) (ξ z : ℝ × ℝ) : W :=
  fderivWithin ℝ u (Icc (0 : ℝ) 1 ×ˢ univ) z ξ

/-- The map `u` of the strip is twice continuously differentiable, the form `θ` has norm at most
`B` on its values, and the squares of its partial derivatives are at most `C` times the value of
the exterior derivative of `θ` on them. -/
structure IsTamedStrip (θ : W → W →L[ℝ] ℝ) (B C : ℝ) (u : ℝ × ℝ → W) : Prop where
  contDiffOn : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ)
  norm_le : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖θ (u z)‖ ≤ B
  tamed : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    ‖fderiv ℝ u z (1, 0)‖ ^ 2 + ‖fderiv ℝ u z (0, 1)‖ ^ 2 ≤
      C * curl θ (u z) (fderiv ℝ u z (1, 0)) (fderiv ℝ u z (0, 1))

variable {θ : W → W →L[ℝ] ℝ} {B C : ℝ} {u : ℝ × ℝ → W}

/-- Inside the strip the derivative within it is the derivative. -/
theorem stripDeriv_eq {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (ξ : ℝ × ℝ) :
    stripDeriv u ξ z = fderiv ℝ u z ξ := by
  rw [stripDeriv, fderivWithin_of_mem_nhds (Icc_prod_univ_mem_nhds hz)]

/-- The partial derivatives are continuous on the closed strip. -/
theorem continuousOn_stripDeriv (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ)) (ξ : ℝ × ℝ) :
    ContinuousOn (stripDeriv u ξ) (Icc (0 : ℝ) 1 ×ˢ univ) :=
  (hu.continuousOn_fderivWithin uniqueDiffOn_Icc_prod_univ (by norm_num)).clm_apply
    continuousOn_const

/-- The pullback of the exterior derivative of `θ` is continuous on the closed strip. -/
theorem continuousOn_curl (hθ : ContDiff ℝ 1 θ) (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ)) :
    ContinuousOn (fun z => curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z))
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have h1 : ContinuousOn (fun z => fderiv ℝ θ (u z)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (hθ.continuous_fderiv one_ne_zero).comp_continuousOn hu.continuousOn
  have hs := continuousOn_stripDeriv hu (1, 0)
  have ht := continuousOn_stripDeriv hu (0, 1)
  exact ((h1.clm_apply hs).clm_apply ht).sub ((h1.clm_apply ht).clm_apply hs)

/-- **Stokes' integrand.**  On the open strip the pullback of the exterior derivative of `θ` is the
curl of the pullback of `θ`. -/
theorem curl_eq (hθ : Differentiable ℝ θ) (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ))
    {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    (∀ ξ, DifferentiableAt ℝ (fun w => θ (u w) (stripDeriv u ξ w)) z) ∧
      curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z) =
        fderiv ℝ (fun w => θ (u w) (stripDeriv u (0, 1) w)) z (1, 0) -
          fderiv ℝ (fun w => θ (u w) (stripDeriv u (1, 0) w)) z (0, 1) := by
  have hu2 : ContDiffAt ℝ 2 u z := hu.contDiffAt (Icc_prod_univ_mem_nhds hz)
  have hud : DifferentiableAt ℝ u z := hu2.differentiableAt (by norm_num)
  have hud2 : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ ξ, (fun w => θ (u w) (stripDeriv u ξ w)) =ᶠ[𝓝 z]
      fun w => θ (u w) (fderiv ℝ u w ξ) := fun ξ => by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hz] with w hw
    rw [stripDeriv_eq hw]
  have hder : ∀ ξ, HasFDerivAt (fun w => θ (u w) (fderiv ℝ u w ξ))
      ((θ (u z)).comp ((fderiv ℝ (fderiv ℝ u) z).flip ξ) +
        ((fderiv ℝ θ (u z)).comp (fderiv ℝ u z)).flip (fderiv ℝ u z ξ)) z := fun ξ => by
    have h1 : HasFDerivAt (fun w => θ (u w)) ((fderiv ℝ θ (u z)).comp (fderiv ℝ u z)) z :=
      (hθ (u z)).hasFDerivAt.comp z hud.hasFDerivAt
    have h2 : HasFDerivAt (fun w => fderiv ℝ u w ξ) ((fderiv ℝ (fderiv ℝ u) z).flip ξ) z := by
      have := hud2.hasFDerivAt.clm_apply (hasFDerivAt_const ξ z)
      simpa using this
    exact h1.clm_apply h2
  have hfd : ∀ ξ η, fderiv ℝ (fun w => θ (u w) (stripDeriv u ξ w)) z η =
      θ (u z) (fderiv ℝ (fderiv ℝ u) z η ξ) +
        fderiv ℝ θ (u z) (fderiv ℝ u z η) (fderiv ℝ u z ξ) := fun ξ η => by
    rw [(hev ξ).fderiv_eq, (hder ξ).fderiv]
    simp
  refine ⟨fun ξ => (hder ξ).differentiableAt.congr_of_eventuallyEq (hev ξ), ?_⟩
  have hsymm : IsSymmSndFDerivAt ℝ u z := hu2.isSymmSndFDerivAt (by simp)
  rw [hfd, hfd, hsymm.eq (1, 0) (0, 1), stripDeriv_eq hz, stripDeriv_eq hz, curl]
  ring

/-- The bound on the partial derivatives holds up to the edges. -/
theorem IsTamedStrip.sq_add_sq_le (h : IsTamedStrip θ B C u) (hθ : ContDiff ℝ 1 θ) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    ‖stripDeriv u (1, 0) z‖ ^ 2 + ‖stripDeriv u (0, 1) z‖ ^ 2 ≤
      C * curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z) := by
  have hcl : closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) = Icc (0 : ℝ) 1 ×ˢ univ := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  have hs := continuousOn_stripDeriv h.contDiffOn (1, 0)
  have ht := continuousOn_stripDeriv h.contDiffOn (0, 1)
  have hc := continuousOn_curl hθ h.contDiffOn
  rw [← hcl] at hs ht hc hz
  refine le_on_closure (fun w hw => ?_) ((hs.norm.pow 2).add (ht.norm.pow 2))
    (continuousOn_const.mul hc) hz
  have := h.tamed w hw
  rwa [← stripDeriv_eq hw, ← stripDeriv_eq hw] at this

/-- The bound for discs about points of the left half of the strip. -/
theorem exists_small_energy_left {B C η : ℝ} (hB : 0 < B) (hC : 0 < C) (hη : 0 < η) :
    ∃ r > 0, ∀ {θ : W → W →L[ℝ] ℝ} {u : ℝ × ℝ → W}, ContDiff ℝ 1 θ → IsTamedStrip θ B C u →
      (∀ t : ℝ, θ (u (0, t)) (stripDeriv u (0, 1) (0, t)) = 0) →
      ∀ z ∈ Icc (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ), ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) ≤
          ENNReal.ofReal η := by
  obtain ⟨K, hK, hmain⟩ := exists_lintegral_le
  set A := 2 * C * (K * (B ^ 2 * C)) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (A / η)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hA0 hη.le) hn
  have hAn : 2 * C * (K * (B ^ 2 * C) / n) ≤ η := by
    rw [← mul_div_assoc, ← hA, div_le_iff₀ hn0]
    rw [div_lt_iff₀ hη] at hn
    linarith
  set r : ℝ := 1 / 4 / 2 ^ n with hr
  have hr0 : 0 < r := by positivity
  have hrn : 2 ^ n * r = 1 / 4 := by rw [hr]; field_simp
  refine ⟨r / 2, by positivity, fun {θ u} hθ hu hedge z hz s hs => ?_⟩
  have hstrip : ∀ p ∈ halfDisc 0 z (2 ^ n * r), p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ p.1 < 1 := by
    intro p hp
    have h1 := (mem_Icc_of_distSq_le (by positivity) hp.2).2.1
    have h2 : p.1 ≤ 3 / 4 := by
      simp only [hrn] at h1
      linarith [hz.1.2]
    exact ⟨⟨⟨hp.1, by linarith⟩, mem_univ _⟩, by linarith⟩
  have hsub : halfDisc 0 z (2 ^ n * r) \ ∅ ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun p hp =>
    (hstrip p hp.1).1
  have hθu : ContinuousOn (fun w => θ (u w)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hθ.continuous.comp_continuousOn hu.contDiffOn.continuousOn
  have hcurl : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ ξ : ℝ × ℝ, ξ = (1, 0) ∨ ξ = (0, 1) →
      θ (u p) (stripDeriv u ξ p) ^ 2 ≤ B ^ 2 * C *
        curl θ (u p) (stripDeriv u (1, 0) p) (stripDeriv u (0, 1) p) := by
    intro p hp ξ hξ
    have h1 := hu.sq_add_sq_le hθ hp
    have h2 : ‖stripDeriv u ξ p‖ ^ 2 ≤
        C * curl θ (u p) (stripDeriv u (1, 0) p) (stripDeriv u (0, 1) p) := by
      rcases hξ with rfl | rfl <;>
        linarith [sq_nonneg ‖stripDeriv u (1, 0) p‖, sq_nonneg ‖stripDeriv u (0, 1) p‖]
    have h3 : |θ (u p) (stripDeriv u ξ p)| ≤ B * ‖stripDeriv u ξ p‖ :=
      ((θ (u p)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hu.norm_le p hp) (norm_nonneg _))
    calc θ (u p) (stripDeriv u ξ p) ^ 2 = |θ (u p) (stripDeriv u ξ p)| ^ 2 := (sq_abs _).symm
      _ ≤ (B * ‖stripDeriv u ξ p‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = B ^ 2 * ‖stripDeriv u ξ p‖ ^ 2 := by ring
      _ ≤ B ^ 2 * (C * curl θ (u p) (stripDeriv u (1, 0) p) (stripDeriv u (0, 1) p)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hbound := hmain (a := 0) (C := B ^ 2 * C) (r := r) (c := z) (n := n) (Z := ∅)
    (e := fun p => curl θ (u p) (stripDeriv u (1, 0) p) (stripDeriv u (0, 1) p))
    (P := fun p => θ (u p) (stripDeriv u (1, 0) p)) (Q := fun p => θ (u p) (stripDeriv u (0, 1) p))
    (by positivity) hr0 (by exact_mod_cast hn0.ne') finite_empty
    ((hθu.clm_apply (continuousOn_stripDeriv hu.contDiffOn _)).mono hsub)
    ((hθu.clm_apply (continuousOn_stripDeriv hu.contDiffOn _)).mono hsub)
    ((continuousOn_curl hθ hu.contDiffOn).mono hsub)
    (fun p hp hp0 => by
      obtain ⟨h1, h2⟩ := curl_eq (hθ.differentiable one_ne_zero) hu.contDiffOn
        (z := p) ⟨⟨hp0, (hstrip p hp.1).2⟩, mem_univ _⟩
      exact ⟨h1 _, h1 _, h2⟩)
    (fun p hp => ⟨hcurl p (hsub hp) _ (Or.inl rfl), hcurl p (hsub hp) _ (Or.inr rfl)⟩)
    (fun p hp hp0 => by
      obtain ⟨p1, p2⟩ := p
      obtain rfl : p1 = 0 := hp0
      exact hedge p2)
  have hsubset : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z s ⊆
      halfDisc 0 z r ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    intro p hp
    refine ⟨⟨hp.1.1.1.le, ?_⟩, hp.1⟩
    have hd := (mem_closedBall.1 hp.2).trans hs
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
    have h1 := sq_le_sq' (by linarith [abs_nonneg (p.1 - z.1)]) hd.1
    have h2 := sq_le_sq' (by linarith [abs_nonneg (p.2 - z.2)]) hd.2
    rw [sq_abs] at h1 h2
    simp only [distSq]
    nlinarith
  have hmeas : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z s) :=
    (measurableSet_Ioo.prod MeasurableSet.univ).inter measurableSet_closedBall
  calc ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2)
      ≤ ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (2 * C) *
          ENNReal.ofReal (curl θ (u w) (stripDeriv u (1, 0) w) (stripDeriv u (0, 1) w)) := by
        refine setLIntegral_mono' hmeas fun w hw => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((sq_norm_le_of_plane _).trans ?_)
        have := hu.tamed w hw.1
        rw [← stripDeriv_eq hw.1, ← stripDeriv_eq hw.1] at this ⊢
        linarith
    _ ≤ ENNReal.ofReal (2 * C) * ∫⁻ w in halfDisc 0 z r,
          ENNReal.ofReal (curl θ (u w) (stripDeriv u (1, 0) w) (stripDeriv u (0, 1) w)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (lintegral_mono_set fun p hp => (hsubset hp).1) _
    _ ≤ ENNReal.ofReal (2 * C) * ENNReal.ofReal (K * (B ^ 2 * C) / n) :=
        mul_le_mul_right hbound _
    _ ≤ ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hAn

/-- The derivative of the reversed map is the reversed derivative. -/
theorem fderiv_comp_stripReverse (u : ℝ × ℝ → W) (z : ℝ × ℝ) :
    fderiv ℝ (u ∘ stripReverse) z = -fderiv ℝ u (stripReverse z) := by
  have h : fderiv ℝ (u ∘ stripReverse) z = (fderiv ℝ u (stripReverse z)).comp
      (ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)).toContinuousLinearMap := by
    have h2 := (ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)).comp_right_fderiv
      (f := fun y => u (((1 : ℝ), (0 : ℝ)) + y)) (x := z)
    rw [fderiv_comp_add_left (f := u)] at h2
    simpa [stripReverse, Function.comp_def, sub_eq_add_neg] using h2
  rw [h]
  exact ContinuousLinearMap.ext fun y => by simp

/-- The reversal preserves the closed strip. -/
theorem stripReverse_mem {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    stripReverse z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  have h : (stripReverse z).1 = 1 - z.1 := rfl
  exact ⟨⟨by rw [h]; linarith [hz.1.2], by rw [h]; linarith [hz.1.1]⟩, mem_univ _⟩

/-- The reversal preserves the open strip. -/
theorem stripReverse_mem_interior {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    stripReverse z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  have h : (stripReverse z).1 = 1 - z.1 := rfl
  exact ⟨⟨by rw [h]; linarith [hz.1.2], by rw [h]; linarith [hz.1.1]⟩, mem_univ _⟩

/-- The reversed map is tamed with the same constants. -/
theorem IsTamedStrip.comp_stripReverse (h : IsTamedStrip θ B C u) :
    IsTamedStrip θ B C (u ∘ stripReverse) where
  contDiffOn := h.contDiffOn.comp (contDiff_const.sub contDiff_id).contDiffOn
    fun _ hz => stripReverse_mem hz
  norm_le z hz := h.norm_le _ (stripReverse_mem hz)
  tamed z hz := by
    have := h.tamed _ (stripReverse_mem_interior hz)
    simpa [fderiv_comp_stripReverse, curl] using this

/-- **Small discs carry little energy**, uniformly in the maps of the strip and in the forms. -/
theorem exists_small_energy {B C η : ℝ} (hB : 0 < B) (hC : 0 < C) (hη : 0 < η) :
    ∃ r > 0, ∀ {θ₀ θ₁ : W → W →L[ℝ] ℝ} {u : ℝ × ℝ → W}, ContDiff ℝ 1 θ₀ → ContDiff ℝ 1 θ₁ →
      IsTamedStrip θ₀ B C u → IsTamedStrip θ₁ B C u →
      (∀ t : ℝ, θ₀ (u (0, t)) (stripDeriv u (0, 1) (0, t)) = 0) →
      (∀ t : ℝ, θ₁ (u (1, t)) (stripDeriv u (0, 1) (1, t)) = 0) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) ≤
          ENNReal.ofReal η := by
  obtain ⟨r, hr, hmain⟩ := exists_small_energy_left (W := W) hB hC hη
  refine ⟨r, hr, fun {θ₀ θ₁ u} hθ₀ hθ₁ h₀ h₁ he₀ he₁ z hz s hs => ?_⟩
  rcases le_or_gt z.1 (1 / 2) with hz1 | hz1
  · exact hmain hθ₀ h₀ he₀ z ⟨⟨hz.1.1, hz1⟩, hz.2⟩ s hs
  have hσfst : ∀ w, (stripReverse w).1 = 1 - w.1 := fun w => rfl
  have key := hmain hθ₁ h₁.comp_stripReverse (fun t => ?_) (stripReverse z)
    ⟨⟨by rw [hσfst]; linarith [hz.1.2], by rw [hσfst]; linarith⟩, mem_univ _⟩ s hs
  · have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have hmp : MeasurePreserving stripReverse (volume : Measure (ℝ × ℝ)) volume :=
      Measure.measurePreserving_sub_left volume _
    have hemb : MeasurableEmbedding stripReverse :=
      (Homeomorph.subLeft ((1 : ℝ), (0 : ℝ))).measurableEmbedding
    have hpre : stripReverse ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s) =
        Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall (stripReverse z) s := by
      ext w
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_Ioo, mem_univ, and_true,
        mem_closedBall, dist_eq_norm, hσfst]
      rw [show w - stripReverse z = -(stripReverse w - z) by simp only [stripReverse]; abel,
        norm_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [← hmp.setLIntegral_comp_preimage_emb hemb, hpre]
    simpa only [fderiv_comp_stripReverse, norm_neg] using key
  · have hmem : ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by simp
    have hd := ((h₁.contDiffOn.differentiableOn (by norm_num) _
      (stripReverse_mem hmem)).hasFDerivWithinAt.comp ((0 : ℝ), t)
        (hasFDerivAt_stripReverse _).hasFDerivWithinAt fun _ hw => stripReverse_mem hw).fderivWithin
      (uniqueDiffOn_Icc_prod_univ _ hmem)
    have he := he₁ (-t)
    rw [stripDeriv, hd]
    have hrev : stripReverse ((0 : ℝ), t) = ((1 : ℝ), -t) := by simp [stripReverse]
    rw [Function.comp_apply, hrev]
    simpa [stripDeriv] using he

end SeidelSmith
