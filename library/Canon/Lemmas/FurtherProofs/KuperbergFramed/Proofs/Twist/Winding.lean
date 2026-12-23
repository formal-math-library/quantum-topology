/-
The winding number of the normal around a disc next to a circle of the diagram.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BaseAngle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BaseWinding
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.RimMap
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SameScalar

/-!
# The winding number around the disc of a twist

The disc of a twist is parallel to the disc of a lower circle. Along its rim the normal of the
surface, projected to the plane of the last two vectors of the frame, turns as it does along the
lower circle, and by half a turn more at the base point.

## Main results

* `FurtherProofs.KuperbergFramed.IsTwistPlace.hasWinding`: the winding number.
-/

open Set Filter Topology Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {E : VecThree → M}

/-- The points of the circle off the base point. -/
theorem exists_exp_eq_of_ne_one {z : Circle} (hz : z ≠ 1) :
    ∃ τ ∈ Ioo 0 (2 * π), Circle.exp τ = z :=
  ⟨_, ⟨by linarith [Complex.neg_pi_lt_arg (-(z : ℂ))], by linarith [Jordan.arg_neg_lt_pi hz]⟩,
    Jordan.exp_arg_neg_add_pi z⟩

/-- The circle which bounds the disc in the twist chart. -/
def rimCircle (E : VecThree → M) (z : Circle) : M := E !₂[(z : ℂ).re, (z : ℂ).im, -2]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The circle is the real line of the surface around the disc. -/
theorem rimCircle_exp (E : VecThree → M) (τ : ℝ) : rimCircle E (Circle.exp τ) = rimMap E τ := by
  rw [rimMap_apply, rimCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {c : Circle → M}

namespace IsTwistChart

variable (hE : IsTwistChart o h c E)

include hE

/-- The differential of the surface around the disc is injective. -/
theorem injective_mfderiv_rimMap (z : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (rimMap E) z) := by
  have hX := hE.isSurfaceChart z.re
  have h1 := ((hX.2.2.1.isLocalDiffeomorph hX.1).mfderivToContinuousLinearEquiv (by simp)
    !₂[0, z.im - 2, 0]).injective
  intro v w hvw
  have h2 : (!₂[v.re, v.im, 0] : VecThree) = !₂[w.re, w.im, 0] :=
    h1 ((mfderiv_rimMap hE.contMDiff z v).symm.trans
      (hvw.trans (mfderiv_rimMap hE.contMDiff z w)))
  exact Complex.ext (congrArg (fun x : VecThree => x 0) h2)
    (congrArg (fun x : VecThree => x 1) h2)

/-- The circle bounds the disc. -/
theorem rimCircle_one : rimCircle E 1 = c 1 := by
  rw [← hE.base, rimCircle]
  simp

/-- The circle as a set. -/
theorem range_rimCircle : range (rimCircle E) = range c := by
  obtain ⟨φ, hφ, he⟩ := hE.rim
  have h1 : ∀ τ ∈ Ioo 0 (2 * π), rimCircle E (Circle.exp τ) = c (Circle.exp (φ τ)) :=
    fun τ hτ => by
      rw [← he τ hτ, rimCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
  refine subset_antisymm ?_ ?_
  · rintro - ⟨z, rfl⟩
    rcases eq_or_ne z 1 with rfl | hz
    · exact ⟨1, hE.rimCircle_one.symm⟩
    · obtain ⟨τ, hτ, rfl⟩ := exists_exp_eq_of_ne_one hz
      exact ⟨_, (h1 τ hτ).symm⟩
  · rintro - ⟨z, rfl⟩
    rcases eq_or_ne z 1 with rfl | hz
    · exact ⟨1, hE.rimCircle_one⟩
    · obtain ⟨s, hs, rfl⟩ := exists_exp_eq_of_ne_one hz
      obtain ⟨τ, hτ, rfl⟩ := hφ.image_eq.ge hs
      exact ⟨_, h1 τ hτ⟩

/-- The circle is smooth. -/
theorem isBasedCircle_rimCircle [T2Space M] : IsBasedCircle (𝓡 3) (rimCircle E) := by
  have h1 : (fun s : ℝ => rimCircle E (Circle.exp s)) = rimMap E ∘ Complex.ofRealCLM :=
    funext fun s => rimCircle_exp E s
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ Complex.ofRealCLM := Complex.ofRealCLM.contDiff.contMDiff
  refine ⟨(Continuous.isClosedEmbedding ?_ fun z w hzw => ?_).isEmbedding, ?_, fun τ _ h3 => ?_⟩
  · refine hE.contMDiff.continuous.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_))
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const
  · have h4 := hE.injective hzw
    exact Circle.ext (Complex.ext (congrArg (fun x : VecThree => x 0) h4)
      (congrArg (fun x : VecThree => x 1) h4))
  · rw [h1]
    exact (contMDiff_rimMap hE.contMDiff).comp h2
  · rw [h1, mfderiv_comp τ ((contMDiff_rimMap hE.contMDiff).mdifferentiableAt (by simp))
      (h2.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv] at h3
    have h4 := hE.injective_mfderiv_rimMap τ (h3.trans (map_zero _).symm)
    exact one_ne_zero (α := ℂ) h4

/-- The surface around the disc. -/
theorem apply_rimMap (z : ℂ) : h (rimMap E z) = 0 := by
  rw [rimMap_apply, hE.apply_eq_zero_iff, planeCoord_apply]
  change ‖(⟨Real.cos z.re, Real.sin z.re⟩ : ℂ)‖ = 1
  rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- **The directions of the surface** around the disc at a zero of the combing. -/
theorem frameGradient_mul_det_rimMap_pos
    {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {z : ℂ} (hz : IsCombingZero F h (rimMap E z))
    (h0 : frameGradient F h (rimMap E z) 0 ≠ 0) :
    0 < frameGradient F h (rimMap E z) 0 *
      (frameImage F (rimMap E) 1 z 1 * frameImage F (rimMap E) Complex.I z 2 -
        frameImage F (rimMap E) 1 z 2 * frameImage F (rimMap E) Complex.I z 1) := by
  have h1 := frameGradient_mul_det_pos hF hh (hE.isSurfaceChart z.re) (v := !₂[0, z.im - 2, 0])
    rfl hz h0
  have h2 : ∀ (w : ℂ) (i : Fin 3), (!₂[w.re, w.im, 0] : VecThree) = EuclideanSpace.single i 1 →
      frameImage F (rimMap E) w z =
        frameColumn F (fun u => E (cylinderCoord z.re u)) i !₂[0, z.im - 2, 0] := fun w i hw =>
    congrArg (F (rimMap E z)).symm ((mfderiv_rimMap hE.contMDiff z w).trans (by rw [hw]))
  rwa [h2 1 0 (by ext i; fin_cases i <;> simp), h2 Complex.I 1 (by ext i; fin_cases i <;> simp)]

end IsTwistChart

variable {g : ℕ} {α β : Fin g → Circle → M} {χ : VecThree → M} {i₀ : Fin g}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {θl θu : Fin g → ℝ}
  {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}

/-- The lower circles are smooth. -/
theorem isBasedCircle_lower {H₁ H₂ : Set M} [T2Space M]
    (hc : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu) (i : Fin g) :
    IsBasedCircle (𝓡 3) (α i) := by
  obtain ⟨_, -, h1, -, -⟩ := hc.lower i
  exact isBasedCircle_of_isCircleRotation (hc.isHeegaardDiagram.lower_isEmbedding i) h1

/-- At the base point the combing has a zero, and points to the side of the disc. -/
theorem IsTwistChart.isCombingZero_rimMap {H₁ H₂ : Set M} [T2Space M]
    (hE : IsTwistChart o h (α i₀) E) (hc : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu) :
    IsCombingZero F h (rimMap E 0) ∧ frameGradient F h (rimMap E 0) 0 < 0 := by
  have h1 : rimMap E 0 = α i₀ 1 := by
    rw [← hE.rimCircle_one, ← Circle.exp_zero, rimCircle_exp, Complex.ofReal_zero]
  obtain ⟨_, -, ⟨-, -, -, -, -, -, -, -, -, h2, h3, h4⟩, -, -⟩ := hc.lower i₀
  rw [h1]
  exact ⟨⟨h2, h3⟩, by linarith⟩

/-- **The half turn of the combing** at the base point, on the left of the circle. -/
theorem IsTwistPlace.exists_rimTurn [T2Space M] (hE : IsTwistPlace o h α β χ i₀ E)
    (hF : IsLooselyPresented o F h α β χ)
    (hc : IsCombed o F {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu ψu) :
    ∃ r > 0, ∃ a : ℂ → ℝ, ContinuousOn a {z | z ≠ 0 ∧ ‖z‖ < r ∧ 0 ≤ z.im} ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < r → 0 ≤ z.im → IsAngle
        (turnVector F h (rimMap E z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (rimMap E) z (1 : ℂ))).re
        (turnVector F h (rimMap E z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (rimMap E) z (1 : ℂ))).im (a z)) ∧
      ∀ x : ℝ, x ∈ Ioo 0 r → |a x| < 1 / 4 ∧ |a (-x) - 1 / 2| < 1 / 4 := by
  have hh := hc.contMDiff
  obtain ⟨hz, hz0⟩ := hE.chart.isCombingZero_rimMap hc
  have hγ : ∀ j, Function.update α i₀ (rimCircle E) j = α j ∨
      j = i₀ ∧ Function.update α i₀ (rimCircle E) j = rimCircle E := fun j => by
    rcases eq_or_ne j i₀ with rfl | hj
    exacts [.inr ⟨rfl, Function.update_self ..⟩, .inl (Function.update_of_ne hj ..)]
  have hlo : HasLooseFan o h (-1) (Function.update α i₀ (rimCircle E)) χ F := by
    refine hF.lower.of_range_eq 1 (isBasedCircle_lower hc) (fun j => ?_) (fun j => ?_) fun j => ?_
    all_goals rcases hγ j with hj | ⟨rfl, hj⟩ <;> rw [hj]
    exacts [isBasedCircle_lower hc j, hE.chart.isBasedCircle_rimCircle, rfl,
      hE.chart.range_rimCircle, rfl, hE.chart.rimCircle_one]
  obtain ⟨r, hr, h1⟩ := hlo.exists_turn (j := i₀) (κ := rimMap E) (φ := id) (.inr rfl) hh
    hF.chart.1.continuous (fun v hv h1 => by
      rw [Function.update_self, hE.chart.rimCircle_one, ← hE.chart.base] at h1
      exact hE.ball v hv ⟨_, h1.symm⟩)
    (contMDiff_rimMap hE.chart.contMDiff).contMDiffAt (.of_forall hE.chart.apply_rimMap)
    (.of_forall fun x => by rw [Function.update_self, id, rimCircle_exp]) contDiffAt_id rfl
    (by simp) ((F _).apply_symm_apply _) ((F _).apply_symm_apply _)
    (hE.chart.frameGradient_mul_det_rimMap_pos hc.isFraming hh hz hz0.ne)
  have h2 := h1 1 (.inl rfl)
  simp only [one_mul] at h2
  exact ⟨r, hr, h2⟩

/-- **The winding number of the normal** around the disc. -/
theorem IsTwistPlace.hasWinding [T2Space M] (hE : IsTwistPlace o h α β χ i₀ E)
    (hF : IsLooselyPresented o F h α β χ)
    (hc : IsCombed o F {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu ψu) {m : ℤ}
    (hm : (m : ℝ) - 1 / 2 = θl i₀) :
    HasWinding (fun z => lastTwo (unitNormal F h (E (planePoint z)))) (-m) := by
  have hFr := hc.isFraming
  have hh := hc.contMDiff
  have hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0 := fun p hp h0 => by
    obtain ⟨i, hi⟩ := hc.regular p hp
    exact hi (by rw [← gradVec_apply, h0, PiLp.zero_apply])
  obtain ⟨hz, hz0⟩ := hE.chart.isCombingZero_rimMap hc
  obtain ⟨r, hr, a, ha, haT, ha1⟩ := hE.exists_rimTurn hF hc
  have hpos := hE.chart.frameGradient_mul_det_rimMap_pos hFr hh hz hz0.ne
  set κ := rimMap E with hκd
  have hκ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ κ := contMDiff_rimMap hE.chart.contMDiff
  have hκ0 : ∀ z, h (κ z) = 0 := hE.chart.apply_rimMap
  have hg : Continuous fun z => gradVec F h (κ z) := (continuous_gradVec hFr hh).comp hκ.continuous
  have hN : Continuous fun z => unitNormal F h (κ z) :=
    (hg.norm.inv₀ fun z => norm_ne_zero_iff.2 (hreg _ (hκ0 z))).smul hg
  have hN0 : unitNormal F h (κ 0) 0 = -1 := (unitNormal_eq_iff (.inr rfl)).2 ⟨hz, by linarith⟩
  have hne : ∀ᶠ z in 𝓝 0, unitNormal F h (κ z) 0 ≠ 1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hN).continuousAt.eventually_ne
      (show unitNormal F h (κ 0) 0 ≠ 1 by rw [hN0]; norm_num)
  obtain ⟨ρ, hρ, hρ1⟩ := Metric.eventually_nhds_iff_ball.1 hne
  have hZ : ∀ᶠ z in 𝓝 0, ContinuousAt
      (fun z => turnFactor (unitNormal F h (κ z)) (frameImage F κ 1 z)) z := hne.mono fun z hz =>
    ContinuousAt.comp (f := fun z => (unitNormal F h (κ z), frameImage F κ 1 z))
      (continuousAt_turnFactor hz) (hN.prodMk (continuous_frameImage hFr hκ 1)).continuousAt
  have hZ0 : turnFactor (unitNormal F h (κ 0)) (frameImage F κ 1 0) ≠ 0 := fun h0 => by
    have h1 : lastTwo (unitNormal F h (κ 0)) = 0 := Complex.ext
      ((congrArg (‖gradVec F h (κ 0)‖⁻¹ * ·) hz.1).trans (mul_zero _))
      ((congrArg (‖gradVec F h (κ 0)‖⁻¹ * ·) hz.2).trans (mul_zero _))
    rw [turnFactor, h1, map_zero, zero_div, mul_zero, add_zero, map_eq_zero] at h0
    have h2 : frameImage F κ 1 0 1 = 0 := congrArg Complex.re h0
    have h3 : frameImage F κ 1 0 2 = 0 := congrArg Complex.im h0
    rw [h2, h3, zero_mul, zero_mul, sub_zero, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hzero : ∀ z, lastTwo (gradVec F h (κ z)) = 0 → ∃ k : ℤ, z = (2 * π * k : ℝ) :=
    fun z h0 => by
      have h1 := rimMap_apply E z
      have h2 := hE.eq_base_of_isCombingZero hF hreg
        ((hE.chart.apply_eq_zero_iff _).1 ((congrArg h h1).symm.trans (hκ0 z)))
        (by rw [← h1]; exact ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩)
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff z.re).1 (congrArg (fun x : VecThree => x 0) h2)
      have h3 : z.im - 2 = -2 := congrArg (fun x : VecThree => x 2) h2
      exact ⟨k, Complex.ext (by rw [Complex.ofReal_re, ← hk]; ring)
        (by rw [Complex.ofReal_im]; linarith)⟩
  have hturn : IsAngleOn (fun z => lastTwo (gradVec F h (κ z)) *
      turnFactor (unitNormal F h (κ z)) (frameImage F κ 1 z)) a
        {z | z ≠ 0 ∧ ‖z‖ < min r ρ ∧ 0 ≤ z.im} := by
    refine ⟨ha.mono fun z hz => ⟨hz.1, hz.2.1.trans_le (min_le_left _ _), hz.2.2⟩, fun z hz => ?_⟩
    have h1 : turnVector F h (κ z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ z (1 : ℂ)) =
        lastTwo (gradVec F h (κ z)) * turnFactor (unitNormal F h (κ z)) (frameImage F κ 1 z) :=
      turnVector_eq_mul (hreg _ (hκ0 z))
        (hρ1 z (mem_ball_zero_iff.2 (hz.2.1.trans_le (min_le_right _ _))))
        ((mfderiv_eq_sum_frameGradient F h (κ z) _).trans
          (sum_frameImage_mul_frameGradient hh hκ hκ0 1 z))
    rw [← h1]
    exact haT z hz.1 (hz.2.1.trans_le (min_le_left _ _)) hz.2.2
  obtain ⟨φ, hφ, he⟩ := hE.chart.rim
  obtain ⟨_, -, hl, -, -⟩ := hc.lower i₀
  obtain ⟨-, -, hψ, hψa, -, -, hψ₀, hψ₁, -⟩ := hφ.isCircleRotation (isBasedCircle_lower hc i₀)
    hE.chart.isBasedCircle_rimCircle hE.chart.rimCircle_one (fun τ hτ => by
      rw [← he τ hτ, rimCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]) hl
  obtain ⟨Ψ, hΨ, hΨp⟩ := exists_isAngleOn_upper (continuous_lastTwo.comp hg) hzero
    (fun z => by rw [Function.comp_apply, hκd, rimMap_add_two_pi, Function.comp_apply])
    ⟨hψ, fun τ hτ => by
      rw [Function.comp_apply, hκd, ← rimCircle_exp]
      exact (hψa τ hτ).2⟩ hψ₀ hψ₁ (lt_min hr hρ) hZ hZ0 hturn
    (fun x hx => ha1 x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩) (w := -m) (by push_cast; linarith)
  refine HasWinding.of_isAngle (a := fun s => Ψ (s + 2 * Complex.I))
    (hΨ.1.comp_continuous (by fun_prop) fun s => by simp) (fun s => ?_) fun s => ?_
  · rw [← hΨp _ (by simp)]
    congr 1
    push_cast
    ring
  · have h1 : E (planePoint (Circle.exp s)) = κ (s + 2 * Complex.I) := by
      rw [hκd, rimMap_apply, planePoint_apply]
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [h1]
    exact (hΨ.2 (s + 2 * Complex.I) (by simp)).smul (inv_pos.2 (norm_pos_iff.2 (hreg _ (hκ0 _))))

end FurtherProofs.KuperbergFramed

end
