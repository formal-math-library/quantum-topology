/-
The combing near the base point of a circle with a fan.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PushOffTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SaddleDisc
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceChart

/-!
# The combing near the base point of a circle with a fan

A framing has a fan on one side of the Heegaard surface. On a small half circle on the surface about
the base point of a circle of the diagram, from the circle to the circle, the combing turns by half
a turn, towards the circle.

## Main results

* `FurtherProofs.KuperbergFramed.eventually_exists_isAngle_halfArc`: the half turn.
-/

open Set Filter Kuperberg Manifold
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ Θ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- One side of a circle of the diagram near its base point, pushed into the handlebody. The
function `f` increases away from the circle, and the first vector of the frame does not lie in the
angle between the fan and the gradient of `f`. -/
theorem exists_saddleFunction (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hσ : σ = 1 ∨ σ = -1)
    (hχ : Continuous χ)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    {j : Fin g} (hoff : γ j 1 ∉ χ '' Metric.closedBall 0 1) (hz : IsCombingZero F h (γ j 1))
    {X : EuclideanSpace ℝ (Fin 3) → M} (hX : IsSurfaceChart o h X) {κ : ℂ → M} (hX0 : X 0 = κ 0)
    (hκ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ κ 0) (hκh : ∀ᶠ z in 𝓝 0, h (κ z) = 0) (hκ0 : κ 0 = γ j 1)
    {u : ℝ → Circle} (hu : Tendsto u (𝓝 0) (𝓝 1)) (hκγ : ∀ᶠ x : ℝ in 𝓝 0, κ x = γ j (u x))
    (hpos : 0 < frameGradient F h (κ 0) 0 * (frameImage F κ 1 0 1 * frameImage F κ Complex.I 0 2 -
      frameImage F κ 1 0 2 * frameImage F κ Complex.I 0 1)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (f : M → ℝ) (P : ℂ × ℝ → M), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (κ 0) ∧
      (∀ᶠ x : ℝ in 𝓝 0, ∑ i, frameImage F κ 1 x i * frameGradient F f (κ x) i = 0) ∧
      0 < gradVec F f (κ 0) 1 ^ 2 + gradVec F f (κ 0) 2 ^ 2 ∧
      ε * tripleDet (frameImage F κ 1 0) (gradVec F h (κ 0)) (gradVec F f (κ 0)) < 0 ∧
      (∀ᶠ q in 𝓝 0, ContinuousAt P q) ∧ (∀ᶠ z in 𝓝 0, P (z, 0) = κ z) ∧
      ∀ᶠ q in 𝓝 0, 0 < q.2 → 0 ≤ ε * q.1.im → ∃ v, 0 < σ * v 2 ∧ Θ v = P q ∧
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          (a * σ) • fanVelocity F Θ v + b • gradVec F f (Θ v) ≠ EuclideanSpace.single 0 1 := by
  have hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (X 0) ≠ 0 := fun h0 => by
    rw [← hX0, frameGradient, h0] at hpos
    exact hpos.ne' (zero_mul _)
  obtain ⟨f, hf, hrim, ⟨y, hy, hfy⟩, hfmem, hfcone⟩ :=
    exists_discFunction hσ hh hΘ hX (hX0.trans hκ0) hreg
  have hκd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) κ 0 := hκ.mdifferentiableAt (by simp)
  rw [← hκ0] at hf hfmem hfcone hz hoff
  have hhW : ∀ w : ℂ, ∑ i, frameImage F κ w 0 i * frameGradient F h (κ 0) i = 0 := fun w => by
    rw [← fderiv_comp_eq_sum (hh.mdifferentiableAt (by simp)) hκd]
    have h1 : h ∘ κ =ᶠ[𝓝 0] fun _ => 0 := hκh
    rw [h1.fderiv_eq]
    simp
  have hfκ : ∀ᶠ x : ℝ in 𝓝 0, f (κ x) = 0 := by
    filter_upwards [hκγ, hu.eventually hrim] with x hx hx0
    rw [hx, hx0]
  have hκ1 : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) 1 κ z :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hκ.of_le (by simp))
  have hf1 : ∀ᶠ p in 𝓝 (κ 0), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f p :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))
  have hof : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  have hreal : ∀ᶠ x : ℝ in 𝓝 0, ∑ i, frameImage F κ 1 x i * frameGradient F f (κ x) i = 0 := by
    filter_upwards [eventually_eventually_nhds.2 hfκ, hof.eventually hκ1,
      hof.eventually (hκ.continuousAt.eventually hf1)] with x hx hκx hfx
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) κ x := hκx.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (κ x) := hfx.mdifferentiableAt (by simp)
    rw [← fderiv_comp_eq_sum h2 h1]
    have h3 : HasFDerivAt (f ∘ κ) (fderiv ℝ (f ∘ κ) x) (x : ℂ) :=
      (mdifferentiableAt_iff_differentiableAt.1 (h2.comp _ h1)).hasFDerivAt
    have h4 := h3.comp_hasDerivAt x (hasDerivAt_id x).ofReal_comp
    exact h4.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hx)
  have hXsum : ∀ {k : M → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (κ 0) → fderiv ℝ (k ∘ X) 0 y =
      ∑ i, frameImage F X y 0 i * frameGradient F k (κ 0) i := fun {k} hk => by
    rw [← hX0] at hk ⊢
    exact fderiv_comp_eq_sum hk (hX.1.mdifferentiableAt (by simp)) y
  obtain ⟨hgg, hW, hsign⟩ := saddle_signs (Y := frameImage F X y 0) (g := gradVec F f (κ 0))
    (N := gradVec F h (κ 0)) hz.1 hz.2 (hhW 1) (hhW Complex.I)
    ((hXsum (hh.mdifferentiableAt (by simp))).symm.trans
      (fderiv_comp_eq_zero_of_isSurfaceChart hh hX hy))
    (by simpa [gradVec_apply] using hreal.self_of_nhds)
    (fun h1 => hfy ((hXsum (hf.mdifferentiableAt (by simp))).trans h1)) hpos
  obtain ⟨s, hs2, hs⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 < ε * s * ∑ i, frameImage F κ Complex.I 0 i *
      gradVec F f (κ 0) i := by
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    rcases lt_or_gt_of_ne hW with h1 | h1
    · exact ⟨-ε, by linarith, by rw [mul_neg, hε2]; linarith⟩
    · exact ⟨ε, hε2, by rw [hε2]; linarith⟩
  have hs0 : s ≠ 0 := left_ne_zero_of_mul (hs2.trans_ne one_ne_zero)
  have hgrad : ∀ {p : M}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f p → ∀ i,
      frameGradient F (s • f) p i = s * frameGradient F f p i := fun {p} hp i => by
    rw [frameGradient, const_smul_mfderiv (hp.mdifferentiableAt (by simp))]
    rfl
  obtain ⟨P, hPc, hP0, hP⟩ := exists_pushOff hσ hX (hκ1.mono fun z hz => hz.continuousAt) hX0.symm
    hκh (hX0 ▸ hf) hy hfy hs0
  have hcone := eventually_of_isFan hσ hχ hΘ hκh.self_of_nhds hoff hfcone
  have hside : ∀ᶠ z : ℂ in 𝓝 0, 0 ≤ ε * z.im → 0 ≤ s * f (κ z) := by
    refine eventually_nonneg_of_forall_real (f := f ∘ κ)
      ((contMDiffAt_iff_contDiffAt.1 (hf.comp 0 hκ)).hasStrictFDerivAt (by simp)) hfκ hε ?_
    rw [fderiv_comp_eq_sum (hf.mdifferentiableAt (by simp)) hκd]
    exact hs
  have hPκ : Tendsto P (𝓝 0) (𝓝 (κ 0)) := by
    have h1 := hPc.self_of_nhds.tendsto
    rwa [show P 0 = κ 0 from hP0.self_of_nhds] at h1
  refine ⟨s • f, P, (contDiff_const_smul s).contMDiff.contMDiffAt.comp (κ 0) hf, ?_, ?_, ?_, hPc,
    hP0, ?_⟩
  · filter_upwards [hreal, hof.eventually (hκ.continuousAt.eventually hf1)] with x hx hfx
    simp only [hgrad hfx, mul_left_comm _ s, ← Finset.mul_sum, hx, mul_zero]
  · rw [gradVec_apply, gradVec_apply, hgrad hf1.self_of_nhds, hgrad hf1.self_of_nhds]
    refine hgg.trans_eq ?_
    rw [gradVec_apply, gradVec_apply]
    linear_combination -(frameGradient F f (κ 0) 1 ^ 2 + frameGradient F f (κ 0) 2 ^ 2) * hs2
  · have h1 : gradVec F (s • f) (κ 0) = s • gradVec F f (κ 0) := by
      ext i
      exact hgrad hf1.self_of_nhds i
    rw [h1]
    exact hsign ε s hs
  · filter_upwards [hP, (continuous_fst.tendsto (0 : ℂ × ℝ)).eventually hside, hPκ.eventually hcone,
      hPκ.eventually hfmem, hPκ.eventually hf1] with q hq hqs hqc hqm hqf hpos' him
    obtain ⟨h1, h2⟩ := hq hpos'
    have h3 : 0 < s * f (P q) := (hqs him).trans_lt h2
    obtain ⟨v, hv, hvP⟩ := hqm h1 (right_ne_zero_of_mul h3.ne')
    refine ⟨v, hv, hvP, fun a b ha hb => ?_⟩
    have h4 := hqc v hv hvP a (b / (2 * (s * f (P q)))) ha (by positivity)
    rw [← hvP] at hqf h3 h4
    have h5 : b • gradVec F (s • f) (Θ v) =
        (b / (2 * (s * f (Θ v)))) • WithLp.toLp 2 (frameGradient F (f ^ 2) (Θ v)) := by
      ext i
      rw [IsPresentedFraming.frameGradient_sq F (hqf.mdifferentiableAt (by simp))]
      simp only [PiLp.smul_apply, gradVec_apply, hgrad hqf, smul_eq_mul, Pi.smul_apply]
      have h6 : f (Θ v) ≠ 0 := right_ne_zero_of_mul h3.ne'
      field_simp
      linear_combination b * frameGradient F f (Θ v) i * hs2
    rw [h5]
    exact h4

omit [T2Space M] in
/-- The image of a vector under the differential of a map depends continuously on the point. -/
theorem continuousAt_frameImage (hF : IsFraming o F) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E → M} {z : E} (hG : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) 1 G z) (w : E) :
    ContinuousAt (frameImage F G w) z := by
  have h1 : Continuous fun x : E => (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp (Continuous.prodMk_left w)
  exact hF.continuous_symm.continuousAt.comp ((continuousAt_tangentMap (p := ⟨z, w⟩) hG).comp
    (f := fun x : E => (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) E)) h1.continuousAt)

/-- **The combing turns by half a turn** on a small half circle about the base point of a circle of
the diagram. -/
theorem eventually_exists_isAngle_halfArc (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hσ : σ = 1 ∨ σ = -1) (hχ : Continuous χ)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    {j : Fin g} (hoff : ∀ v, ‖v‖ ≤ 1 → χ v ≠ γ j 1) (hz : ∀ i, IsCombingZero F h (γ i 1))
    (hz0 : 0 < σ * frameGradient F h (γ j 1) 0) {κ : ℂ → M}
    (hκ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ κ 0) (hκh : ∀ᶠ z in 𝓝 0, h (κ z) = 0) (hκ0 : κ 0 = γ j 1)
    {u : ℝ → Circle} (hu : Tendsto u (𝓝 0) (𝓝 1)) (hκγ : ∀ᶠ x : ℝ in 𝓝 0, κ x = γ j (u x))
    (hzero : ∀ᶠ z in 𝓝[≠] 0, ¬IsCombingZero F h (κ z))
    (hright : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < frameImage F κ 1 x 0)
    (hleft : ∀ᶠ x : ℝ in 𝓝[>] 0, frameImage F κ 1 (-x : ℝ) 0 < 0)
    (hpos : 0 < frameGradient F h (κ 0) 0 * (frameImage F κ 1 0 1 * frameImage F κ Complex.I 0 2 -
      frameImage F κ 1 0 2 * frameImage F κ Complex.I 0 1)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, IsAngle
        (combingTurn F h (κ (halfArc ρ ε θ)) (frameImage F κ 1 (halfArc ρ ε θ))).re
        (combingTurn F h (κ (halfArc ρ ε θ)) (frameImage F κ 1 (halfArc ρ ε θ))).im (a θ)) ∧
      |a 0| < 1 / 4 ∧ |a 1 - ε / 2| < 1 / 4 := by
  have hκz : IsCombingZero F h (κ 0) := hκ0 ▸ hz j
  have hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (κ 0) ≠ 0 := fun h0 => by
    rw [frameGradient, h0] at hpos
    exact hpos.ne' (zero_mul _)
  have hoff' : γ j 1 ∉ χ '' Metric.closedBall 0 1 := by
    rintro ⟨v, hv, hvj⟩
    exact hoff v (mem_closedBall_zero_iff.1 hv) hvj
  obtain ⟨X, hX, hX0⟩ := exists_isSurfaceChart o hh hκh.self_of_nhds hreg
  obtain ⟨f, P, hf, hreal, hgg, hsign, hPc, hP0, hP⟩ := exists_saddleFunction hh hσ hχ hΘ hoff'
    (hz j) hX hX0 hκ hκh hκ0 hu hκγ hpos hε
  have hκ1 : ∀ᶠ z in 𝓝 (0 : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) 1 κ z :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hκ.of_le (by simp))
  have hf1 : ∀ᶠ p in 𝓝 (κ 0), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f p :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp))
  have hκt : Tendsto κ (𝓝 0) (𝓝 (κ 0)) := hκ.continuousAt
  have hN0 : gradVec F h (κ 0) ≠ 0 := fun h0 => by
    have h1 : frameGradient F h (κ 0) 0 = 0 := by rw [← gradVec_apply, h0]; rfl
    exact left_ne_zero_of_mul hpos.ne' h1
  have hN : ∀ᶠ z in 𝓝 0, gradVec F h (κ z) ≠ 0 :=
    hκt.eventually ((continuous_gradVec hF hh).continuousAt.eventually_ne hN0)
  have hVN : ∀ᶠ z in 𝓝 0, ∑ i, frameImage F κ 1 z i * frameGradient F h (κ z) i = 0 := by
    filter_upwards [eventually_eventually_nhds.2 hκh, hκ1] with z hz hκz
    rw [← fderiv_comp_eq_sum (hh.mdifferentiableAt (by simp)) (hκz.mdifferentiableAt (by simp))]
    have h1 : h ∘ κ =ᶠ[𝓝 z] fun _ => 0 := hz
    rw [h1.fderiv_eq]
    simp
  have hdet : ∀ᶠ z in 𝓝 0,
      ε * tripleDet (frameImage F κ 1 z) (gradVec F h (κ z)) (gradVec F f (κ z)) < 0 := by
    have h1 : ContinuousAt (fun z =>
        (frameImage F κ 1 z, gradVec F h (κ z), gradVec F f (κ z))) 0 :=
      (continuousAt_frameImage hF hκ1.self_of_nhds 1).prodMk
        (((continuous_gradVec hF hh).continuousAt.comp hκ.continuousAt).prodMk
          ((continuousAt_gradVec hF hf1.self_of_nhds).comp hκ.continuousAt))
    exact (continuousAt_const.mul (continuous_tripleDet.continuousAt.comp h1)).eventually_lt
      continuousAt_const hsign
  have hD : ∀ᶠ x : M × EuclideanSpace ℝ (Fin 3) in 𝓝 (κ 0, unitNormal F h (κ 0)),
      0 < σ * (x.2 0 * (gradVec F f x.1 1 ^ 2 + gradVec F f x.1 2 ^ 2) -
        gradVec F f x.1 0 * (x.2 1 * gradVec F f x.1 1 + x.2 2 * gradVec F f x.1 2)) := by
    have h1 : ∀ i, ContinuousAt (fun x : M × EuclideanSpace ℝ (Fin 3) => gradVec F f x.1 i)
        (κ 0, unitNormal F h (κ 0)) := fun i =>
      ContinuousAt.comp (g := fun p => gradVec F f p i) (f := Prod.fst)
        (x := (κ 0, unitNormal F h (κ 0)))
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp
          (continuousAt_gradVec hF hf1.self_of_nhds)) continuousAt_fst
    have h2 : ∀ i, ContinuousAt (fun x : M × EuclideanSpace ℝ (Fin 3) => x.2 i)
        (κ 0, unitNormal F h (κ 0)) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).continuousAt
    refine continuousAt_const.eventually_lt (continuousAt_const.mul
      (((h2 0).mul (((h1 1).pow 2).add ((h1 2).pow 2))).sub
        ((h1 0).mul (((h2 1).mul (h1 1)).add ((h2 2).mul (h1 2)))))) ?_
    have h3 : ∀ i, unitNormal F h (κ 0) i = ‖gradVec F h (κ 0)‖⁻¹ * frameGradient F h (κ 0) i :=
      fun i => rfl
    have h4 : 0 < ‖gradVec F h (κ 0)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hN0)
    rw [← hκ0] at hz0
    have h5 := mul_pos (mul_pos h4 hz0) hgg
    rw [h3, h3, h3, hκz.1, hκz.2]
    linarith
  have hun : Tendsto (fun z => (κ z, unitNormal F h (κ z))) (𝓝 0)
      (𝓝 (κ 0, unitNormal F h (κ 0))) := by
    have h1 := (continuous_gradVec hF hh).continuousAt (x := κ 0)
    exact hκt.prodMk_nhds (((h1.norm.inv₀ (norm_ne_zero_iff.2 hN0)).smul h1).tendsto.comp hκt)
  have hball : ∀ᶠ z in 𝓝 0, κ z ∉ χ '' Metric.closedBall 0 1 := hκt.eventually
    (((isCompact_closedBall _ _).image hχ).isClosed.isOpen_compl.mem_nhds (hκ0 ▸ hoff'))
  have hXκ : ∀ᶠ z in 𝓝 0, ∃ y, y 2 = 0 ∧ X y = κ z := by
    filter_upwards [hκt.eventually ((isOpenEmbedding_of_isSurfaceChart hX).isOpen_range.mem_nhds
      ⟨0, hX0⟩), hκh] with z hz hz0
    obtain ⟨y, hy⟩ := hz
    exact ⟨y, by rw [← sign_eq_zero_iff, ← hX.2.2.2, hy, hz0, sign_zero], hy⟩
  have hPκ : Tendsto P (𝓝 0) (𝓝 (κ 0)) := by
    have h1 := hPc.self_of_nhds.tendsto
    rwa [show P 0 = κ 0 from hP0.self_of_nhds] at h1
  have hr0 : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr1 : Tendsto (fun ρ : ℝ => -ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [eventually_halfArc hκ1 ε, eventually_halfArc (hκt.eventually hf1) ε,
    eventually_halfArc hN ε, eventually_halfArc hVN ε, eventually_halfArc hdet ε,
    eventually_halfArc (hun.eventually (eventually_eventually_nhds.2 hD)) ε,
    eventually_halfArc hball ε, eventually_halfArc hXκ ε,
    eventually_halfArc (eventually_nhdsWithin_iff.1 hzero) ε, eventually_halfArc_prod hPc ε,
    eventually_halfArc hP0 ε, eventually_halfArc_prod hP ε,
    eventually_halfArc_prod (hPκ.eventually hf1) ε, hr0.eventually hreal, hr1.eventually hreal,
    hright, hleft, self_mem_nhdsWithin] with ρ aκ af aN aVN adet aD aball aX azero aPc aP0 aP aPf
    areal areal' aright aleft hρ
  have hρ0 : (0 : ℝ) < ρ := hρ
  have harc : Continuous (halfArc ρ ε) := (continuous_halfArc ε).comp (Continuous.prodMk_right ρ)
  refine exists_isAngle_of_pushOff (c := fun θ => κ (halfArc ρ ε θ))
    (V := fun θ => frameImage F κ 1 (halfArc ρ ε θ)) (P := fun q => P (halfArc ρ ε q.2, q.1))
    hF hh hσ hX hχ hΘ hz hε
    (continuous_iff_continuousAt.2 fun θ => (aκ θ).continuousAt.comp harc.continuousAt)
    (continuous_iff_continuousAt.2 fun θ =>
      (continuousAt_frameImage hF (aκ θ) 1).comp harc.continuousAt) aX
    (fun θ => azero θ fun h0 => hρ0.ne' ?_) aball aN aVN af adet aD (fun θ => ?_) ?_ ?_ ?_ ?_ ?_
  · rw [← abs_eq_zero, ← norm_halfArc ρ ε θ, h0, norm_zero]
  · have h1 : Continuous fun q : ℝ × ℝ => (halfArc ρ ε q.2, q.1) :=
      (harc.comp continuous_snd).prodMk continuous_fst
    have h2 := (aPc θ 0 (by simpa using hρ0.le)).tendsto.comp (h1.tendsto (0, θ))
    rwa [aP0 θ] at h2
  · filter_upwards [Ioc_mem_nhdsGT hρ0] with l hl θ hθ
    have hl' : |l| ≤ ρ := by
      rw [abs_of_pos hl.1]
      exact hl.2
    exact ⟨(aPc θ l hl').comp (f := fun θ' => (halfArc ρ ε θ', l))
      (harc.prodMk continuous_const).continuousAt, aPf θ l hl',
      aP θ l hl' hl.1 (mul_im_halfArc_nonneg hε hρ0.le hθ)⟩
  · simp only [halfArc_zero]
    exact aright
  · simp only [halfArc_one hε]
    exact aleft
  · simp only [halfArc_zero]
    exact areal
  · simp only [halfArc_one hε]
    exact areal'

end FurtherProofs.KuperbergFramed
