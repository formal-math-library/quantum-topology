/-
The frames of a 2-handlebody along the flat discs of a handle chart.
-/
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.BallFrame
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Parity.FrameChange
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Parity.HandleCap

/-!
# Frames along the discs of a handle chart

The flat discs of a handle chart of a 2-handlebody reach into the ball.  The complex matrices with
the columns `(z, 1 - |z|)` and `(|z| - 1, z̄)` are invertible over the closed disc, and diagonal on
its rim.  With them the chart has a positive frame over the disc, which on the rim is the frame of
the ball, turned back once about the core of the tube.

## Main definitions

* `FurtherNotions.QuadraticCorrection.chartVector ρ z`: the frame of `ℂ × ℂ`.

## Main results

* `FurtherNotions.QuadraticCorrection.isTubeReading_of_preconnected`: positivity at one point.
* `FurtherNotions.QuadraticCorrection.mfderiv_chart`: the differential of the chart in the ball.
* `FurtherNotions.QuadraticCorrection.exists_chartReading`: the frame.
-/

open Set Metric Module Function Filter FloerAnalysis FloerAnalysis.LoopSurgery Gauge Manifold3.KKT
open FurtherNotions.SpinSurface FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev V₃ : Type := ℝ × ℂ

section General

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- **Frames along a connected family.**  A continuous frame that is positive at one point is
positive. -/
theorem isTubeReading_of_preconnected {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {b : Z → X} {A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (b z)}
    (hc : Continuous fun p : Z × TubeVector => (⟨b p.1, A p.1 p.2⟩ : TangentBundle (𝓡∂ 4) X))
    (hb : ∀ z, Bijective (A z)) {z₀ : Z}
    (h₀ : ∀ B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (b z₀)), (∀ i, B i = A z₀ (tubeBasis i)) →
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun (b z₀)) :
    IsTubeReading oX b A := by
  let B : ∀ z, Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (b z)) := fun z =>
    tubeBasis.map (LinearEquiv.ofBijective (A z).toLinearMap (hb z))
  have hB : ∀ z i, B z i = A z (tubeBasis i) := fun z i => rfl
  have hbc : Continuous b := (FiberBundle.continuous_proj _ _).comp
    (hc.comp (continuous_id.prodMk continuous_const) :
      Continuous fun z => (⟨b z, A z 0⟩ : TangentBundle (𝓡∂ 4) X))
  let i₄ : Fin 4 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) :=
    finCongr finrank_euclideanSpace_fin.symm
  let S : Set Z := {z | ((B z).reindex i₄).orientation = oX.toFun (b z)}
  have hev : ∀ w : Z, ∀ᶠ z in 𝓝 w, z ∈ S ↔ w ∈ S := fun w => by
    let q : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := B w
    let d : Z → ℝ := fun z => q.det fun i => tangentCoordChange (𝓡∂ 4) (b z) (b w) (b z) (B z i)
    have hd : ContinuousAt d w := (Manifold.continuous_basis_det q).continuousAt.comp
      (continuousAt_pi.2 fun i => ((FiberBundle.continuousAt_totalSpace _ _).1
        (hc.comp (continuous_id.prodMk (continuous_const (y := tubeBasis i)))).continuousAt).2)
    have hd1 : d w = 1 := Eq.trans (congrArg q.det (funext fun i =>
      tangentCoordChange_self (mem_extChartAt_source _))) q.det_self
    filter_upwards [hbc.continuousAt.eventually (oX.locally_const (b w)),
      hd.eventually (lt_mem_nhds (a := (0 : ℝ)) (by rw [hd1]; exact one_pos))] with z hA hdz
    obtain ⟨C, hC, hCo⟩ := hA
    have h1 : (((B z).reindex i₄).map C).orientation = ((B w).reindex i₄).orientation := by
      rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
      refine hdz.trans_eq (congrArg q.det (funext fun i => ?_))
      simp [hC]
    show ((B z).reindex i₄).orientation = _ ↔ ((B w).reindex i₄).orientation = _
    rw [← h1, ← hCo, Basis.orientation_map]
    exact (Orientation.map _ C).injective.eq_iff.symm
  have hS : IsClopen S := ⟨⟨isOpen_iff_eventually.2 fun w hw =>
      (hev w).mono fun _ hz h => hw (hz.1 h)⟩,
    isOpen_iff_eventually.2 fun w hw => (hev w).mono fun _ hz => hz.2 hw⟩
  refine ⟨hc, hb, fun z B' hB' => ?_⟩
  rw [show B' = B z from Basis.eq_of_apply_eq fun i => (hB' i).trans (hB z i).symm]
  exact (hS.eq_univ ⟨z₀, h₀ (B z₀) (hB z₀)⟩).symm.subset (mem_univ z)

end General

/-- The vectors of `ℝ³ × ℝ` over a flat disc of radius `ρ` of a handle chart. -/
def chartVector (ρ : ℝ) (z : ℂ) : TubeVector →L[ℝ] ℂ × ℂ :=
  let α : TubeVector → ℂ := fun v => v.2 + ρ * ((2 - ρ)⁻¹ * (tubeCoord v.1).1 : ℝ) * Complex.I
  let β : TubeVector → ℂ := fun v => ((2 - ρ)⁻¹ : ℝ) * (tubeCoord v.1).2
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (z * α v - (1 - ‖z‖ : ℝ) * β v, (1 - ‖z‖ : ℝ) * α v + conj z * β v)
      map_add' := fun v v' => by
        refine Prod.ext ?_ ?_ <;> simp [α, β] <;> ring
      map_smul' := fun c v => by
        refine Prod.ext ?_ ?_ <;> simp [α, β] <;> ring }

/-- Its values. -/
theorem chartVector_apply (ρ : ℝ) (z : ℂ) (v : TubeVector) : chartVector ρ z v =
    (z * (v.2 + ρ * ((2 - ρ)⁻¹ * (tubeCoord v.1).1 : ℝ) * Complex.I) -
      (1 - ‖z‖ : ℝ) * (((2 - ρ)⁻¹ : ℝ) * (tubeCoord v.1).2),
    (1 - ‖z‖ : ℝ) * (v.2 + ρ * ((2 - ρ)⁻¹ * (tubeCoord v.1).1 : ℝ) * Complex.I) +
      conj z * (((2 - ρ)⁻¹ : ℝ) * (tubeCoord v.1).2)) := rfl

/-- They are a frame. -/
theorem bijective_chartVector {ρ : ℝ} (h0 : ρ ≠ 0) (h2 : ρ < 2) (z : ℂ) :
    Bijective (chartVector ρ z) := by
  have hr : 2 - ρ ≠ 0 := sub_ne_zero.2 h2.ne'
  have hi : Injective (chartVector ρ z) := (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [chartVector_apply] at hv
    set α : ℂ := v.2 + ρ * ((2 - ρ)⁻¹ * (tubeCoord v.1).1 : ℝ) * Complex.I with hα
    set β : ℂ := ((2 - ρ)⁻¹ : ℝ) * (tubeCoord v.1).2 with hβ
    have h3 : z * α - (1 - ‖z‖ : ℝ) * β = 0 := congrArg Prod.fst hv
    have h4 : (1 - ‖z‖ : ℝ) * α + conj z * β = 0 := congrArg Prod.snd hv
    have h5 : ((‖z‖ ^ 2 + (1 - ‖z‖) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by
      nlinarith [sq_nonneg ‖z‖, sq_nonneg (1 - ‖z‖), sq_nonneg (2 * ‖z‖ - 1)])
    have h6 : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hα0 : α = 0 := (mul_eq_zero.1 (show ((‖z‖ ^ 2 + (1 - ‖z‖) ^ 2 : ℝ) : ℂ) * α = 0 by
      push_cast at h3 h4 h6 ⊢
      linear_combination conj z * h3 + (1 - (‖z‖ : ℂ)) * h4 - α * h6)).resolve_left h5
    have hβ0 : β = 0 := (mul_eq_zero.1 (show ((‖z‖ ^ 2 + (1 - ‖z‖) ^ 2 : ℝ) : ℂ) * β = 0 by
      push_cast at h3 h4 h6 ⊢
      linear_combination z * h4 - (1 - (‖z‖ : ℂ)) * h3 - β * h6)).resolve_left h5
    have h7 : v.2 = 0 := by simpa [hα] using congrArg Complex.re hα0
    have h8 : (tubeCoord v.1).1 = 0 := by
      have h10 := congrArg Complex.im hα0
      rw [hα, Complex.add_im, Complex.ofReal_im, zero_add, ← Complex.ofReal_mul,
        Complex.im_ofReal_mul, Complex.I_im, mul_one, Complex.zero_im] at h10
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h10).resolve_left h0)).resolve_left (inv_ne_zero hr)
    have h9 : (tubeCoord v.1).2 = 0 := by
      rw [hβ] at hβ0
      exact (mul_eq_zero.1 hβ0).resolve_left (Complex.ofReal_ne_zero.2 (inv_ne_zero hr))
    exact Prod.ext (tubeCoord.map_eq_zero_iff.1 (Prod.ext h8 h9)) h7
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (chartVector ρ z : TubeVector →ₗ[ℝ] ℂ × ℂ)) ?_).1 hi⟩
  simp [finrank_prod, Complex.finrank_real_complex]

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : E4 → W}
  {η : Fin m → ℂ × ℂ → W} {F : E3 → sphere (0 : E4) 1} {k : V₃ → E3} {j : Fin m}

/-- The differential of a handle chart in the ball. -/
theorem mfderiv_chart (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (H : Lasagna.HandleChart oW b η T)
    (hF : Differentiable ℝ fun x => (F x : E4)) (hk : Differentiable ℝ k)
    (hkT : ∀ t w, ‖w‖ < 1 → F (k (t, w)) = T j (t, w)) {ρ : ℝ} (h1 : 1 < ρ) (h2 : ρ < 2) {w : ℂ}
    (hw : ‖w‖ < 1) (θ t a : ℝ) (u : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j) (ρ * Circle.exp θ, w)
      (Circle.exp θ * (t + ρ * a * Complex.I), u) : E4) =
      (mfderiv (𝓡 4) (𝓡∂ 4) b ((2 - ρ) • (F (k (θ, w)) : E4))
        ((2 - ρ) • fderiv ℝ (fun x => (F x : E4)) (k (θ, w)) (fderiv ℝ k (θ, w) (a, u)) -
          t • (F (k (θ, w)) : E4)) : E4) := by
  have hr : HasDerivAt (fun x : ℝ => ρ + x * t) t 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t).const_add ρ
  have hθ : HasDerivAt (fun x : ℝ => θ + x * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add θ
  have hw' : HasDerivAt (fun x : ℝ => w + (x : ℂ) * u) u 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const u).const_add w
  let P : ℝ → ℂ × ℂ := fun x => (((ρ + x * t : ℝ) : ℂ) * Circle.exp (θ + x * a), w + x * u)
  let Q : ℝ → E4 := fun x => (2 - (ρ + x * t)) • (F (k (θ + x * a, w + x * u)) : E4)
  have hP : HasDerivAt P (Circle.exp θ * (t + ρ * a * Complex.I), u) 0 := by
    refine HasDerivAt.prodMk ?_ hw'
    refine ((hr.ofReal_comp).mul ((hθ.ofReal_comp.mul_const Complex.I).cexp)).congr_deriv ?_
    simp only [zero_mul, add_zero, Circle.coe_exp]
    ring
  have hQ : HasDerivAt Q ((2 - ρ) • fderiv ℝ (fun x => (F x : E4)) (k (θ, w))
      (fderiv ℝ k (θ, w) (a, u)) - t • (F (k (θ, w)) : E4)) 0 := by
    have h3 := (hF (k (θ, w))).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hk (θ, w)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hθ.prodMk hw') (by simp)) (by simp)
    refine ((hr.const_sub 2).smul h3).congr_deriv ?_
    simp only [zero_mul, add_zero, Function.comp_apply, Complex.ofReal_zero]
    module
  have h4 : ∀ x, 1 < ρ + x * t → ρ + x * t < 2 → ‖w + (x : ℂ) * u‖ < 1 → H j (P x) = b (Q x) := by
    intro x h5 h6 h7
    have h8 : ‖((ρ + x * t : ℝ) : ℂ) * Circle.exp (θ + x * a)‖ = ρ + x * t := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (zero_lt_one.trans h5).le]
    refine (H.eq_radial' j _ _ (h8.symm ▸ h5.le) (h8.symm ▸ h6) h7).trans ?_
    rw [h8, Complex.arg_real_mul _ (one_pos.trans h5), T.apply_arg_exp, ← hkT _ _ h7]
  have h5 : (H j ∘ P) =ᶠ[𝓝 0] b ∘ Q := by
    have h6 := hr.continuousAt
    have h7 := hw'.continuousAt.norm
    filter_upwards [h6.eventually (eventually_gt_nhds (b := 1) (by simpa using h1)),
      h6.eventually (eventually_lt_nhds (b := 2) (by simpa using h2)),
      h7.eventually (eventually_lt_nhds (b := 1) (by simpa using hw))] with x h8 h9 h10
    exact h4 x h8 h9 h10
  have hP0 : P 0 = ((ρ : ℂ) * (Circle.exp θ : ℂ), w) := by simp [P]
  have hQ0 : Q 0 = (2 - ρ) • (F (k (θ, w)) : E4) := by simp [Q]
  have hH : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j) (P 0) := by
    refine (H.isLocalDiffeomorphAt' j _ ⟨?_, ?_⟩).contMDiffAt.mdifferentiableAt (by simp)
    · rw [hP0, mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (zero_lt_one.trans h1).le]
      exact h2
    · rw [hP0]
      exact mem_ball_zero_iff.2 hw
  have hb : MDifferentiableAt (𝓡 4) (𝓡∂ 4) b (Q 0) := by
    have h6 : Lasagna.IsHandleMaps oW T b η := isHandleMaps hW
    refine (h6.isLocalDiffeomorphAt_ball ?_).contMDiffAt.mdifferentiableAt (by simp)
    rw [hQ0, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have e1 := (hH.hasMFDerivAt.comp (0 : ℝ) hP.hasFDerivAt.hasMFDerivAt).mfderiv
  have e2 := (hb.hasMFDerivAt.comp (0 : ℝ) hQ.hasFDerivAt.hasMFDerivAt).mfderiv
  have e3 := congrArg (fun f : ℝ →L[ℝ] E4 => f 1) (e1.symm.trans (h5.mfderiv_eq.trans e2))
  have e4 : ∀ v : ℂ × ℂ, (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j) (P 0) v : E4) =
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j) (ρ * Circle.exp θ, w) v : E4) := fun v =>
    congrArg (fun p => (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j) p v : E4)) hP0
  have e5 : ∀ v : E4, (mfderiv (𝓡 4) (𝓡∂ 4) b (Q 0) v : E4) =
      (mfderiv (𝓡 4) (𝓡∂ 4) b ((2 - ρ) • (F (k (θ, w)) : E4)) v : E4) := fun v =>
    congrArg (fun p => (mfderiv (𝓡 4) (𝓡∂ 4) b p v : E4)) hQ0
  refine (e4 _).symm.trans (Eq.trans ?_ (e5 _))
  refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j) (P 0)) ?_) (e3.trans
    (congrArg (mfderiv (𝓡 4) (𝓡∂ 4) b (Q 0)) ?_))
  · exact (one_smul ℝ _).symm
  · exact one_smul ℝ _

/-- **The frame over a flat disc of a handle chart.** -/
theorem exists_chartReading (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (H : Lasagna.HandleChart oW b η T) (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F)
    (hFo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) F)
    (hk : Differentiable ℝ k) (hkT : ∀ t w, ‖w‖ < 1 → F (k (t, w)) = T j (t, w)) {ρ : ℝ}
    (h1 : 1 < ρ) (h2 : ρ < 2) {w : ℂ} (hw : ‖w‖ < 1)
    (hkd : 0 < ((tubeCoord : E3 →L[ℝ] V₃).comp (fderiv ℝ k (0, w))).det)
    {D : C(closedBall (0 : ℂ) 1, W)} (hD : ∀ z, D z = H j (ρ * (z : ℂ), w)) :
    ∃ A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (D z), IsTubeReading oW D A ∧
      ∀ (θ : ℝ) (v : TubeVector), (A (discRim (Circle.exp θ)) v : E4) =
        ballFrame T b F (2 - ρ, k (θ, w))
          (fderiv ℝ k (θ, w) (axisTurn (Circle.exp (-θ)) (tubeCoord v.1)), v.2) := by
  have hFc : ContDiff ℝ ∞ fun y => (F y : E4) := by
    have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hF)
  have hr : 2 - ρ ≠ 0 := sub_ne_zero.2 h2.ne'
  have hdom : ∀ z : closedBall (0 : ℂ) 1, ((ρ : ℂ) * (z : ℂ), w) ∈ Lasagna.handleDomain := by
    refine fun z => ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 hw⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans h1).le]
    exact (mul_le_of_le_one_right (zero_lt_one.trans h1).le
      (mem_closedBall_zero_iff.1 z.2)).trans_lt h2
  let A : ∀ z : closedBall (0 : ℂ) 1, TubeVector →L[ℝ] E4 := fun z =>
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j) (ρ * (z : ℂ), w) : ℂ × ℂ →L[ℝ] E4).comp (chartVector ρ z)
  have hball : ∀ x : sphere (0 : E4) 1, (2 - ρ) • (x : E4) ∈ ball 0 1 := fun x => by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hrim : ∀ (θ : ℝ) (v : TubeVector), A (discRim (Circle.exp θ)) v =
      ballFrame T b F (2 - ρ, k (θ, w))
        (fderiv ℝ k (θ, w) (axisTurn (Circle.exp (-θ)) (tubeCoord v.1)), v.2) := fun θ v => by
    have h3 : chartVector ρ (Circle.exp θ) v =
        ((Circle.exp θ : ℂ) * (v.2 + ρ * ((2 - ρ)⁻¹ * (tubeCoord v.1).1 : ℝ) * Complex.I),
          conj (Circle.exp θ : ℂ) * (((2 - ρ)⁻¹ : ℝ) * (tubeCoord v.1).2)) := by
      rw [chartVector_apply, Circle.norm_coe]
      simp
    have h4 := mfderiv_chart hW H (hFc.differentiable (by simp)) hk hkT h1 h2 hw θ v.2
      ((2 - ρ)⁻¹ * (tubeCoord v.1).1)
      (conj (Circle.exp θ : ℂ) * (((2 - ρ)⁻¹ : ℝ) * (tubeCoord v.1).2))
    refine (congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j) (ρ * Circle.exp θ, w)) h3).trans
      (h4.trans ?_)
    show _ = (mfderivWithin (𝓡 4) (𝓡∂ 4) b (smoothBall T) ((2 - ρ) • (F (k (θ, w)) : E4)) :
      E4 →L[ℝ] E4) (radialVector F (k (θ, w)) _)
    rw [mfderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds (hball _))
      (ball_subset_smoothBall T)), radialVector_apply]
    refine congrArg (mfderiv (𝓡 4) (𝓡∂ 4) b ((2 - ρ) • (F (k (θ, w)) : E4))) ?_
    rw [← map_smul, ← map_smul]
    congr 4
    refine Prod.ext ?_ ?_
    · simp [mul_inv_cancel_left₀ hr]
    · simp only [Prod.smul_snd, axisTurn_apply, Circle.exp_neg, Circle.coe_inv_eq_conj,
        Complex.real_smul]
      have h5 : ((2 - ρ : ℝ) : ℂ) * ((2 - ρ)⁻¹ : ℝ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr, Complex.ofReal_one]
      linear_combination conj (Circle.exp θ : ℂ) * (tubeCoord v.1).2 * h5
  refine ⟨A, isTubeReading_of_preconnected (z₀ := discRim (Circle.exp 0)) ?_ (fun z => ?_)
    fun B hB => ?_, hrim⟩
  · have ho : IsOpen Lasagna.handleDomain := isOpen_ball.prod isOpen_ball
    have hs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (H j) Lasagna.handleDomain := fun q hq =>
      (H.isLocalDiffeomorphAt' j q hq).contMDiffAt.contMDiffWithinAt
    have h3 : Continuous fun p : closedBall (0 : ℂ) 1 × TubeVector =>
        (⟨((ρ : ℂ) * (p.1 : ℂ), w), chartVector ρ p.1 p.2⟩ :
          TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) := by
      refine (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).symm.continuous.comp
        (f := fun p : closedBall (0 : ℂ) 1 × TubeVector =>
          ((((ρ : ℂ) * (p.1 : ℂ), w), chartVector ρ p.1 p.2) : (ℂ × ℂ) × (ℂ × ℂ))) ?_
      simp only [chartVector_apply]
      fun_prop
    refine ((hs.continuousOn_tangentMapWithin (by simp) ho.uniqueMDiffOn).comp_continuous h3
      fun q => hdom q.1).congr fun q => ?_
    have h4 : mfderivWithin 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j) Lasagna.handleDomain (ρ * (q.1 : ℂ), w) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H j) (ρ * (q.1 : ℂ), w) :=
      mfderivWithin_of_mem_nhds (ho.mem_nhds (hdom q.1))
    have hmk : ∀ {p p' : W} (_ : p = p') {u u' : E4} (_ : u = u'),
        (⟨p, u⟩ : TangentBundle (𝓡∂ 4) W) = ⟨p', u'⟩ := by
      rintro p _ rfl u _ rfl
      rfl
    exact hmk (hD q.1).symm (congrArg (fun f : ℂ × ℂ →L[ℝ] E4 => f (chartVector ρ q.1 q.2)) h4)
  · exact ((H.isLocalDiffeomorphAt' j _ (hdom z)).mfderivToContinuousLinearEquiv
      (by simp)).bijective.comp (bijective_chartVector (zero_lt_one.trans h1).ne' h2 z)
  · let g : V₃ →L[ℝ] V₃ := (tubeCoord : E3 →L[ℝ] V₃).comp (fderiv ℝ k (0, w))
    have h3 := isTubeReading_comp ((isTubeReading_ballFrame hW hF hFo).comp (g := fun _ : Unit =>
      ⟨(2 - ρ, k (0, w)), ball_subset_smoothBall T (hball _)⟩) continuous_const)
      (P := fun _ => spaceMap g) continuous_const fun _ => hkd.trans_eq (det_spaceMap g).symm
    have h4 : b ((2 - ρ) • (F (k (0, w)) : E4)) = D (discRim (Circle.exp 0)) := by
      have h5 : ‖(ρ : ℂ) * (Circle.exp 0 : ℂ)‖ = ρ := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (zero_lt_one.trans h1).le]
      refine ((hD _).trans ((H.eq_radial' j (ρ * (Circle.exp 0 : ℂ)) w (h5.symm ▸ h1.le)
        (h5.symm ▸ h2) hw).trans ?_)).symm
      rw [h5, Complex.arg_real_mul _ (zero_lt_one.trans h1), T.apply_arg_exp, ← hkT _ _ hw]
    have e : ∀ {x y : W}, x = y → (oW.toFun x : Orientation ℝ E4 _) = oW.toFun y := by
      rintro x _ rfl
      rfl
    refine (h3.positive () B fun i => (hB i).trans ((hrim 0 _).trans ?_)).trans (e h4)
    refine congrArg (ballFrame T b F (2 - ρ, k (0, w))) (Eq.trans ?_ (spaceMap_apply g _).symm)
    simp [g]

end FurtherNotions.QuadraticCorrection

end
