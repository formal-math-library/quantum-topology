/-
The extended Hessians along a family of frames, on the fields of one frame, vary continuously.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameTransport
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FirstOrderFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.JetFrameChange
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# The variation of the frame

For a smooth family of frames, over a normed space of parameters, the extended Hessians of the
trivial connection, read on the fields of one frame through the root of the ratio of the volumes,
form a family of first order operators with coefficients smooth in parameter and point.  So near
each parameter they differ from the one at it by little from each order of jets to the one below,
and, by Gårding's inequality, by little relative
to it: the input of the windows for a path of symmetric operators.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_frameHessian_eq`: the coefficients.
* `FarTopology.InstantonClosed.Cylinder.eventually_jetNorm_frameHessian_sub_le`: continuity in
  every order.
* `FarTopology.InstantonClosed.Cylinder.exists_jetNorm_succ_le_frameHessian`: the elliptic estimate.
* `FarTopology.InstantonClosed.Cylinder.eventually_norm_frameHessian_sub_le`: relative continuity.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable (F : P → OrientedFrame o)
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun q : P × M => e.transition (F q.1) q.2 a b)

include hF

/-- The extended Hessians of the path on a constant pair form a smooth family. -/
theorem isSmoothFamily_pairVec_extendedHessian_const (γ : ℍ[ℝ]) (β : Fin 3 → ℍ[ℝ]) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) ∞
      fun q : P × M => pairVec (extendedHessian (F q.1) 0 (fun _ => γ, fun a _ => β a)) q.2 := by
  have hc := SeibergWitten.contMDiff_structureFunction_family e.isFrame
    (fun t => (F t).isFrame) hF
  have h1 : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun q : P × M => (extendedHessian (F q.1) 0 (fun _ => γ, fun a _ => β a)).1 q.2 := by
    simp only [extendedHessian, covAdjoint, OrientedFrame.deriv,
      Manifold.frameDeriv_fun_const, zero_add, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero,
      sub_self, add_zero, Manifold.frameDivergence]
    refine ContMDiff.neg (contMDiff_finsetSum fun a _ => ?_)
    exact (contMDiff_finsetSum fun j _ => hc j a j).smul contMDiff_const
  have h2 : ∀ a, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : P × M =>
      (extendedHessian (F q.1) 0 (fun _ => γ, fun a _ => β a)).2 a q.2 := fun a => by
    simp only [extendedHessian, covDeriv, starCovCurl, OrientedFrame.deriv,
      Manifold.frameDeriv_fun_const, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, add_zero,
      sub_zero, sub_self, zero_sub, zero_add]
    exact ContMDiff.neg (contMDiff_finsetSum fun k _ =>
      (hc (a + 1) (a + 2) k).smul contMDiff_const)
  refine (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 4 => ℍ[ℝ])).symm.toContinuousLinearMap.contMDiff.comp
    (contMDiff_pi_space.2 fun k => ?_)
  fin_cases k
  · exact h1
  · exact h2 0
  · exact h2 1
  · exact h2 2

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- **The coefficients**: smooth in parameter and point. -/
theorem exists_frameHessian_eq :
    ∃ (Z : Fin 3 → P → M → imaginaryValues →L[ℝ] imaginaryValues)
      (W : P → M → imaginaryValues →L[ℝ] imaginaryValues),
      (∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
          fun q : P × M => Z i q.1 q.2) ∧
      (ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
          fun q : P × M => W q.1 q.2) ∧
      ∀ t (v : PairFields e), ⇑(frameHessian e (F t) v) =
        fun x => (∑ i, Z i t x (Manifold.frameDeriv e.toFun i (⇑v) x)) + W t x (v x) := by
  choose Y _ hD using fun t =>
    exists_extendedHessianEnd_eq_systemApply (e := F t) (isConnection_trivial (M := M))
  have hY : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun q : P × M => Y q.1 q.2 := Manifold.contMDiff_clm_of_apply fun v => by
    refine (imaginaryValues.orthogonalProjectionOnto.contMDiff.comp
      (isSmoothFamily_pairVec_extendedHessian_const F hF (v.1 0) fun a => v.1 a.succ)).congr
      fun p => ?_
    set w : PairFields (F p.1) := FrameFields.mk (F p.1).isFrame (fun _ => v) contMDiff_const
    have h := congrFun (hD p.1 w) p.2
    simp only [systemApply, show ⇑w = fun _ => v from rfl, Manifold.frameDeriv_fun_const,
      map_zero, Finset.sum_const_zero, zero_add] at h
    have hval : pairVec (extendedHessian (F p.1) 0 (fun _ => v.1 0, fun a _ => v.1 a.succ)) p.2 =
        (Y p.1 p.2 v).1 := by
      rw [← h, ← pairVec_toPair, toPair_extendedHessianEnd]
      rfl
    simp only [Function.comp_apply, hval]
    exact (imaginaryValues.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
  set c : P → M → ℝ := fun t x => frameScale e.isFrame (F t).toFun x
  have hc : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : P × M => c q.1 q.2 := by
    have hdet : ∀ t x, c t x = √((e.transition (F t) x).det) := fun t x => by
      simp only [c, frameScale, Manifold.frameRatio, ← transition_eq_frameMatrix,
        abs_of_pos (det_transition_pos e (F t) x), Real.sqrt_inv, inv_inv]
    have hd : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : P × M => (e.transition (F q.1) q.2).det := by
      simp only [Matrix.det_fin_three]
      exact ((((((hF 0 0).mul (hF 1 1)).mul (hF 2 2)).sub
        (((hF 0 0).mul (hF 1 2)).mul (hF 2 1))).sub
        (((hF 0 1).mul (hF 1 0)).mul (hF 2 2))).add (((hF 0 1).mul (hF 1 2)).mul (hF 2 0))).add
          (((hF 0 2).mul (hF 1 0)).mul (hF 2 1)) |>.sub (((hF 0 2).mul (hF 1 1)).mul (hF 2 0))
    have hsqrt : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ) ∞
        fun q : P × M => √((e.transition (F q.1) q.2).det) := fun p =>
      (Real.contDiffAt_sqrt (det_transition_pos e (F p.1) p.2).ne').comp_contMDiffAt
        (f := fun q : P × M => (e.transition (F q.1) q.2).det) (hd p)
    exact hsqrt.congr fun q => hdet q.1 q.2
  have hct : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (c t) := fun t =>
    (hc.comp ((contMDiff_const (c := t)).prodMk contMDiff_id) :)
  have hdc : ∀ b, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ) ∞ fun q : P × M =>
      Manifold.frameDeriv e.toFun b (c q.1) q.2 := fun b =>
    SeibergWitten.contMDiff_frameDeriv_family (F := c) e.isFrame b hc
  have hci : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ) ∞ fun q : P × M => (c q.1 q.2)⁻¹ :=
    hc.inv₀ fun p => (frameScale_pos e.isFrame (F p.1).isFrame p.2).ne'
  have hZ : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun q : P × M =>
      ∑ a, e.transition (F q.1) q.2 a i • imaginarySymbol a := fun i =>
    contMDiff_finsetSum fun a _ => (hF a i).smul contMDiff_const
  have hW : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun q : P × M => Y q.1 q.2 +
      ∑ a, ((c q.1 q.2)⁻¹ * ∑ b, e.transition (F q.1) q.2 a b *
        Manifold.frameDeriv e.toFun b (c q.1) q.2) • imaginarySymbol a :=
    hY.add (contMDiff_finsetSum fun a _ =>
      (hci.mul (contMDiff_finsetSum fun b _ => (hF a b).mul (hdc b))).smul contMDiff_const)
  refine ⟨fun i t x => ∑ a, e.transition (F t) x a i • imaginarySymbol a,
    fun t x => Y t x + ∑ a, ((c t x)⁻¹ * ∑ b, e.transition (F t) x a b *
      Manifold.frameDeriv e.toFun b (c t) x) • imaginarySymbol a, hZ, hW,
    fun t v => funext fun x => ?_⟩
  have hcp : 0 < c t x := frameScale_pos e.isFrame (F t).isFrame x
  set w := (frameFields e (F t)).symm v
  have hw : ⇑w = fun y => c t y • v y := funext fun y => by
    simp [w, rootDensity, c]
  have hd : ∀ a, Manifold.frameDeriv (F t).toFun a (⇑w) x =
      (∑ b, e.transition (F t) x a b * Manifold.frameDeriv e.toFun b (c t) x) • v x +
        c t x • ∑ b, e.transition (F t) x a b • Manifold.frameDeriv e.toFun b (⇑v) x := fun a => by
    have hs : ∀ b, Manifold.frameDeriv e.toFun b (fun y => c t y • v y) x =
        Manifold.frameDeriv e.toFun b (c t) x • v x +
          c t x • Manifold.frameDeriv e.toFun b (⇑v) x := fun b =>
      Manifold.frameDeriv_fun_bilin e.toFun b (ContinuousLinearMap.lsmul ℝ ℝ)
        ((hct t).mdifferentiableAt (by simp))
        (v.contMDiff.mdifferentiableAt (by simp))
    rw [hw, Manifold.frameDeriv_eq_sum_frameMatrix_smul e.isFrame (F t).toFun a, Finset.sum_smul,
      Finset.smul_sum, ← Finset.sum_add_distrib, transition_eq_frameMatrix]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hs, smul_add, smul_smul, smul_comm]
  rw [frameHessian_apply, frameFields_apply, hD t w]
  simp only [systemApply, hd]
  simp only [hw, rootDensity, show frameScale e.isFrame (F t).toFun x = c t x from rfl, map_add,
    map_smul, map_sum, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_add,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i a =>
    e.transition (F t) x a i • imaginarySymbol a (Manifold.frameDeriv e.toFun i (⇑v) x))]
  simp only [inv_mul_cancel₀ hcp.ne', inv_mul_cancel_left₀ hcp.ne', one_smul]
  abel

omit hF in
/-- **Continuity in every order.**  A family of first order operators with coefficients smooth in
parameter and point differs near each parameter from the one of that parameter by little from each
order of jets to the one below. -/
theorem eventually_jetNorm_sub_le_of_coefficients {K : P → End ℝ (PairFields e)}
    {Z : Fin 3 → P → M → imaginaryValues →L[ℝ] imaginaryValues}
    {W : P → M → imaginaryValues →L[ℝ] imaginaryValues}
    (hZ : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
        fun q : P × M => Z i q.1 q.2)
    (hW : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
        fun q : P × M => W q.1 q.2)
    (hK : ∀ t (v : PairFields e), ⇑(K t v) =
      fun x => (∑ i, Z i t x (Manifold.frameDeriv e.toFun i (⇑v) x)) + W t x (v x))
    (n : ℕ) (s : P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ v : PairFields e,
      jetNorm e.toFun n ⇑(K t v - K s v) ≤ ε * jetNorm e.toFun (n + 1) ⇑v := by
  have key : ∀ {X : P → M → imaginaryValues →L[ℝ] imaginaryValues},
      (ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
          fun q : P × M => X q.1 q.2) →
      (∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ fun x => X t x - X s x) ∧
      ∀ w : List (Fin 3), ContMDiff (𝓘(ℝ, P).prod (𝓡 3))
        𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
          fun q : P × M =>
        (w.foldr (Manifold.frameDeriv e.toFun) fun x => X q.1 x - X s x) q.2 := by
    intro X hX
    have hs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ (X t) := fun t =>
      hX.comp (contMDiff_const.prodMk contMDiff_id)
    refine ⟨fun t => (hs t).sub (hs s), fun w => ?_⟩
    induction w with
    | nil => exact hX.sub ((hs s).comp contMDiff_snd)
    | cons a w ih =>
      exact SeibergWitten.contMDiff_frameDeriv_family e.isFrame a
        (F := fun t => w.foldr (Manifold.frameDeriv e.toFun) fun x => X t x - X s x) ih
  filter_upwards [eventually_jetNorm_firstOrder_le e.isFrame (n := n) (t₀ := s)
    (Z := fun i t x => Z i t x - Z i s x) (fun i => (key (hZ i)).1)
    (fun i w _ => ((key (hZ i)).2 w).continuous) (fun _ _ => sub_self _)
    (W := fun t x => W t x - W s x) (key hW).1
    (fun w _ => ((key hW).2 w).continuous) (fun _ => sub_self _) hε] with t ht v
  refine (le_of_eq (congrArg _ (funext fun x => ?_))).trans (ht (⇑v) v.contMDiff)
  simp only [FrameFields.coe_sub, hK, Pi.sub_apply, _root_.sub_apply, Finset.sum_sub_distrib]
  abel

/-- Near each parameter the operators of the family differ from the one of that parameter by little
from each order of jets to the one below. -/
theorem eventually_jetNorm_frameHessian_sub_le (n : ℕ) (s : P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ v : PairFields e,
      jetNorm e.toFun n ⇑(frameHessian e (F t) v - frameHessian e (F s) v) ≤
        ε * jetNorm e.toFun (n + 1) ⇑v := by
  obtain ⟨Z, W, hZ, hW, hH⟩ := exists_frameHessian_eq F hF
  exact eventually_jetNorm_sub_le_of_coefficients hZ hW hH n s hε

variable [T2Space M]

omit hF in
/-- **The elliptic estimate** for the extended Hessian of a frame on the fields of another. -/
theorem exists_jetNorm_succ_le_frameHessian (e f : OrientedFrame o) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PairFields e, jetNorm e.toFun (m + 1) ⇑v ≤
      C * (jetNorm e.toFun m ⇑(frameHessian e f v) + jetNorm e.toFun m ⇑v) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := f)
    (isConnection_trivial (M := M))
  obtain ⟨G, hG, hgard⟩ := jetNorm_succ_le_of_diracType f.isFrame inner_imaginarySymbol
    imaginarySymbol_clifford hY m
  obtain ⟨A, hA, hfe⟩ := exists_jetNorm_le_of_frames (V := imaginaryValues) f.isFrame
    e.isFrame (m + 1)
  obtain ⟨B, hB, hef⟩ := exists_jetNorm_le_of_frames (V := imaginaryValues) e.isFrame
    f.isFrame m
  have hr := contMDiff_rootDensity e f
  obtain ⟨R, hR, hup⟩ := exists_jetNorm_clm_le f.isFrame (m + 1)
    (Z := fun x => rootDensity e f x • ContinuousLinearMap.id ℝ imaginaryValues)
    (hr.smul contMDiff_const)
  obtain ⟨R', hR', hdown⟩ := exists_jetNorm_clm_le e.isFrame m
    (Z := fun x => (rootDensity e f x)⁻¹ • ContinuousLinearMap.id ℝ imaginaryValues)
    ((hr.inv₀ fun x => (rootDensity_pos e f x).ne').smul contMDiff_const)
  refine ⟨A * (R * (G * (B * R'))), by positivity, fun v => ?_⟩
  set w := (frameFields e f).symm v
  have hv : ⇑v = fun x => (rootDensity e f x • ContinuousLinearMap.id ℝ imaginaryValues) (w x) :=
    funext fun x => by simp [w, (rootDensity_pos e f x).ne']
  have hinv : ∀ z : PairFields e, jetNorm f.toFun m ⇑((frameFields e f).symm z) ≤
      B * R' * jetNorm e.toFun m ⇑z := fun z => by
    refine (hef _ ((frameFields e f).symm z).contMDiff).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((le_of_eq (congrArg _ (funext fun x => ?_))).trans
      (hdown (⇑z) z.contMDiff)) hB
    simp
  have hHw : extendedHessianEnd isConnection_trivial w = (frameFields e f).symm
      (frameHessian e f v) := by
    simp [frameHessian_apply, w]
  calc jetNorm e.toFun (m + 1) ⇑v ≤ A * jetNorm f.toFun (m + 1) ⇑v := hfe _ v.contMDiff
    _ ≤ A * (R * jetNorm f.toFun (m + 1) ⇑w) := by
      refine mul_le_mul_of_nonneg_left ?_ hA
      rw [hv]
      exact hup _ w.contMDiff
    _ ≤ A * (R * (G * (jetNorm f.toFun m ⇑(extendedHessianEnd isConnection_trivial w) +
          jetNorm f.toFun m ⇑w))) := by
      rw [hD w]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hgard _ w.contMDiff) hR) hA
    _ ≤ A * (R * (G * (B * R' * (jetNorm e.toFun m ⇑(frameHessian e f v) +
          jetNorm e.toFun m ⇑v)))) := by
      rw [hHw, mul_add (B * R')]
      gcongr
      exacts [hinv _, hinv v]
    _ = _ := by ring

/-- **Relative continuity.**  Near each parameter the difference from the operator there is small
relative to it. -/
theorem eventually_norm_frameHessian_sub_le (s : P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ v : PairFields e, ‖frameHessian e (F t) v - frameHessian e (F s) v‖ ≤
      ε * (‖frameHessian e (F s) v‖ + ‖v‖) := by
  obtain ⟨C, hC, hle⟩ := exists_jetNorm_succ_le_frameHessian e (F s) 0
  filter_upwards [eventually_jetNorm_frameHessian_sub_le F hF 0 s
    (ε := ε / (C + 1)) (by positivity)] with t ht v
  have hε' : 0 ≤ ε / (C + 1) := by positivity
  refine ((FrameFields.norm_eq _).le.trans (ht v)).trans
    ((mul_le_mul_of_nonneg_left (hle v) hε').trans ?_)
  simp only [show ∀ w : M → imaginaryValues, jetNorm e.toFun 0 w = meanNorm e.toFun w
    from fun _ => rfl, ← FrameFields.norm_eq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end FarTopology.InstantonClosed.Cylinder
