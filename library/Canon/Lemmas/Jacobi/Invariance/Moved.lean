/-
The density of a moved knot in the configurations of the fixed one.
-/
import Canon.Lemmas.Jacobi.Convergence.Integrable
import Canon.Lemmas.Jacobi.Invariance.Variation
import Canon.Jacobi.KnotCompactification

/-!
# The density of a moved knot

The maps of space that follow an isotopy carry the configurations of a knot onto those of the
moved knot.  So the integrals over the latter are integrals over the fixed configurations of a
density depending smoothly on the parameter.

## Main definitions

* `Jacobi.Invariance.Variation.movedDensity`

## Main results

* `Jacobi.Invariance.Variation.setIntegral_moved`
* `Jacobi.Invariance.Variation.integrableOn_moved`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config pairForm pairForm_comp pairForm_apply configBasis velocity)

variable {Γ : CurveFamily} {u₀ : ℝ} {t s : ℕ}

namespace Variation

variable (V : Variation Γ u₀)

/-- The moved configuration. -/
def moveConfig (q : ℝ × Config t s) : Config t s := (q.2.1, fun i => V.move q.1 (q.2.2 i))

/-- The difference of the ends of an edge in the moved configuration. -/
def edgeDiff (D : Diagram (Fin t) (Fin s)) (h : HalfEdge (Fin t) (Fin s)) (q : ℝ × Config t s) :
    Space :=
  V.move q.1 (Diagram.knotPosition (Γ.curve u₀) q.2 (Diagram.vertexOf (D.pair h))) -
    V.move q.1 (Diagram.knotPosition (Γ.curve u₀) q.2 (Diagram.vertexOf h))

/-- The form of a diagram on the moved configurations, on the frame of the coordinates. -/
def movedDensity (D : Diagram (Fin t) (Fin s)) {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) (q : ℝ × Config t s) : ℝ :=
  ((2 : ℝ) ^ T.card)⁻¹ * pairForm (Convergence.pair_involutive D)
    (Convergence.mem_iff_pair_notMem hT) (fun h => V.edgeDiff D h q)
    (fun h => (fderiv ℝ (V.edgeDiff D h) q : ℝ × Config t s →ₗ[ℝ] Space))
    (fun b => ((0 : ℝ), configBasis b))

theorem contDiff_position (v : Fin t ⊕ Fin s) :
    ContDiff ℝ ∞ fun q : ℝ × Config t s => Diagram.knotPosition (Γ.curve u₀) q.2 v := by
  rcases v with v | l
  · exact (contDiff_apply ℝ Space v).comp contDiff_snd.snd
  · exact (Γ.contDiff_curve u₀).comp ((contDiff_apply ℝ ℝ l).comp contDiff_snd.fst)

theorem contDiff_edgeDiff (D : Diagram (Fin t) (Fin s)) (h : HalfEdge (Fin t) (Fin s)) :
    ContDiff ℝ ∞ (V.edgeDiff D h) :=
  (V.contDiff_move.comp (contDiff_fst.prodMk (contDiff_position _))).sub
    (V.contDiff_move.comp (contDiff_fst.prodMk (contDiff_position _)))

theorem contDiff_moveConfig : ContDiff ℝ ∞ (V.moveConfig (t := t) (s := s)) :=
  contDiff_snd.fst.prodMk (contDiff_pi.2 fun i =>
    V.contDiff_move.comp (contDiff_fst.prodMk ((contDiff_apply ℝ Space i).comp contDiff_snd.snd)))

theorem contDiff_moveConfig_apply (u : ℝ) :
    ContDiff ℝ ∞ fun c : Config t s => V.moveConfig (u, c) :=
  V.contDiff_moveConfig.comp (contDiff_const.prodMk contDiff_id)

theorem position_moveConfig (u : ℝ) (c : Config t s) (v : Fin t ⊕ Fin s) :
    Diagram.knotPosition (Γ.curve u) (V.moveConfig (u, c)) v =
      V.move u (Diagram.knotPosition (Γ.curve u₀) c v) := by
  rcases v with v | l
  · rfl
  · exact (V.move_curve u (c.1 l)).symm

theorem bijective_moveConfig {u : ℝ} (hu : u ∈ V.J) :
    Function.Bijective fun c : Config t s => V.moveConfig (u, c) :=
  ⟨fun c c' h => Prod.ext ((congrArg Prod.fst h :) : c.1 = c'.1)
      ((V.bijective hu).injective.comp_left (congrArg Prod.snd h :)),
    fun c => ⟨(c.1, fun i => ((V.bijective hu).surjective (c.2 i)).choose),
      Prod.ext rfl (funext fun i => ((V.bijective hu).surjective (c.2 i)).choose_spec)⟩⟩

theorem injective_fderiv_moveConfig {u : ℝ} (hu : u ∈ V.J) (c : Config t s) :
    Function.Injective (fderiv ℝ (fun c : Config t s => V.moveConfig (u, c)) c) := by
  have hd : HasFDerivAt (fun c : Config t s => V.moveConfig (u, c))
      ((ContinuousLinearMap.fst ℝ (Fin s → ℝ) (Fin t → Space)).prod
        (ContinuousLinearMap.pi fun i => (fderiv ℝ (V.move u) (c.2 i)).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin t => Space) i).comp
            (ContinuousLinearMap.snd ℝ (Fin s → ℝ) (Fin t → Space))))) c := by
    refine hasFDerivAt_fst.prodMk (hasFDerivAt_pi.2 fun i => ?_)
    exact (((V.contDiff_move_apply u).differentiable (by simp)) _).hasFDerivAt.comp c
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin t => Space) i).comp
        (ContinuousLinearMap.snd ℝ (Fin s → ℝ) (Fin t → Space))).hasFDerivAt
  rw [hd.fderiv]
  intro a b h
  refine Prod.ext ((congrArg Prod.fst h :) : a.1 = b.1) (funext fun i => ?_)
  exact V.fderiv_move_injective hu (c.2 i) (congrFun (congrArg Prod.snd h) i)

theorem det_moveConfig_pos {u : ℝ} (hu : u ∈ V.J) (c : Config t s) :
    0 < (fderiv ℝ (fun c : Config t s => V.moveConfig (u, c)) c).det := by
  set d : ℝ → ℝ := fun u => (fderiv ℝ (fun c : Config t s => V.moveConfig (u, c)) c).det
  have hdc : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (ContDiff.fderiv
      (f := fun (u : ℝ) (c : Config t s) => V.moveConfig (u, c)) (n := 0) (m := ∞)
      V.contDiff_moveConfig contDiff_const (by simp)).continuous
  have hne : ∀ u ∈ V.J, d u ≠ 0 := fun u hu h => by
    have hk := (LinearMap.det_eq_zero_iff_ker_ne_bot).1 h
    exact hk (LinearMap.ker_eq_bot.2 (V.injective_fderiv_moveConfig hu c))
  have h0 : d u₀ = 1 := by
    have he : (fun c : Config t s => V.moveConfig (u₀, c)) = id := funext fun c =>
      Prod.ext rfl (funext fun i => V.move_center (c.2 i))
    simp only [d, he, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
      LinearMap.det_id]
  by_contra! hle
  obtain ⟨w, hw, hw0⟩ := V.preconnected_J.intermediate_value hu V.mem_J hdc.continuousOn
    ⟨hle, h0 ▸ zero_le_one⟩
  exact hne w hw hw0

/-- The pulled-back density is the density of the moved curve times the Jacobian. -/
theorem movedDensity_eq (D : Diagram (Fin t) (Fin s)) {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) {u : ℝ} (c : Config t s) :
    V.movedDensity D hT (u, c) =
      (fderiv ℝ (fun c : Config t s => V.moveConfig (u, c)) c).det *
        D.knotConfigurationDensity T (Γ.curve u) (V.moveConfig (u, c)) := by
  rw [Convergence.density_eq_pairForm D hT, movedDensity, mul_left_comm]
  congr 1
  rw [ContinuousLinearMap.det, ← pairForm_comp, pairForm_apply, pairForm_apply]
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) (Finset.prod_congr rfl fun h _ => ?_)
  set P : Config t s → Space := fun c => Diagram.knotPosition (Γ.curve u) c
    (Diagram.vertexOf (D.pair h)) - Diagram.knotPosition (Γ.curve u) c (Diagram.vertexOf h)
  have hP : ∀ c, HasFDerivAt P (velocity (Γ.curve u) c (Diagram.vertexOf (D.pair h)) -
      velocity (Γ.curve u) c (Diagram.vertexOf h)) c := fun c =>
    (Convergence.hasFDerivAt_knotPosition (Γ.contDiff_curve u) c _).sub
      (Convergence.hasFDerivAt_knotPosition (Γ.contDiff_curve u) c _)
  have hPQ : (fun c => V.edgeDiff D h (u, c)) = fun c => P (V.moveConfig (u, c)) := by
    funext c
    simp only [P, edgeDiff, position_moveConfig]
  have hd := (hP (V.moveConfig (u, c))).comp c
    (((V.contDiff_moveConfig_apply u).differentiable (by simp)) c).hasFDerivAt
  have hd' := ((V.contDiff_edgeDiff D h).differentiable (by simp) (u, c)).hasFDerivAt.comp c
    (hasFDerivAt_prodMk_right u c)
  have huniq := hd'.unique (hd.congr_of_eventuallyEq (Eventually.of_forall fun x => by
    exact congrFun hPQ x))
  have happ : ∀ v, fderiv ℝ (V.edgeDiff D h) (u, c) ((0 : ℝ), v) =
      (velocity (Γ.curve u) (V.moveConfig (u, c)) (Diagram.vertexOf (D.pair h)) -
        velocity (Γ.curve u) (V.moveConfig (u, c)) (Diagram.vertexOf h))
          (fderiv ℝ (fun c : Config t s => V.moveConfig (u, c)) c v) := fun v => by
    have := DFunLike.congr_fun huniq v
    simpa using this
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, happ]
  rw [congrFun hPQ c]

variable {q : (Fin s → ℝ) → ℝ}

theorem moveConfig_preimage_domain {u : ℝ} (hu : u ∈ V.J) :
    (fun c : Config t s => V.moveConfig (u, c)) '' knotTupleDomain (Γ.curve u₀) =
      knotTupleDomain (Γ.curve u) := by
  have hmem : ∀ c : Config t s, c ∈ knotTupleDomain (Γ.curve u₀) ↔
      V.moveConfig (u, c) ∈ knotTupleDomain (Γ.curve u) := fun c => by
    refine and_congr Iff.rfl ?_
    rw [show Diagram.knotPosition (Γ.curve u) (V.moveConfig (u, c)) =
        V.move u ∘ Diagram.knotPosition (Γ.curve u₀) c from
      funext fun v => V.position_moveConfig u c v]
    exact ⟨fun h => (V.bijective hu).injective.comp h, fun h => h.of_comp⟩
  refine Subset.antisymm (image_subset_iff.2 fun c hc => (hmem c).1 hc) fun c hc => ?_
  obtain ⟨c₀, rfl⟩ := (V.bijective_moveConfig hu).surjective c
  exact ⟨c₀, (hmem c₀).2 hc, rfl⟩

theorem measurableSet_tupleDomain (u : ℝ) :
    MeasurableSet (knotTupleDomain (Γ.curve u) : Set (Config t s)) := by
  have h1 : MeasurableSet {c : Config t s | ∀ l, c.1 l ∈ Ico (0 : ℝ) (2 * Real.pi)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun l =>
      ((measurable_pi_apply l).comp measurable_fst) measurableSet_Ico
  have h2 : MeasurableSet
      {c : Config t s | Function.Injective (Diagram.knotPosition (Γ.curve u) c)} := by
    simp only [Function.Injective, ofPred_forall]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, imp_false]
      exact (isOpen_ne_fun (Convergence.continuous_knotPosition (Γ.contDiff_curve u) a)
        (Convergence.continuous_knotPosition (Γ.contDiff_curve u) b)).measurableSet
  exact h1.inter h2

/-- **Integrals over moved configurations.** -/
theorem setIntegral_moved (D : Diagram (Fin t) (Fin s)) {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) {u : ℝ} (hu : u ∈ V.J) :
    ∫ c in knotTupleDomain (Γ.curve u), q c.1 * D.knotConfigurationDensity T (Γ.curve u) c =
      ∫ c in knotTupleDomain (Γ.curve u₀), q c.1 * V.movedDensity D hT (u, c) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [← V.moveConfig_preimage_domain hu,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_tupleDomain u₀)
      (fun c _ => (((V.contDiff_moveConfig_apply u).differentiable (by simp)) c
        ).hasFDerivAt.hasFDerivWithinAt)
      (V.bijective_moveConfig hu).injective.injOn]
  refine setIntegral_congr_fun (measurableSet_tupleDomain u₀) fun c _ => ?_
  simp only [smul_eq_mul, V.movedDensity_eq, abs_of_pos (V.det_moveConfig_pos hu c)]
  show _ = q (V.moveConfig (u, c)).1 * _
  ring

/-- The pulled-back density is integrable. -/
theorem integrableOn_moved (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree)
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) {u : ℝ} (hu : u ∈ V.J) :
    IntegrableOn (fun c => V.movedDensity D hT (u, c)) (knotTupleDomain (Γ.curve u₀)) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h : IntegrableOn (D.knotConfigurationDensity T (Γ.curve u))
      (knotTupleDomain (Γ.curve u)) :=
    Convergence.integrableOn_density_tuples (Γ.contDiff_curve u) (Γ.periodic u) (Γ.immersion u)
      (Γ.embedded u) D hD hT
  rw [← V.moveConfig_preimage_domain hu,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (measurableSet_tupleDomain u₀)
      (fun c _ => (((V.contDiff_moveConfig_apply u).differentiable (by simp)) c
        ).hasFDerivAt.hasFDerivWithinAt)
      (V.bijective_moveConfig hu).injective.injOn] at h
  refine h.congr_fun (fun c _ => ?_) (measurableSet_tupleDomain u₀)
  simp only [smul_eq_mul, V.movedDensity_eq, abs_of_pos (V.det_moveConfig_pos hu c)]

end Variation

end Jacobi.Invariance
