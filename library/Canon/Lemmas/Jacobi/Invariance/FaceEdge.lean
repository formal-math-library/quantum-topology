/-
The directions of the edges on a face.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceSmooth

/-!
# The directions of the edges on a face

The smooth directions of the edges in a chart are at a point of a face the moved differences of
the collapsed places, and for two colliding ends of the screen, up to a positive factor that does
not depend on the parameter.

## Main results

* `Jacobi.Invariance.Face.direction_point`
* `Jacobi.Invariance.Face.formValue_rescale`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config configBasis pairForm pairForm_apply)
open Compactification (Ambient BlowupSpace)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ} {V : Variation Γ u₀}
  {D : Diagram (Fin t) (Fin s)}

namespace Face

variable (F : Face t s)

/-- Both ends of an edge collide. -/
def Inside (D : Diagram (Fin t) (Fin s)) (h : HalfEdge (Fin t) (Fin s)) : Prop :=
  Diagram.vertexOf h ∈ F.A ∧ Diagram.vertexOf (D.pair h) ∈ F.A

/-- The difference of the ends of an edge at a point of a face, not moved. -/
def restDiff (γ : ℝ → Space) (D : Diagram (Fin t) (Fin s)) (h : HalfEdge (Fin t) (Fin s))
    (c : Config t s) : Space :=
  if F.Inside D h then F.screen γ c (Diagram.vertexOf (D.pair h)) - F.screen γ c (Diagram.vertexOf h)
  else F.collapsed γ c (Diagram.vertexOf (D.pair h)) - F.collapsed γ c (Diagram.vertexOf h)

theorem contDiff_restDiff (h : HalfEdge (Fin t) (Fin s)) :
    ContDiff ℝ ∞ (F.restDiff (Γ.curve u₀) D h) := by
  by_cases hI : F.Inside D h <;> unfold restDiff <;> simp only [hI, if_true, if_false]
  · exact (F.contDiff_screen Γ u₀ _).sub (F.contDiff_screen Γ u₀ _)
  · exact (F.contDiff_collapsed Γ u₀ _).sub (F.contDiff_collapsed Γ u₀ _)

theorem restDiff_ne_zero (hD : D.IsLoopFree) {γ : ℝ → Space} {c : Config t s}
    (hc : c ∈ F.domain γ) (h : HalfEdge (Fin t) (Fin s)) : F.restDiff γ D h c ≠ 0 := by
  unfold restDiff
  split
  · rename_i hI
    exact sub_ne_zero.2 fun e => hD h (hc.1 hI.2 hI.1 e)
  · rename_i hI
    refine sub_ne_zero.2 fun e => ?_
    rcases hc.2 _ _ e with e | e
    · exact hD h e
    · exact hI ⟨e.2, e.1⟩

/-- The moved differences are smooth. -/
theorem contDiff_edgeDiff (h : HalfEdge (Fin t) (Fin s)) :
    ContDiff ℝ ∞ (F.edgeDiff V D h) := by
  have hb := (F.contDiff_basePoint Γ u₀).comp (contDiff_snd (E := ℝ) (F := Config t s) (n := ∞))
  have hc : ∀ v, ContDiff ℝ ∞ fun q : ℝ × Config t s =>
      V.move q.1 (F.collapsed (Γ.curve u₀) q.2 v) := fun v =>
    V.contDiff_move.comp (contDiff_fst.prodMk ((F.contDiff_collapsed Γ u₀ v).comp contDiff_snd))
  unfold edgeDiff
  by_cases hI : Diagram.vertexOf h ∈ F.A ∧ Diagram.vertexOf (D.pair h) ∈ F.A
  · simp only [hI, and_self, if_true]
    exact (ContDiff.fderiv (f := fun (q : ℝ × Config t s) (x : Space) => V.move q.1 x)
      (n := ∞) (m := ∞) (V.contDiff_move.comp (contDiff_fst.fst.prodMk contDiff_snd)) hb
        (by simp)).clm_apply
      (((F.contDiff_screen Γ u₀ _).comp contDiff_snd).sub
        ((F.contDiff_screen Γ u₀ _).comp contDiff_snd))
  · simp only [if_neg hI]
    exact (hc _).sub (hc _)

/-- A colliding vertex leaves the place of the collision with the velocity of the screen. -/
theorem hasDerivAt_position {c : Config t s} {v : Fin t ⊕ Fin s} (hv : v ∈ F.A) :
    HasDerivAt (fun r => Diagram.knotPosition (Γ.curve u₀) (F.config (Γ.curve u₀) r c) v)
      (F.screen (Γ.curve u₀) c v) 0 := by
  have he : (fun r : ℝ => Diagram.knotPosition (Γ.curve u₀) (F.config (Γ.curve u₀) r c) v) =
      fun r => F.basePoint (Γ.curve u₀) c + r • F.quotient Γ u₀ (r, c) v :=
    funext fun r => by rw [F.smul_quotient Γ u₀ r c hv, add_sub_cancel]
  rw [he]
  have hq : DifferentiableAt ℝ (fun r : ℝ => F.quotient Γ u₀ (r, c) v) 0 :=
    (((F.contDiff_quotient Γ u₀ v).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (n := ∞) (by simp)) 0
  simpa [F.quotient_zero] using (((hasDerivAt_id (0 : ℝ)).smul hq.hasDerivAt).const_add
    (F.basePoint (Γ.curve u₀) c))

/-- **The direction of an edge at a point of a face.** -/
theorem direction_point (hD : D.IsLoopFree) (K : EdgeChart V D) {c : Config t s}
    (hc : c ∈ F.domain (Γ.curve u₀)) (hO : F.point Γ u₀ (0, c) ∈ K.W) {u : ℝ} (hu : u ∈ V.J)
    (h : HalfEdge (Fin t) (Fin s)) :
    K.G h (u, F.point Γ u₀ (0, c)) =
      ‖F.restDiff (Γ.curve u₀) D h c‖⁻¹ • F.edgeDiff V D h (u, c) := by
  set γ := Γ.curve u₀
  have hmem := F.mem_regular Γ u₀ hc
  have hP : ContinuousAt (fun r : ℝ => F.point Γ u₀ (r, c)) 0 :=
    ContinuousAt.comp (g := F.point Γ u₀) (f := fun r : ℝ => (r, c))
      ((F.contDiffOn_point Γ u₀).continuousOn.continuousAt
        ((F.isOpen_regular Γ u₀).mem_nhds hmem))
      (continuous_id.prodMk continuous_const).continuousAt
  have hG : ContinuousAt (fun r : ℝ => K.G h (u, F.point Γ u₀ (r, c))) 0 :=
    ((K.contDiffOn_G h).continuousOn.continuousAt
      ((V.isOpen_J.prod K.isOpen_W).mem_nhds ⟨hu, hO⟩)).comp
        (f := fun r : ℝ => (u, F.point Γ u₀ (r, c))) (continuousAt_const.prodMk hP)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), K.G h (u, F.point Γ u₀ (r, c)) =
      ‖Diagram.knotPosition γ (F.config γ r c) (Diagram.vertexOf (D.pair h)) -
        Diagram.knotPosition γ (F.config γ r c) (Diagram.vertexOf h)‖⁻¹ •
          V.edgeDiff D h (u, F.config γ r c) := by
    filter_upwards [F.eventually_regular Γ u₀ hc,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (hP.preimage_mem_nhds (K.isOpen_W.mem_nhds hO))] with r hr hW
    obtain ⟨hinj, he⟩ := F.point_eq_blow Γ u₀ hr.2 hr.1
    have hW' : blow Γ u₀ (F.config γ r c) ∈ K.W := by rw [← he]; exact hW
    rw [← K.G_value h u _ hinj hW']
    exact congrArg (fun z => K.G h (u, z)) he
  refine tendsto_nhds_unique ((hG.tendsto.mono_left nhdsWithin_le_nhds).congr' hev) ?_
  have hpos : ∀ v, Continuous fun r : ℝ => Diagram.knotPosition γ (F.config γ r c) v := fun v =>
    ((contDiff_position Γ u₀ v).comp (F.contDiff_config Γ u₀)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hne := F.restDiff_ne_zero hD hc h
  unfold restDiff Inside at hne ⊢
  unfold edgeDiff Variation.edgeDiff
  by_cases hI : Diagram.vertexOf h ∈ F.A ∧ Diagram.vertexOf (D.pair h) ∈ F.A
  · simp only [if_pos hI] at hne ⊢
    have hplain := (F.hasDerivAt_position (Γ := Γ) (u₀ := u₀) (c := c) hI.2).sub
      (F.hasDerivAt_position (Γ := Γ) (u₀ := u₀) (c := c) hI.1)
    have hm : ∀ v ∈ F.A, HasDerivAt
        (fun r : ℝ => V.move u (Diagram.knotPosition γ (F.config γ r c) v))
        (fderiv ℝ (V.move u) (F.basePoint γ c) (F.screen γ c v)) 0 := fun v hv => by
      refine (((V.contDiff_move_apply u).differentiable (by simp))
        (F.basePoint γ c)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
          (F.hasDerivAt_position hv) ?_
      simp [γ, F.position_config_zero, collapsed, hv]
    have hmoved := (hm _ hI.2).sub (hm _ hI.1)
    rw [← map_sub] at hmoved
    have h1 := hasDerivAt_iff_tendsto_slope.1 hplain
    have h2 := hasDerivAt_iff_tendsto_slope.1 hmoved
    have h0 : ∀ v ∈ F.A, Diagram.knotPosition γ (F.config γ 0 c) v = F.basePoint γ c :=
      fun v hv => by simp [γ, F.position_config_zero, collapsed, hv]
    refine (((h1.norm.inv₀ (norm_ne_zero_iff.2 hne)).smul h2).mono_left
      (nhdsWithin_mono 0 fun r (hr : 0 < r) => hr.ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [slope_def_module, Pi.sub_apply, sub_zero, h0 _ hI.1, h0 _ hI.2, sub_self,
      norm_smul, norm_inv, Real.norm_of_nonneg hr.le, mul_inv, inv_inv, smul_smul]
    congr 1
    rw [mul_comm r, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    simp [γ, F.position_config_zero, collapsed, hI.1, hI.2]
  · simp only [if_neg hI] at hne ⊢
    have hcont : ContinuousAt (fun r : ℝ =>
        ‖Diagram.knotPosition γ (F.config γ r c) (Diagram.vertexOf (D.pair h)) -
          Diagram.knotPosition γ (F.config γ r c) (Diagram.vertexOf h)‖⁻¹ •
        (V.move u (Diagram.knotPosition γ (F.config γ r c) (Diagram.vertexOf (D.pair h))) -
          V.move u (Diagram.knotPosition γ (F.config γ r c) (Diagram.vertexOf h)))) 0 := by
      refine ((((hpos _).sub (hpos _)).norm.continuousAt).inv₀ ?_).smul
        (((V.contDiff_move_apply u).continuous.comp (hpos _)).sub
          ((V.contDiff_move_apply u).continuous.comp (hpos _))).continuousAt
      simpa [γ, F.position_config_zero] using hne
    simpa [γ, F.position_config_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Rescaled differences have the same product of forms. -/
theorem formValue_rescale (hD : D.IsLoopFree) {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) {u : ℝ} {c : Config t s} (hc : c ∈ F.domain (Γ.curve u₀))
    (w : HalfEdge (Fin t) (Fin s) → ℝ × Config t s) :
    formValue D hT (fun h => ‖F.restDiff (Γ.curve u₀) D h c‖⁻¹ • F.edgeDiff V D h (u, c))
        (fun h => (fderiv ℝ (fun q : ℝ × Config t s => ‖F.restDiff (Γ.curve u₀) D h q.2‖⁻¹ •
          F.edgeDiff V D h q) (u, c) : ℝ × Config t s →ₗ[ℝ] Space)) w =
      formValue D hT (fun h => F.edgeDiff V D h (u, c))
        (fun h => (fderiv ℝ (F.edgeDiff V D h) (u, c) : ℝ × Config t s →ₗ[ℝ] Space)) w := by
  simp only [formValue, pairForm_apply, ContinuousLinearMap.coe_coe]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
    (Finset.prod_congr rfl fun h _ => ?_))
  have hne := F.restDiff_ne_zero hD hc h
  have hn : DifferentiableAt ℝ
      (fun q : ℝ × Config t s => ‖F.restDiff (Γ.curve u₀) D h q.2‖⁻¹) (u, c) :=
    ((((F.contDiff_restDiff h).comp contDiff_snd).differentiable (n := ∞) (by simp) (u, c)).norm ℝ
      hne).inv (norm_ne_zero_iff.2 hne)
  have hP : DifferentiableAt ℝ (F.edgeDiff V D h) (u, c) :=
    (F.contDiff_edgeDiff h).differentiable (n := ∞) (by simp) _
  rw [fderiv_fun_smul hn hP]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
  exact Convergence.solidAngleForm_rescale (inv_pos.2 (norm_pos_iff.2 hne)) _ _ _ _ _

end Face

end Jacobi.Invariance
