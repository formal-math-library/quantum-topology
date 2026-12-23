import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FlowPoints
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Slide

/-!
# The frames along a flow towards the vertex

A family of manifolds with walls over the cube that is a product over the stratum has a map to its
fibre over the vertex: the flow up to the time `log 2`, and then the map of the product structure.
The derivative of this map is a matrix in terms of the solid framings, and has a homotopy to the
identity: back along the flow, and along the product structure.

## Main results

* `HigherFusion.FramedFamily.exists_isoFrame`: this homotopy.
-/

open Set SmoothFlow
open scoped Matrix

noncomputable section

namespace HigherFusion.FramedFamily

open ParameterSpace (cube)

variable {P : ParameterSpace} {j : ℕ} {W : FramedFamily (P.prod (cube j))}
  {O : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ))}
  {X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)}
  {τ σ : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ}

variable [FiniteDimensional ℝ P.Vec]

/-- The derivatives of the flow in terms of the solid framing, from the time `0` to `log 2`. -/
theorem IsFlowField.exists_flowFrame (h : W.IsFlowField O X) (hW : W.IsManifold (overCube P j)) :
    ∃ M : (P.prod (cube j)).Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ,
      ContinuousOn (fun z : (P.prod (cube j)).Points W.dim × unitInterval => M z.1 z.2)
          (W.space ×ˢ univ) ∧
        ∀ w ∈ W.space, M w 0 = 1 ∧ (∀ t, 0 < (M w t).det) ∧ ∀ v ∈ W.tangent w,
          M w 1 *ᵥ (W.frame w *ᵥ v) =
            W.frame (W.flowEnd O X w) *ᵥ W.flowDeriv O X (Real.log 2) w v := by
  have h1 (t : unitInterval) : (0 : ℝ) ≤ t * Real.log 2 :=
    mul_nonneg t.2.1 (Real.log_nonneg one_le_two)
  have h2 : ContinuousOn (fun z : (P.prod (cube j)).Points W.dim × unitInterval =>
      ((z.2 : ℝ) * Real.log 2, z.1)) (W.space ×ˢ univ) := by fun_prop
  have h3 : MapsTo (fun z : (P.prod (cube j)).Points W.dim × unitInterval =>
      ((z.2 : ℝ) * Real.log 2, z.1)) (W.space ×ˢ univ) (Ici 0 ×ˢ W.space) :=
    fun z hz => ⟨h1 z.2, hz.1⟩
  obtain ⟨M, hM, -, hM'⟩ := hW.exists_pathMatrix subset_rfl
    (y := fun z => W.flowAt O X (z.2 * Real.log 2) z.1)
    (L := fun z => W.flowDeriv O X (z.2 * Real.log 2) z.1)
    (h.continuousOn_flowAt.comp h2 h3) (fun z hz => (h.flowAt_mem hW hz.1 (h1 z.2)).1)
    (((h.continuousOn_flowDeriv.comp h2 h3).comp continuousOn_fst fun z hz => hz.1).clm_apply
      continuousOn_snd)
    (fun w hw t v hv => h.flowDeriv_mem_tangent hW hw (h1 t) hv)
    (fun w hw t => (h.injective_flowDeriv hw (h1 t)).injOn) fun w hw => by
      rw [Icc.coe_zero, zero_mul]
      refine ⟨h.flowAt_zero hw, fun v hv => ?_⟩
      exact (h.hasFDerivAt_flowAt hw le_rfl).hasFDerivWithinAt.unique_on
        ((hasFDerivWithinAt_id (𝕜 := ℝ) w.1 {y | (y, w.2) ∈ W.space}).congr
          (fun y hy => congrArg Prod.fst (h.flowAt_zero hy)) (congrArg Prod.fst (h.flowAt_zero hw)))
            hv
  refine ⟨M, hM, fun w hw => ⟨(hM' w hw).1, fun t => ((hM' w hw).2 t).1, fun v hv => ?_⟩⟩
  have h4 := (((hM' w hw).2 1).2 v hv).1
  rw [Icc.coe_one, one_mul] at h4
  exact h4

/-- **The frames of the map to the fibre over the vertex.**  The derivatives of this map are
matrices in terms of the solid framing, and have a homotopy to the identity. -/
theorem exists_isoFrame (hW : W.IsManifold (overCube P j)) (h : W.IsProduct τ σ)
    (hX : W.IsFlowField O X) :
    ∃ F : (P.prod (cube j)).Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ,
      ContinuousOn (fun z : (P.prod (cube j)).Points W.dim × unitInterval => F z.1 z.2)
          (W.space ×ˢ univ) ∧
        (∀ w ∈ W.space, ∀ t, 0 < (F w t).det) ∧ (∀ w ∈ W.space, F w 1 = 1) ∧
          ∀ w ∈ W.space, ∃ L : (Fin W.dim → ℝ) →L[ℝ] (Fin W.dim → ℝ),
            HasFDerivWithinAt (fun y => τ (W.flowEnd O X (y, w.2))) L {y | (y, w.2) ∈ W.space}
                w.1 ∧
              ∀ v ∈ W.tangent w, W.frame (τ (W.flowEnd O X w), w.2.1, 1) *ᵥ L v =
                F w 0 *ᵥ (W.frame w *ᵥ v) := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨M, hM, hM'⟩ := hX.exists_flowFrame hW
  obtain ⟨N, hN, hN'⟩ := h.exists_slideFrame hW
  have he (w) (hw : w ∈ W.space) : W.flowEnd O X w ∈ W.space ∧ (W.flowEnd O X w).2 = halfway w.2 ∧
      (W.flowEnd O X w).2 ∈ overStratum P j := by
    obtain ⟨-, -, -, -, h1, h2, -⟩ := hX.flowEnd_mem (fun _ => hW.mem_base) hw
    exact ⟨h1, h2, h2 ▸ halfway_mem (hW.mem_base hw)⟩
  refine ⟨fun w t => N (W.flowEnd O X w) t * M w (unitInterval.symm t), ?_, fun w hw t => ?_,
    fun w hw => ?_, fun w hw => ?_⟩
  · have h1 : ContinuousOn (fun z : (P.prod (cube j)).Points W.dim × unitInterval =>
        (W.flowEnd O X z.1, z.2)) (W.space ×ˢ univ) :=
      (hX.continuousOn_flowAt.comp (f := fun z : (P.prod (cube j)).Points W.dim × unitInterval =>
        (Real.log 2, z.1)) (by fun_prop) fun z hz => ⟨hl, hz.1⟩).prodMk continuousOn_snd
    have h2 : ContinuousOn (fun z : (P.prod (cube j)).Points W.dim × unitInterval =>
        (z.1, unitInterval.symm z.2)) (W.space ×ˢ univ) := by fun_prop
    exact (hN.comp h1 fun z hz => ⟨⟨(he z.1 hz.1).1, (he z.1 hz.1).2.2⟩, trivial⟩).mul
      (hM.comp h2 fun z hz => ⟨hz.1, trivial⟩)
  · rw [Matrix.det_mul]
    exact mul_pos ((hN' _ (he w hw).1 (he w hw).2.2).1 t) ((hM' w hw).2.1 _)
  · change N _ 1 * M w (unitInterval.symm 1) = 1
    rw [unitInterval.symm_one, (hM' w hw).1, (hN' _ (he w hw).1 (he w hw).2.2).2.1, one_mul]
  · obtain ⟨L, hL, hLN⟩ := (hN' _ (he w hw).1 (he w hw).2.2).2.2
    refine ⟨L ∘L W.flowDeriv O X (Real.log 2) w, ?_, fun v hv => ?_⟩
    · have h1 : MapsTo (fun y => (W.flowEnd O X (y, w.2)).1) {y | (y, w.2) ∈ W.space}
          {y | (y, (W.flowEnd O X w).2) ∈ W.space} := fun y hy => by
        change ((W.flowEnd O X (y, w.2)).1, (W.flowEnd O X w).2) ∈ W.space
        rw [(he w hw).2.1, ← (he (y, w.2) hy).2.1]
        exact (he (y, w.2) hy).1
      refine (hL.comp w.1 (hX.hasFDerivAt_flowAt hw hl).hasFDerivWithinAt h1).congr
        (fun y hy => ?_) rfl
      exact congrArg τ (Prod.ext rfl ((he (y, w.2) hy).2.1.trans (he w hw).2.1.symm))
    · have h1 := hLN _ (hX.flowDeriv_mem_tangent hW hw hl hv)
      rw [(hM' w hw).2.2 v hv |>.symm, Matrix.mulVec_mulVec, (he w hw).2.1] at h1
      change _ = (N _ 0 * M w (unitInterval.symm 0)) *ᵥ _
      rw [unitInterval.symm_zero]
      exact h1

end HigherFusion.FramedFamily

end
