import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FlowField

/-!
# The points of a family along a flow towards the vertex

The flow of a flow field maps the members of a family of manifolds with walls over the cube into
other members.  Its derivatives there are injective, and continuous in all variables.

## Main definitions

* `HigherFusion.FramedFamily.flowAt W O X t`: the flow for the time `t`.
* `HigherFusion.FramedFamily.flowDeriv W O X t`: its derivative on the members of the family.

## Main results

* `HigherFusion.FramedFamily.IsFlowField.hasFDerivAt_flowAt`: `flowDeriv` is the derivative.
* `HigherFusion.FramedFamily.IsFlowField.flowDeriv_mem_tangent`: it maps tangent spaces to tangent
  spaces.
-/

open Set Filter Topology SmoothFlow
open scoped ContDiff

noncomputable section

namespace HigherFusion.FramedFamily

open ParameterSpace (cube continuous_toVec continuous_ofVec)

variable {P : ParameterSpace} {j : ℕ} {W : FramedFamily (P.prod (cube j))}
  {O : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ))}
  {X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)}
  {w : (P.prod (cube j)).Points W.dim} {t : ℝ}

/-- The flow for the time `t`. -/
def flowAt (W : FramedFamily (P.prod (cube j))) (O : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)))
    (X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)) (t : ℝ)
    (w : (P.prod (cube j)).Points W.dim) : (P.prod (cube j)).Points W.dim :=
  (P.prod (cube j)).ofVec (flow O X t ((P.prod (cube j)).toVec w))

/-- The derivative of the flow for the time `t` on the members of the family. -/
def flowDeriv (W : FramedFamily (P.prod (cube j)))
    (O : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)))
    (X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)) (t : ℝ)
    (w : (P.prod (cube j)).Points W.dim) : (Fin W.dim → ℝ) →L[ℝ] (Fin W.dim → ℝ) :=
  .fst ℝ _ _ ∘L fderiv ℝ (flow O X t) ((P.prod (cube j)).toVec w) ∘L .inl ℝ _ _

namespace IsFlowField

variable [FiniteDimensional ℝ P.Vec]

/-- The flow stays in the family. -/
theorem flowAt_mem (h : W.IsFlowField O X) (hW : W.IsManifold (overCube P j)) (hw : w ∈ W.space)
    (ht : 0 ≤ t) : W.flowAt O X t w ∈ W.space ∧
      (W.flowAt O X t w).2 = (w.2.1, fun k => 1 - Real.exp (-t) * (1 - w.2.2 k)) := by
  obtain ⟨γ, h0, hγ⟩ := h.exists_forward w hw t ht
  obtain ⟨w', hw', h1, -, h2, -⟩ := h.end_mem (fun _ => hW.mem_base) hw h0 hγ fun k => by
    have hu := hW.mem_base hw k
    exact sub_nonneg.2 (mul_le_one₀ (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)) (sub_nonneg.2 hu.2)
      (sub_le_self 1 hu.1))
  obtain rfl : w' = W.flowAt O X t w := h1
  exact ⟨hw', h2⟩

/-- At the time zero the flow is the identity. -/
theorem flowAt_zero (h : W.IsFlowField O X) (hw : w ∈ W.space) : W.flowAt O X 0 w = w := by
  obtain ⟨γ, h0, hγ⟩ := h.exists_forward w hw 0 le_rfl
  have h1 := hγ.flow_eq h.isOpen h.contDiffOn
  rw [h0] at h1
  exact (congrArg (P.prod (cube j)).ofVec h1).trans ((P.prod (cube j)).ofVec_toVec w)

/-- The flow is smooth at the points of the family. -/
theorem contDiffAt_flow (h : W.IsFlowField O X) (hw : w ∈ W.space) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)) => flow O X p.1 p.2)
      (t, (P.prod (cube j)).toVec w) := by
  obtain ⟨γ, h0, hγ⟩ := h.exists_forward w hw t ht
  exact h0 ▸ hγ.contDiffAt_flow h.isOpen h.contDiffOn

/-- The flow for a fixed time is smooth at the points of the family. -/
theorem contDiffAt_flow_right (h : W.IsFlowField O X) (hw : w ∈ W.space) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (flow O X t) ((P.prod (cube j)).toVec w) :=
  ContDiffAt.comp (f := fun x => (t, x)) _ (h.contDiffAt_flow hw ht) (by fun_prop)

/-- The flow is continuous on the family. -/
theorem continuousOn_flowAt (h : W.IsFlowField O X) :
    ContinuousOn (fun z : ℝ × (P.prod (cube j)).Points W.dim => W.flowAt O X z.1 z.2)
      (Ici 0 ×ˢ W.space) := fun _ hz => by
  have h1 := (h.contDiffAt_flow hz.2 hz.1).continuousAt.comp
    (f := fun z : ℝ × (P.prod (cube j)).Points W.dim => (z.1, (P.prod (cube j)).toVec z.2))
      (continuous_fst.prodMk (continuous_toVec.comp continuous_snd)).continuousAt
  exact (continuous_ofVec.continuousAt.comp h1).continuousWithinAt

/-- Its derivatives are continuous. -/
theorem continuousOn_flowDeriv (h : W.IsFlowField O X) :
    ContinuousOn (fun z : ℝ × (P.prod (cube j)).Points W.dim => W.flowDeriv O X z.1 z.2)
      (Ici 0 ×ˢ W.space) := fun z hz => by
  have h1 : ContinuousAt (fun p : ℝ × ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)) =>
      fderiv ℝ (flow O X p.1) p.2) (z.1, (P.prod (cube j)).toVec z.2) := by
    refine (ContDiffAt.fderiv (f := fun p : ℝ × ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)) =>
      flow O X p.1) (g := Prod.snd) (n := ∞) (m := 0) ?_ contDiffAt_snd (by simp)).continuousAt
    exact ContDiffAt.comp (f := fun q : (ℝ × ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ))) ×
      ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)) => (q.1.1, q.2))
        ((z.1, (P.prod (cube j)).toVec z.2), (P.prod (cube j)).toVec z.2)
          (h.contDiffAt_flow hz.2 hz.1) (by fun_prop)
  have h2 := h1.comp (f := fun z : ℝ × (P.prod (cube j)).Points W.dim =>
    (z.1, (P.prod (cube j)).toVec z.2))
      (continuous_fst.prodMk (continuous_toVec.comp continuous_snd)).continuousAt
  exact continuousWithinAt_const.clm_comp (h2.continuousWithinAt.clm_comp continuousWithinAt_const)

/-- The derivative of the flow on the members of the family. -/
theorem hasFDerivAt_flowAt (h : W.IsFlowField O X) (hw : w ∈ W.space) (ht : 0 ≤ t) :
    HasFDerivAt (fun y => (W.flowAt O X t (y, w.2)).1) (W.flowDeriv O X t w) w.1 :=
  (ContinuousLinearMap.fst ℝ (Fin W.dim → ℝ) (P.Vec × (Fin j → ℝ))).hasFDerivAt.comp w.1
    (((h.contDiffAt_flow_right hw ht).differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun y => (y, (P.prod (cube j)).vec w.2)) w.1 (hasFDerivAt_prodMk_left _ _))

/-- The derivative is injective. -/
theorem injective_flowDeriv (h : W.IsFlowField O X) (hw : w ∈ W.space) (ht : 0 ≤ t) :
    Function.Injective (W.flowDeriv O X t w) := by
  obtain ⟨γ, h0, hγ⟩ := h.exists_forward w hw t ht
  set x := (P.prod (cube j)).toVec w with hx
  have h1 : ∀ᶠ y in 𝓝 x, ∃ δ, δ 0 = y ∧ IsTrajectory O X t δ := by
    have h1 := hγ.eventually_exists h.isOpen h.contDiffOn
    rw [h0] at h1
    exact (continuous_const.prodMk continuous_id).continuousAt.eventually h1
  have h2 := ((h.contDiffAt_flow_right hw ht).differentiableAt (by simp)).hasFDerivAt
  have h3 : DifferentiableAt ℝ (flow O X (-t)) (flow O X t x) := by
    have h4 := (hγ.shift (S := t) (R := -t) right_mem_uIcc (by
      rw [add_neg_cancel]
      exact left_mem_uIcc)).contDiffAt_flow h.isOpen h.contDiffOn
    rw [add_zero, ← hγ.flow_eq h.isOpen h.contDiffOn, h0] at h4
    exact (ContDiffAt.comp (f := fun x => (-t, x)) _ h4 (by fun_prop)).differentiableAt (by simp)
  have h4 := ((h3.hasFDerivAt.comp x h2).congr_of_eventuallyEq (f₁ := id) (h1.mono fun y hy => by
    obtain ⟨δ, rfl, hδ⟩ := hy
    have h5 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
    change δ 0 = flow O X (-t) (flow O X t (δ 0))
    rw [hδ.flow_flow h.isOpen h.contDiffOn right_mem_uIcc (by rwa [add_neg_cancel]),
      add_neg_cancel]
    exact ((hδ.mono h5).flow_eq h.isOpen h.contDiffOn).symm)).unique (hasFDerivAt_id x)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h5 : (fderiv ℝ (flow O X t) x (v, 0)).2 = 0 := by
    have h6 : ∀ᶠ y in 𝓝 w.1, (flow O X t (y, x.2)).2 =
        (x.2.1, fun k => 1 - Real.exp (-t) * (1 - x.2.2 k)) := by
      have hy : ContinuousAt (fun y => (y, x.2)) w.1 := by fun_prop
      refine (hy.eventually h1).mono fun y hy => ?_
      obtain ⟨δ, hδ0, hδ⟩ := hy
      rw [← hδ0, hδ.flow_eq h.isOpen h.contDiffOn, h.snd_eq hδ right_mem_uIcc, hδ0]
    have h7 := (ContinuousLinearMap.snd ℝ (Fin W.dim → ℝ) (P.Vec × (Fin j → ℝ))).hasFDerivAt.comp
      w.1 (h2.comp (f := fun y => (y, x.2)) w.1 (hasFDerivAt_prodMk_left _ _))
    exact DFunLike.congr_fun (h7.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq h6)) v
  have h6 : fderiv ℝ (flow O X t) x (v, 0) = 0 := Prod.ext hv h5
  have h7 := DFunLike.congr_fun h4 (v, 0)
  rw [ContinuousLinearMap.comp_apply, h6, map_zero] at h7
  exact (congrArg Prod.fst h7).symm

/-- The derivative maps tangent vectors to tangent vectors. -/
theorem flowDeriv_mem_tangent (h : W.IsFlowField O X) (hW : W.IsManifold (overCube P j))
    (hw : w ∈ W.space) (ht : 0 ≤ t) {v : Fin W.dim → ℝ} (hv : v ∈ W.tangent w) :
    W.flowDeriv O X t w v ∈ W.tangent (W.flowAt O X t w) := by
  refine tangentConeAt_mono ?_ ((h.hasFDerivAt_flowAt hw ht).hasFDerivWithinAt
    (s := {y | (y, w.2) ∈ W.space}) |>.mapsTo_tangent_cone hv)
  rintro _ ⟨y, hy, rfl⟩
  have h1 := h.flowAt_mem hW hy ht
  change ((W.flowAt O X t (y, w.2)).1, (W.flowAt O X t w).2) ∈ W.space
  exact (h1.2.trans (h.flowAt_mem hW hw ht).2.symm) ▸ h1.1

end IsFlowField

end HigherFusion.FramedFamily

end
