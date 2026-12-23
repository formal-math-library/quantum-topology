/-
Charts of a contact model and coordinates adapted to a Reeb flow.
-/
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Flow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Flow boxes in a contact model

Near a point the submanifold is a graph over its tangent space, and the Reeb flow has a transverse
coordinate which it preserves and a time coordinate which it advances.

## Main results

* `GaugeAnalysis.ReebGeneric.ContactModel.exists_chart`.
* `GaugeAnalysis.ReebGeneric.ContactModel.exists_flowBox`.
-/

open Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace GaugeAnalysis.ReebGeneric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map whose derivative at a point is the identity has a smooth local inverse. -/
theorem exists_localInverse_of_id {f : E → E} {y₀ : E} (hcont : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f y)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ E) y₀) :
    ∃ g : E → E, g (f y₀) = y₀ ∧ (∀ᶠ x in 𝓝 (f y₀), ContDiffAt ℝ ∞ g x) ∧
      (∀ᶠ y in 𝓝 y₀, g (f y) = y) ∧ (∀ᶠ x in 𝓝 (f y₀), f (g x) = x) ∧
      HasFDerivAt g (ContinuousLinearMap.id ℝ E) (f y₀) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf := hcont.self_of_nhds
  have hd' : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)) y₀ := hd
  have hs : HasStrictFDerivAt f ((ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)) y₀ :=
    hf.hasStrictFDerivAt' hd' (by simp)
  have hg1 := hs.to_localInverse
  refine ⟨hs.localInverse f _ y₀, hs.localInverse_apply_image, ?_, hs.eventually_left_inverse,
    hs.eventually_right_inverse, hg1.hasFDerivAt⟩
  -- smoothness at each point of a neighbourhood
  set F := hs.toOpenPartialHomeomorph f
  have hsrc : y₀ ∈ F.source := hs.mem_toOpenPartialHomeomorph_source
  have hinv : ∀ᶠ y in 𝓝 y₀, (fderiv ℝ f y).IsInvertible := by
    have hc : ContinuousAt (fderiv ℝ f) y₀ :=
      ((hf.fderiv_right (m := ∞) (by simp)).continuousAt)
    refine hc.eventually_mem ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E)).mem_nhds ?_)
    exact ⟨ContinuousLinearEquiv.refl ℝ E, hd'.fderiv.symm⟩
  have htend : Tendsto F.symm (𝓝 (f y₀)) (𝓝 y₀) := by
    have h := F.continuousAt_symm (F.map_source hsrc)
    have e : F.symm (f y₀) = y₀ := F.left_inv hsrc
    rw [ContinuousAt, show (F y₀) = f y₀ from rfl, e] at h
    exact h
  filter_upwards [htend.eventually (hcont.and hinv), F.open_target.mem_nhds (F.map_source hsrc)]
    with x ⟨hx1, e, he⟩ hxt
  exact F.contDiffAt_symm hxt (f₀' := e) (he ▸ (hx1.differentiableAt (by simp)).hasFDerivAt) hx1

namespace ContactModel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : ContactModel E) (G : SmoothFun E) {z : E}

/-- Near `z` the submanifold is a graph over its tangent space at `z`. -/
theorem exists_chart (hz : z ∈ C.carrier) :
    ∃ p : E → E, p 0 = z ∧
      (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ p w ∧ p w ∈ C.carrier ∧ (C.P z w = w → C.P z (p w - z) = w)) ∧
      (∀ᶠ y in 𝓝 z, y ∈ C.carrier → p (C.P z (y - z)) = y) ∧
      HasFDerivAt p (C.P z) 0 := by
  set P := C.P z
  set f : E → E := fun y => P (C.proj y - z) + ((y - C.proj y) - P (y - C.proj y))
  have hf : ContDiff ℝ ∞ f :=
    (P.contDiff.comp (C.contDiff_proj.sub contDiff_const)).add
      ((contDiff_id.sub C.contDiff_proj).sub (P.contDiff.comp (contDiff_id.sub C.contDiff_proj)))
  have hf0 : f z = 0 := by simp [f, C.proj_eq z hz]
  have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ E) z := by
    have h1 := C.hasFDerivAt_proj z
    have h2 := (hasFDerivAt_id z).sub h1
    refine ((P.hasFDerivAt.comp z (h1.sub_const z)).add
      (h2.sub (P.hasFDerivAt.comp z h2))).congr_fderiv ?_
    ext v
    simp [P, C.P_comp_P hz]
  obtain ⟨g, hg0, hgs, hgl, hgr, hgd⟩ :=
    exists_localInverse_of_id (Eventually.of_forall fun _ => hf.contDiffAt) hd
  rw [hf0] at hg0 hgs hgr hgd
  have hgc : ContinuousAt g 0 := hgd.continuousAt
  refine ⟨C.proj ∘ g, by simp [hg0, C.proj_eq z hz], ?_, ?_, ?_⟩
  · have hN : ∀ᶠ w in 𝓝 (0 : E), g w ∈ C.nhd :=
      hgc.eventually_mem (hg0.symm ▸ C.mem_nhd_nhds hz)
    filter_upwards [hgs, hgr, hN] with w hw1 hw2 hw3
    refine ⟨C.contDiff_proj.contDiffAt.comp w hw1, C.proj_mem _ hw3, fun hw => ?_⟩
    have h := congrArg P hw2
    simpa [f, P, C.P_comp_P hz, show C.P z w = w from hw] using h
  · filter_upwards [hgl] with y hy hyS
    have e : f y = P (y - z) := by simp [f, C.proj_eq y hyS]
    simp [← e, hy, C.proj_eq y hyS]
  · have h := C.hasFDerivAt_proj (g 0)
    rw [hg0] at h
    exact HasFDerivAt.comp (0 : E) (hg0.symm ▸ h) hgd

/-- The part of a vector at `z` in the kernel of `exp G • form`, along the Reeb vector. -/
def horizontal (z : E) : E →L[ℝ] E :=
  C.P z - ((C.scaled G z).comp (C.P z)).smulRight (C.field G z)

theorem horizontal_apply (z v : E) :
    C.horizontal G z v = C.P z v - C.scaled G z (C.P z v) • C.field G z := by
  simp [horizontal]

/-- **Flow box.**  Near a point of the submanifold there are a time function which the Reeb flow
advances at unit speed and a transverse coordinate which it preserves. -/
theorem exists_flowBox (hz : z ∈ C.carrier) :
    ∃ (τ : E → ℝ) (w : E → E), τ z = 0 ∧ w z = 0 ∧
      (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ τ y ∧ ContDiffAt ℝ ∞ w y) ∧
      (∀ᶠ q in 𝓝 (z, (0 : ℝ)), q.1 ∈ C.carrier →
        τ (C.flow G q.2 q.1) = τ q.1 + q.2 ∧ w (C.flow G q.2 q.1) = w q.1) ∧
      (∀ v, C.Tangent z v → fderiv ℝ w z v = C.horizontal G z v) := by
  obtain ⟨p, hp0, hpsm, hpinv, hpd⟩ := C.exists_chart hz
  set P := C.P z
  set W := C.field G z
  set π := C.horizontal G z
  set l : E →L[ℝ] ℝ := (C.scaled G z).comp P
  have hlW : l W = 1 := by
    simp [l, P, W, show C.P z (C.field G z) = C.field G z from C.tangent_field G hz,
      C.scaled_field G hz]
  have hPW : P W = W := C.tangent_field G hz
  have hπl : ∀ v, π v = P v - l v • W := fun v => by simp [π, l, P, W, C.horizontal_apply]
  have hPπ : ∀ v, P (π v) = π v := fun v => by
    rw [hπl, map_sub, map_smul, hPW, C.P_comp_P hz]
  have hlπ : ∀ v, l (π v) = 0 := fun v => by
    rw [hπl, map_sub, map_smul, hlW, smul_eq_mul, mul_one]
    simp [l, P, C.P_comp_P hz]
  have hπ0 : Tendsto π (𝓝 0) (𝓝 0) := by simpa using π.continuous.tendsto 0
  set F : E → E := fun y => P (C.flow G (l y) (p (π y)) - z) + (y - P y)
  have hFs : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ F y := by
    filter_upwards [hπ0.eventually hpsm] with y hy
    exact (P.contDiff.contDiffAt.comp y (((C.contDiff_flow G).contDiffAt.comp y
      (l.contDiff.contDiffAt.prodMk (hy.1.comp y π.contDiff.contDiffAt))).sub contDiffAt_const)).add
        (contDiffAt_id.sub P.contDiff.contDiffAt)
  have hF0 : F 0 = 0 := by simp [F, hp0, C.flow_zero]
  have hFd : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0 := by
    have hinner : HasFDerivAt (fun y => p (π y)) ((C.P z).comp π) 0 := by
      have h : HasFDerivAt p (C.P z) (π 0) := by rwa [map_zero]
      exact h.comp 0 π.hasFDerivAt
    have hpair : HasFDerivAt (fun y => (l y, p (π y))) (l.prod ((C.P z).comp π)) 0 :=
      l.hasFDerivAt.prodMk hinner
    have hΦ : HasFDerivAt (fun q : ℝ × E => C.flow G q.1 q.2)
        ((((ContinuousLinearMap.id ℝ ℝ).smulRight W).comp (ContinuousLinearMap.fst ℝ ℝ E)) +
          ContinuousLinearMap.snd ℝ ℝ E) ((0 : ℝ), z) := by
      have hd := ((C.contDiff_flow G).differentiable (by simp) ((0 : ℝ), z)).hasFDerivAt
      refine hd.congr_fderiv ?_
      have h1 := hd.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 z))
      have h1' := C.hasDerivAt_flow G 0 z
      rw [C.flow_zero] at h1'
      have e1 := h1.unique h1'
      have h2 := hd.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) z)
      have e2 : ((fun q : ℝ × E => C.flow G q.1 q.2) ∘ fun y => ((0 : ℝ), y)) = id :=
        funext fun y => C.flow_zero G y
      rw [e2] at h2
      have e3 := h2.unique (hasFDerivAt_id z)
      refine ContinuousLinearMap.ext fun q => ?_
      have hq : q = q.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), q.2) := by ext <;> simp
      conv_lhs => rw [hq]
      rw [map_add, map_smul, e1]
      have e4 := DFunLike.congr_fun e3 q.2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.id_apply] at e4
      rw [e4]
      simp [W]
    have hΦ' : HasFDerivAt (fun q : ℝ × E => C.flow G q.1 q.2)
        ((((ContinuousLinearMap.id ℝ ℝ).smulRight W).comp (ContinuousLinearMap.fst ℝ ℝ E)) +
          ContinuousLinearMap.snd ℝ ℝ E) (l 0, p (π 0)) := by simpa [hp0] using hΦ
    have hA := (P.hasFDerivAt.comp 0 ((hΦ'.comp (0 : E) hpair).sub_const z)).add
      ((hasFDerivAt_id (0 : E)).sub P.hasFDerivAt)
    refine hA.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_add, map_smul, hPW]
    rw [show C.P z (π v) = π v from hPπ v, hPπ, hπl]
    abel
  obtain ⟨f, hf0, hfs, hfl, hfr, hfd⟩ := exists_localInverse_of_id hFs hFd
  rw [hF0] at hf0 hfs hfr hfd
  set c : E → E := fun y => f (P (y - z))
  have hc0 : c z = 0 := by simp [c, hf0]
  have hPlim : Tendsto (fun y => P (y - z)) (𝓝 z) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) z 0 (by simp))
  have hcs : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ c y := by
    filter_upwards [hPlim.eventually hfs] with y hy
    exact hy.comp y (P.contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const))
  refine ⟨fun y => l (c y), fun y => π (c y), by simp [hc0], by simp [hc0], ?_, ?_, ?_⟩
  · filter_upwards [hcs] with y hy
    exact ⟨l.contDiff.contDiffAt.comp y hy, π.contDiff.contDiffAt.comp y hy⟩
  · have hclim : Tendsto c (𝓝 z) (𝓝 0) := hc0 ▸ hcs.self_of_nhds.continuousAt.tendsto
    -- on the submanifold a point is the flow of a point of the transversal
    have hrep : ∀ᶠ y in 𝓝 z, y ∈ C.carrier →
        C.flow G (l (c y)) (p (π (c y))) = y := by
      have hflim : Tendsto (fun y => C.flow G (l (c y)) (p (π (c y)))) (𝓝 z) (𝓝 z) := by
        have h1 : Tendsto (fun y => (l (c y), p (π (c y)))) (𝓝 z) (𝓝 ((0 : ℝ), z)) := by
          refine Tendsto.prodMk_nhds
            (Continuous.tendsto' l.continuous 0 0 (map_zero _) |>.comp hclim) ?_
          have hpc : Tendsto p (𝓝 0) (𝓝 z) := hp0 ▸ hpd.continuousAt.tendsto
          exact hpc.comp (hπ0.comp hclim)
        have h2 := ((C.contDiff_flow G).continuous.tendsto ((0 : ℝ), z)).comp h1
        simpa [C.flow_zero, Function.comp_def] using h2
      filter_upwards [hPlim.eventually hfr, hpinv, hflim.eventually hpinv,
        (hπ0.comp hclim).eventually hpsm] with y hy1 hy2 hy3 hy4 hyS
      have aux : ∀ a b, P (P a + (b - P b)) = P a := fun a b => by
        rw [map_add, map_sub, C.P_comp_P hz, C.P_comp_P hz, sub_self, add_zero]
      have hF : P (C.flow G (l (c y)) (p (π (c y))) - z) = P (y - z) :=
        (aux _ (f (P (y - z)))).symm.trans ((congrArg P hy1).trans (C.P_comp_P hz _))
      rw [← hy3 (C.flow_mem G hy4.2.1 _), hF, hy2 hyS]
    have hy' : Tendsto (fun q : E × ℝ => π (c q.1) + (l (c q.1) + q.2) • W) (𝓝 (z, 0)) (𝓝 0) := by
      have h1 : Tendsto (fun q : E × ℝ => c q.1) (𝓝 (z, 0)) (𝓝 0) :=
        hclim.comp (continuousAt_fst (p := (z, (0 : ℝ))))
      have h2 : Tendsto (fun q : E × ℝ => q.2) (𝓝 (z, 0)) (𝓝 (0 : ℝ)) := continuousAt_snd
      simpa using (hπ0.comp h1).add
        (((Continuous.tendsto' l.continuous 0 0 (map_zero _)).comp h1 |>.add h2).smul
          (tendsto_const_nhds (x := W)))
    filter_upwards [continuousAt_fst.eventually hrep, hy'.eventually hfl] with q hq1 hq2 hqS
    set u := π (c q.1) + (l (c q.1) + q.2) • W
    have hlu : l u = l (c q.1) + q.2 := by simp [u, hlπ, hlW]
    have hπu : π u = π (c q.1) := by
      have hPu : P u = u := by simp [u, hPπ, hPW]
      rw [hπl u, hPu, hlu]
      simp [u]
    have hFu : F u = P (C.flow G q.2 q.1 - z) := by
      have hPu : P u = u := by simp [u, hPπ, hPW]
      simp only [F, hlu, hπu, hPu, sub_self, add_zero]
      rw [add_comm (l (c q.1)) q.2, C.flow_add, hq1 hqS]
    have hcu : c (C.flow G q.2 q.1) = u := by
      show f (P (C.flow G q.2 q.1 - z)) = u
      rw [← hFu, hq2]
    exact ⟨by show l (c (C.flow G q.2 q.1)) = _; rw [hcu, hlu],
      by show π (c (C.flow G q.2 q.1)) = _; rw [hcu, hπu]⟩
  · intro v hv
    have h : HasFDerivAt c ((ContinuousLinearMap.id ℝ E).comp P) z := by
      have hf' : HasFDerivAt f (ContinuousLinearMap.id ℝ E) (P (z - z)) := by simpa using hfd
      exact HasFDerivAt.comp (g := f) z hf' (P.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z))
    have h' : HasFDerivAt (fun y => π (c y)) (π.comp ((ContinuousLinearMap.id ℝ E).comp P)) z :=
      π.hasFDerivAt.comp z h
    rw [h'.fderiv]
    simp [P, show C.P z v = v from hv]

end ContactModel

end GaugeAnalysis.ReebGeneric
