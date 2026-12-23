/-
Changes of coordinates in charts along a complex Lagrangian.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DifferentiableChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalPotential

/-!
# Changes of coordinates in `L₀`-charts

A biholomorphic map between open subsets of `ℂⁿ` induces a symplectic isomorphism of their cotangent
bundles.  With it an `L₀`-chart is written in other coordinates on its open set `U`.

## Main definitions

* `FurtherTheory.LagrangianFloer.cotangentLift`: the isomorphism of cotangent bundles.
* `FurtherTheory.LagrangianFloer.LZeroChart.changeCoord`: the chart in other coordinates.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ}

section Lift

variable {φ : OpenPartialHomeomorph (Coord n) (Coord n)}
  (hφ : AnalyticOnNhd ℂ φ φ.source) (hφ' : AnalyticOnNhd ℂ φ.symm φ.target)

include hφ hφ' in
/-- The derivatives of the inverse map are inverse to those of the map. -/
theorem fderiv_symm_comp {q : Coord n} (hq : q ∈ φ.source) :
    (fderiv ℂ φ.symm (φ q)).comp (fderiv ℂ φ q) = ContinuousLinearMap.id ℂ (Coord n) := by
  have h := (hφ' _ (φ.map_source hq)).differentiableAt.hasFDerivAt.comp q
    (hφ q hq).differentiableAt.hasFDerivAt
  refine h.unique ((hasFDerivAt_id q).congr_of_eventuallyEq ?_)
  filter_upwards [φ.open_source.mem_nhds hq] with r hr using φ.left_inv hr

include hφ hφ' in
theorem toMatrix'_fderiv_symm_mul {q : Coord n} (hq : q ∈ φ.source) :
    LinearMap.toMatrix' (fderiv ℂ φ.symm (φ q)).toLinearMap *
      LinearMap.toMatrix' (fderiv ℂ φ q).toLinearMap = 1 := by
  rw [← LinearMap.toMatrix'_comp]
  exact (congrArg (fun f : Coord n →L[ℂ] Coord n => LinearMap.toMatrix' f.toLinearMap)
    (fderiv_symm_comp hφ hφ' hq)).trans LinearMap.toMatrix'_id

/-- The map of cotangent bundles over a map, with values in the fibres given by the derivatives of
the inverse map. -/
def liftFun (φ ψ : Coord n → Coord n) (x : Coord n × Coord n) : Coord n × Coord n :=
  (φ x.1, x.2 ᵥ* LinearMap.toMatrix' (fderiv ℂ ψ (φ x.1)).toLinearMap)

theorem analyticAt_liftFun {φ ψ : Coord n → Coord n} {x : Coord n × Coord n}
    (h : AnalyticAt ℂ φ x.1) (h' : AnalyticAt ℂ ψ (φ x.1)) : AnalyticAt ℂ (liftFun φ ψ) x := by
  have h1 : AnalyticAt ℂ (fun x : Coord n × Coord n => φ x.1) x := h.comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun x : Coord n × Coord n => fderiv ℂ ψ (φ x.1)) x :=
    AnalyticAt.comp (f := fun x : Coord n × Coord n => φ x.1) h'.fderiv h1
  refine h1.prod (analyticAt_pi_iff.2 fun i => ?_)
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ => AnalyticAt.mul
    (f := fun x : Coord n × Coord n => x.2 j)
    (g := fun x => fderiv ℂ ψ (φ x.1) (Pi.single i 1) j) ?_ ?_
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
      (ContinuousLinearMap.snd ℂ (Coord n) (Coord n))).analyticAt x
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
      (ContinuousLinearMap.apply ℂ (Coord n) (Pi.single i 1 : Coord n))).analyticAt _ |>.comp h2

/-- **The isomorphism of cotangent bundles** over a biholomorphic map. -/
def cotangentLift : OpenPartialHomeomorph (Coord n × Coord n) (Coord n × Coord n) where
  toFun := liftFun φ φ.symm
  invFun := liftFun φ.symm φ
  source := {x | x.1 ∈ φ.source}
  target := {x | x.1 ∈ φ.target}
  map_source' x hx := φ.map_source hx
  map_target' x hx := φ.map_target hx
  left_inv' x hx := by
    refine Prod.ext (φ.left_inv hx) ?_
    show _ ᵥ* LinearMap.toMatrix' (fderiv ℂ φ (φ.symm (φ x.1))).toLinearMap = x.2
    rw [φ.left_inv hx]
    exact (Matrix.vecMul_vecMul _ _ _).trans (by
      rw [toMatrix'_fderiv_symm_mul hφ hφ' hx, Matrix.vecMul_one])
  right_inv' x hx := by
    refine Prod.ext (φ.right_inv hx) ?_
    show _ ᵥ* LinearMap.toMatrix' (fderiv ℂ φ.symm (φ (φ.symm x.1))).toLinearMap = x.2
    have h := toMatrix'_fderiv_symm_mul (φ := φ.symm) hφ' hφ hx
    rw [φ.symm_symm] at h
    rw [φ.right_inv hx]
    exact (Matrix.vecMul_vecMul _ _ _).trans (by rw [h, Matrix.vecMul_one])
  open_source := φ.open_source.preimage continuous_fst
  open_target := φ.open_target.preimage continuous_fst
  continuousOn_toFun x hx := (analyticAt_liftFun (hφ _ hx)
    (hφ' _ (φ.map_source hx))).continuousAt.continuousWithinAt
  continuousOn_invFun x hx := (analyticAt_liftFun (hφ' _ hx)
    (hφ _ (φ.map_target hx))).continuousAt.continuousWithinAt

@[simp]
theorem cotangentLift_apply (x : Coord n × Coord n) :
    cotangentLift hφ hφ' x = liftFun φ φ.symm x :=
  rfl

/-- The isomorphism of cotangent bundles is holomorphic. -/
theorem analyticAt_cotangentLift {x : Coord n × Coord n} (hx : x.1 ∈ φ.source) :
    AnalyticAt ℂ (cotangentLift hφ hφ') x :=
  analyticAt_liftFun (hφ _ hx) (hφ' _ (φ.map_source hx))

/-- **The isomorphism of cotangent bundles is symplectic.** -/
theorem canonicalForm_cotangentLift {x : Coord n × Coord n} (hx : x.1 ∈ φ.source)
    (v w : Coord n × Coord n) :
    canonicalForm (fderiv ℂ (cotangentLift hφ hφ') x v) (fderiv ℂ (cotangentLift hφ hφ') x w) =
      canonicalForm v w := by
  set T := cotangentLift hφ hφ'
  set T' := fderiv ℂ T x
  have hT : HasFDerivAt T T' x := (analyticAt_cotangentLift hφ hφ' hx).differentiableAt.hasFDerivAt
  have hd : HasFDerivAt (fun y : Coord n × Coord n => fderiv ℂ φ y.1)
      ((fderiv ℂ (fderiv ℂ φ) x.1).comp (ContinuousLinearMap.fst ℂ _ _)) x :=
    (hφ.fderiv _ hx).differentiableAt.hasFDerivAt.comp x hasFDerivAt_fst
  have h1 : ∀ v, (T' v).1 = fderiv ℂ φ x.1 v.1 := fun v =>
    congrArg (fun f : Coord n × Coord n →L[ℂ] Coord n => f v)
      (hT.fst.unique ((hφ _ hx).differentiableAt.hasFDerivAt.comp x hasFDerivAt_fst))
  -- the lift preserves the tautological form
  have h2 : ∀ u : Coord n, (fun y : Coord n × Coord n => ∑ i, (T y).2 i * fderiv ℂ φ y.1 u i)
      =ᶠ[𝓝 x] fun y => ∑ i, y.2 i * u i := fun u => by
    filter_upwards [(φ.open_source.preimage continuous_fst).mem_nhds hx] with y hy
    refine (Matrix.dotProduct_mulVec _ _ _).symm.trans (congrArg (y.2 ⬝ᵥ ·) ?_)
    exact (LinearMap.toMatrix'_mulVec _ _).trans
      (congrArg (fun f : Coord n →L[ℂ] Coord n => f u) (fderiv_symm_comp hφ hφ' hy))
  have h3 : ∀ (v : Coord n × Coord n) (u : Coord n), ∑ i, (T' v).2 i * fderiv ℂ φ x.1 u i =
      ∑ i, v.2 i * u i - ∑ i, (T x).2 i * fderiv ℂ (fderiv ℂ φ) x.1 v.1 u i := fun v u => by
    have h4 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hasFDerivAt_pi'.1 hT.snd i).mul
      (hasFDerivAt_pi'.1 (hd.clm_apply (hasFDerivAt_const u x)) i)
    have h5 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hasFDerivAt_pi'.1 (hasFDerivAt_snd (𝕜 := ℂ) (p := x)) i).mul_const (u i)
    have h6 := congrArg (fun f : Coord n × Coord n →L[ℂ] ℂ => f v)
      (h4.unique (h5.congr_of_eventuallyEq (h2 u)))
    rw [eq_sub_iff_add_eq', ← Finset.sum_add_distrib]
    simpa [mul_comm] using h6
  have hsymm : ∀ a b, fderiv ℂ (fderiv ℂ φ) x.1 a b = fderiv ℂ (fderiv ℂ φ) x.1 b a := fun a b =>
    (hφ _ hx).contDiffAt.isSymmSndFDerivAt_of_omega a b
  have h4 : canonicalForm (T' v) (T' w) = (∑ i, (T' v).2 i * fderiv ℂ φ x.1 w.1 i) -
      ∑ i, (T' w).2 i * fderiv ℂ φ x.1 v.1 i := by
    rw [canonicalForm, Finset.sum_sub_distrib, h1, h1]
  rw [h4, h3, h3, hsymm v.1 w.1, sub_sub_sub_cancel_right, canonicalForm, Finset.sum_sub_distrib]

include hφ' in
/-- The differential of a function in other coordinates. -/
theorem differential_comp_symm {f : Coord n → ℂ} {q : Coord n} (hq : q ∈ φ.source)
    (hf : AnalyticAt ℂ f q) : (φ q, differential (f ∘ φ.symm) (φ q)) =
      liftFun φ φ.symm (q, differential f q) := by
  have hf' : HasFDerivAt f (fderiv ℂ f q) (φ.symm (φ q)) := by
    rw [φ.left_inv hq]
    exact hf.differentiableAt.hasFDerivAt
  refine Prod.ext rfl (funext fun i => ?_)
  have h : ∀ v, fderiv ℂ f q v = ∑ j, differential f q j * v j := fun v => by
    have h2 := congrArg (fderiv ℂ f q) ((Pi.basisFun ℂ (Fin n)).sum_repr v)
    simpa [differential, mul_comm] using h2.symm
  show fderiv ℂ (f ∘ φ.symm) (φ q) (Pi.single i 1) = _
  rw [(hf'.comp (φ q) (hφ' _ (φ.map_source hq)).differentiableAt.hasFDerivAt).fderiv]
  exact h _

include hφ hφ' in
/-- The isomorphism of cotangent bundles is injective on each fibre. -/
theorem liftFun_snd_inj {q p p' : Coord n} (hq : q ∈ φ.source) :
    (liftFun φ φ.symm (q, p)).2 = (liftFun φ φ.symm (q, p')).2 ↔ p = p' :=
  ⟨fun h => congrArg Prod.snd ((cotangentLift hφ hφ').injOn (x₁ := (q, p)) (x₂ := (q, p')) hq hq
    (Prod.ext rfl h)), fun h => by rw [h]⟩

theorem liftFun_zero (φ ψ : Coord n → Coord n) (q : Coord n) : liftFun φ ψ (q, 0) = (φ q, 0) :=
  Prod.ext rfl (Matrix.zero_vecMul (LinearMap.toMatrix' (fderiv ℂ ψ (φ q)).toLinearMap))

end Lift

theorem canonicalForm_zero_left (b : Coord n × Coord n) : canonicalForm 0 b = 0 := by
  simp [canonicalForm]

variable {L : LagrangianPair n} (c : LZeroChart L)
  {φ : OpenPartialHomeomorph (Coord n) (Coord n)} (hφ : AnalyticOnNhd ℂ φ φ.source)
  (hφ' : AnalyticOnNhd ℂ φ.symm φ.target)

namespace LZeroChart

/-- The isomorphism in other coordinates is symplectic. -/
theorem form_eq_trans {x : L.ambient} (hx : x ∈ (c.iso.trans (cotangentLift hφ hφ')).source)
    (v w : TangentSpace 𝓘(ℂ, Coord n × Coord n) x) : L.form x ![v, w] = canonicalForm
      (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n)
        (c.iso.trans (cotangentLift hφ hφ')) x v)
      (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n)
        (c.iso.trans (cotangentLift hφ hφ')) x w) := by
  have h : ∀ v, mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n)
      (c.iso.trans (cotangentLift hφ hφ')) x v = fderiv ℂ (cotangentLift hφ hφ') (c.iso x)
        (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.iso x v) := fun v => by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply x
      (analyticAt_cotangentLift hφ hφ' hx.2).differentiableAt.mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas c.iso_mem_maximalAtlas hx.1).mdifferentiableAt (by simp)) v
  rw [c.iso_form_eq x hx.1, h, h]
  exact (canonicalForm_cotangentLift hφ hφ' hx.2 _ _).symm

theorem mem_target_trans_iff {q : Coord n} :
    (q, 0) ∈ (c.iso.trans (cotangentLift hφ hφ')).target ↔
      q ∈ φ.target ∧ (φ.symm q, 0) ∈ c.iso.target :=
  and_congr_right fun _ => (congrArg (· ∈ c.iso.target) (liftFun_zero φ.symm φ q)).to_iff

/-- **A chart in other coordinates** on an open subset of its open set `U`. -/
def changeCoord : LZeroChart L where
  iso := c.iso.trans (cotangentLift hφ hφ')
  potential := c.potential ∘ φ.symm
  iso_mem_maximalAtlas := mem_maximalAtlas_of_injective_mfderiv fun x hx =>
    (injective_iff_map_eq_zero _).2 fun v hv => L.isSymplectic.1.2 x v fun w =>
      (c.form_eq_trans hφ hφ' hx v w).trans
        ((congrArg (canonicalForm · _) hv).trans (canonicalForm_zero_left _))
  iso_form_eq x hx := c.form_eq_trans hφ hφ' hx
  iso_zero_mem a ha := (c.mem_target_trans_iff hφ hφ').2 ⟨ha.1, c.iso_zero_mem _ ha.2⟩
  iso_analyticOn q hq := by
    obtain ⟨h1, h2⟩ := (c.mem_target_trans_iff hφ hφ').1 hq
    exact (c.iso_analyticOn _ h2).comp (hφ' q h1)
  iso_graph_mem q hq := by
    obtain ⟨h1, h2⟩ := (c.mem_target_trans_iff hφ hφ').1 hq
    have h3 := differential_comp_symm hφ' (φ.map_target h1) (c.iso_analyticOn _ h2)
    rw [φ.right_inv h1] at h3
    rw [h3]
    refine ⟨φ.map_source (φ.map_target h1), ?_⟩
    have h4 := (cotangentLift hφ hφ').left_inv
      (x := (φ.symm q, differential c.potential (φ.symm q))) (φ.map_target h1)
    exact (congrArg (· ∈ c.iso.target) h4).mpr (c.iso_graph_mem _ h2)
  iso_mem_fst_iff x hx := by
    refine (c.iso_mem_fst_iff x hx.1).trans ((liftFun_snd_inj hφ hφ' hx.2).symm.trans ?_)
    rw [liftFun_zero]
    rfl
  iso_mem_snd_iff x hx := by
    have hq : (c.iso x).1 ∈ φ.source := hx.2
    refine (c.iso_mem_snd_iff x hx.1).trans ((liftFun_snd_inj hφ hφ' hq).symm.trans ?_)
    rw [← differential_comp_symm hφ' hq
      (c.iso_analyticOn _ (c.iso_zero_mem _ (c.iso.map_source hx.1)))]
    rfl

end LZeroChart

end FurtherTheory.LagrangianFloer

end
