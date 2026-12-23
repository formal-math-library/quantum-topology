/-
Hyperboloid coordinates for a metric of curvature minus one.
-/
import Canon.Lemmas.Analysis.FlatPrimitive
import Canon.Lemmas.Hyperbolic.Rigidity.ModelSpace
import Canon.Lemmas.Riemannian.CurvatureTensor
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Developing a metric of curvature minus one

Let `g` be a metric in coordinates on an open subset of a finite-dimensional space `E`, with all
sectional curvatures equal to `-1`.  Near every point `g` is the pull-back, by a smooth map into
`E`, of the metric of the hyperboloid in its coordinates.

The map is found without the exponential map.  The hyperboloid coordinates `Φ` of such a map
satisfy `∇ dΦ = g Φ`, a linear system for the pair `(Φ, dΦ)`; its one-form with values in the
endomorphisms of `ℝ × E` (`Hyperbolic.developForm`) is flat because the curvature is `-1`, so it
has a primitive, and Grönwall's inequality shows that the primitive preserves the forms.

* `Hyperbolic.HyperboloidCoord.metric`: the metric of the hyperboloid in its coordinates.
* `Hyperbolic.exists_develop`: the developing map near a point.
-/

open Metric Set
open scoped ContDiff RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}

namespace HyperboloidCoord

/-- The metric of the hyperboloid in the coordinates given by the projection to `E`:
`⟨a, b⟩ - ⟨v, a⟩ ⟨v, b⟩ / (1 + ‖v‖²)`. -/
def metric (v : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ) - (1 + ‖v‖ ^ 2)⁻¹ • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (innerSL ℝ v)
    (innerSL ℝ v)

/-- The formula of the metric of the hyperboloid. -/
theorem metric_apply (v a b : E) :
    metric v a b = ⟪a, b⟫ - (1 + ‖v‖ ^ 2)⁻¹ * (⟪v, a⟫ * ⟪v, b⟫) :=
  rfl

end HyperboloidCoord

variable [FiniteDimensional ℝ E]

/-- The one-form of the linear system `∇ dΦ = g Φ` for hyperboloid coordinates: the vector `u`
acts on a pair `(α, w)` by `(g(u, w), α u + Γ(u, w))`. -/
def developForm (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) : E →L[ℝ] (ℝ × E) →L[ℝ] ℝ × E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ((g y u).comp (ContinuousLinearMap.snd ℝ ℝ E)).prod
        ((ContinuousLinearMap.fst ℝ ℝ E).smulRight u +
          (Riemannian.christoffelCLM g y u).comp (ContinuousLinearMap.snd ℝ ℝ E))
      map_add' := fun u u' => by ext <;> simp [-Riemannian.christoffelCLM_apply]
      map_smul' := fun s u => by
        ext <;> simp [-Riemannian.christoffelCLM_apply] }

/-- The formula of the one-form. -/
theorem developForm_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u : E) (p : ℝ × E) :
    developForm g y u p = (g y u p.2, p.1 • u + Riemannian.christoffelCLM g y u p.2) :=
  rfl

/-- The one-form is smooth. -/
theorem contDiffOn_developForm (h : Riemannian.IsMetricOn g U) :
    ContDiffOn ℝ ∞ (developForm g) U := by
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun p => ?_
  simp only [developForm_apply]
  exact ((h.contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const).prodMk
    (contDiffOn_const.add
      ((h.contDiffOn_christoffelCLM.clm_apply contDiffOn_const).clm_apply contDiffOn_const))

/-- **The one-form is flat** when the sectional curvatures are `-1`. -/
theorem developForm_flat (h : Riemannian.IsMetricOn g U) {y : E} (hy : y ∈ U)
    (hK : ∀ u v : E, LinearIndependent ℝ ![u, v] → Riemannian.sectionalCurvature g y u v = -1)
    (u v : E) :
    fderiv ℝ (developForm g) y u v - fderiv ℝ (developForm g) y v u +
      (developForm g y u * developForm g y v - developForm g y v * developForm g y u) = 0 := by
  set C := Riemannian.christoffelCLM g with hC
  have hA : HasFDerivAt (developForm g) (fderiv ℝ (developForm g) y) y :=
    (((contDiffOn_developForm h).contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  have hg : HasFDerivAt g (fderiv ℝ g y) y :=
    ((h.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hCd : HasFDerivAt C (fderiv ℝ C y) y := (h.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hd : ∀ (a b : E) (p : ℝ × E), fderiv ℝ (developForm g) y a b p =
      (fderiv ℝ g y a b p.2, fderiv ℝ C y a b p.2) := fun a b p => by
    have l := (hA.clm_apply (hasFDerivAt_const b y)).clm_apply (hasFDerivAt_const p y)
    have r := ((hg.clm_apply (hasFDerivAt_const b y)).clm_apply
      (hasFDerivAt_const p.2 y)).prodMk (((hCd.clm_apply (hasFDerivAt_const b y)).clm_apply
      (hasFDerivAt_const p.2 y)).const_add (p.1 • b))
    simpa using congrArg (fun L : E →L[ℝ] ℝ × E => L a) (l.unique r)
  refine ContinuousLinearMap.ext fun p => ?_
  simp only [add_apply, sub_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.coe_comp, Function.comp_apply, hd, developForm_apply, zero_apply, Prod.mk_sub_mk,
    Prod.mk_add_mk, Prod.mk_eq_zero, ← hC]
  have hc : ∀ a b d, fderiv ℝ g y a b d = g y (C y a b) d + g y b (C y a d) := fun a b d => by
    simpa [hC] using Riemannian.fderiv_eq_christoffel h.symm (h.isInvertible hy) a b d
  have hsy : C y u v = C y v u := by
    simp [hC, Riemannian.christoffel_comm h.symm y u v]
  constructor
  · simp only [hc, map_add, map_smul, smul_eq_mul, hsy, h.symm y v u]
    ring
  · have hR := h.curvature_eq_of_sectionalCurvature_eq hy hK u v p.2
    rw [h.curvature_eq hy, ← hC, neg_one_smul, neg_sub] at hR
    simp only [map_add, map_smul, hsy]
    linear_combination (norm := module) hR

/-- A positive definite symmetric form is the pull-back of the inner product by a linear map. -/
theorem exists_linearMap_inner_eq (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u)
    (hB : ∀ u, u ≠ 0 → 0 < B u u) : ∃ P : E →L[ℝ] E, ∀ u v, ⟪P u, P v⟫ = B u v := by
  let β : LinearMap.BilinForm ℝ E := B.toLinearMap₁₂
  have hβ : LinearMap.IsSymm (β : LinearMap.BilinForm ℝ E) := ⟨fun u v => hs u v⟩
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hβ
  let e := stdOrthonormalBasis ℝ E
  let P : E →ₗ[ℝ] E := b.constr ℝ fun i => √(B (b i) (b i)) • e i
  refine ⟨P.toContinuousLinearMap, fun u v => ?_⟩
  have h : (innerₗ E).compl₁₂ P P = β := b.ext fun i => b.ext fun j => by
    simp only [LinearMap.compl₁₂_apply, P, b.constr_basis, innerₗ_apply_apply, inner_smul_left,
      inner_smul_right, conj_trivial]
    rcases eq_or_ne i j with rfl | hij
    · have hpos := (hB (b i) (b.ne_zero i)).le
      rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one, ← Real.sqrt_mul hpos,
        Real.sqrt_mul_self hpos]
      rfl
    · rw [e.orthonormal.2 hij, mul_zero, mul_zero]
      exact (hb hij).symm
  exact LinearMap.congr_fun₂ h u v

/-- **Developing map.**  Near every point a metric of curvature `-1` is the pull-back of the
metric of the hyperboloid by a smooth map. -/
theorem exists_develop (h : Riemannian.IsMetricOn g U)
    (hK : ∀ y ∈ U, ∀ u v : E, LinearIndependent ℝ ![u, v] →
      Riemannian.sectionalCurvature g y u v = -1)
    {c : E} (hc : c ∈ U) :
    ∃ (V : Set E) (ψ : E → E), IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ ContDiff ℝ ∞ ψ ∧
      ∀ y ∈ V, ∀ u w,
        g y u w = HyperboloidCoord.metric (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y w) := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 h.isOpen c hc
  obtain ⟨T, hT, hT1, hTd⟩ := FlatPrimitive.exists_primitive (half_lt_self hR)
    ((contDiffOn_developForm h).mono hRU) fun y hy u v =>
      developForm_flat h (hRU hy) (hK y (hRU hy)) u v
  obtain ⟨P, hP⟩ := exists_linearMap_inner_eq (g c) (h.symm c) (h.pos c hc)
  set V := ball c (R / 2) with hV
  have hVU : V ⊆ U := (ball_subset_ball (by linarith)).trans hRU
  have hcV : c ∈ V := mem_ball_self (half_pos hR)
  let P' : ℝ × E →L[ℝ] ℝ × E := (ContinuousLinearMap.id ℝ ℝ).prodMap P
  let F : E → (ℝ × E) →L[ℝ] ℝ × E := fun y => P'.comp (T y)
  -- the primitive carries the form of the point to the Lorentz product
  let D : E → ℝ × E → ℝ × E → ℝ := fun y p q =>
    (F y p).1 * (F y q).1 - ⟪(F y p).2, (F y q).2⟫ - (p.1 * q.1 - g y p.2 q.2)
  let B : E → (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ := fun y =>
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp ((ContinuousLinearMap.fst ℝ ℝ E).comp (F y))
        ((ContinuousLinearMap.fst ℝ ℝ E).comp (F y)) -
      (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ).bilinearComp ((ContinuousLinearMap.snd ℝ ℝ E).comp (F y))
        ((ContinuousLinearMap.snd ℝ ℝ E).comp (F y)) -
      ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ E)
          (ContinuousLinearMap.fst ℝ ℝ E) -
        (g y).bilinearComp (ContinuousLinearMap.snd ℝ ℝ E) (ContinuousLinearMap.snd ℝ ℝ E))
  have hBD : ∀ y p q, B y p q = D y p q := fun y p q => rfl
  have hFd : ∀ y ∈ V, ∀ p, HasFDerivAt (fun z => F z p)
      ((F y).comp ((developForm g y).flip p)) y := fun y hy p => by
    refine (P'.hasFDerivAt.comp y
      ((hTd y hy).clm_apply (hasFDerivAt_const p y))).congr_fderiv ?_
    ext u <;> simp [F]
  have hDd : ∀ y ∈ V, ∀ p q, ∃ L : E →L[ℝ] ℝ, HasFDerivAt (fun z => D z p q) L y ∧
      ∀ v, L v = D y (developForm g y v p) q + D y p (developForm g y v q) := fun y hy p q => by
    have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
      ((h.contDiffAt (hVU hy)).differentiableAt (by simp)).hasFDerivAt
    have hd := (((hFd y hy p).fst.mul (hFd y hy q).fst).sub
      ((hFd y hy p).snd.inner ℝ (hFd y hy q).snd)).sub
      (((hgd.clm_apply (hasFDerivAt_const p.2 y)).clm_apply
        (hasFDerivAt_const q.2 y)).const_sub (p.1 * q.1))
    refine ⟨_, hd, fun v => ?_⟩
    have key : fderiv ℝ g y v p.2 q.2 =
        g y (Riemannian.christoffelCLM g y v p.2) q.2 +
          g y p.2 (Riemannian.christoffelCLM g y v q.2) := by
      simpa using Riemannian.fderiv_eq_christoffel h.symm
        (h.isInvertible (hVU hy)) v p.2 q.2
    simp only [D, developForm_apply, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, zero_apply, map_zero, zero_add, key, map_add, map_smul, h.symm y p.2 v]
    ring
  have hD0 : ∀ y ∈ V, ∀ p q, D y p q = 0 := by
    intro y hy p q
    obtain ⟨v, rfl⟩ : ∃ v, y = c + v := ⟨y - c, by abel⟩
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, c + t • v ∈ V := fun t ht => by
      simp only [hV, mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1] at hy ⊢
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2) hy
    have hBc : ContDiffOn ℝ ∞ B V := by
      refine contDiffOn_clm_apply.2 fun p => contDiffOn_clm_apply.2 fun q => ?_
      simp only [hBD, D]
      have hF : ∀ p, ContDiff ℝ ∞ fun z => F z p := fun p =>
        P'.contDiff.comp (hT.clm_apply contDiff_const)
      exact ((((hF p).fst.mul (hF q).fst).sub ((hF p).snd.inner ℝ (hF q).snd)).contDiffOn).sub
        (contDiffOn_const.sub (((h.contDiffOn.mono hVU).clm_apply contDiffOn_const).clm_apply
          contDiffOn_const))
    let b : ℝ → (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ := fun t => B (c + t • v)
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt b (deriv b t) t := fun t ht =>
      (DifferentiableAt.comp (g := B) (f := fun s : ℝ => c + s • v) t
        ((hBc.contDiffAt (isOpen_ball.mem_nhds (hseg t ht))).differentiableAt (by simp))
        (by fun_prop)).hasDerivAt
    have hb' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q, deriv b t p q =
        b t (developForm g (c + t • v) v p) q + b t p (developForm g (c + t • v) v q) := by
      intro t ht p q
      have h1 : HasDerivAt (fun s => D (c + s • v) p q) (deriv b t p q) t := by
        simpa [← hBD, b] using ((hb t ht).clm_apply (hasDerivAt_const t p)).clm_apply
          (hasDerivAt_const t q)
      obtain ⟨L, hL, hLv⟩ := hDd _ (hseg t ht) p q
      rw [hBD, hBD, ← hLv]
      have hline : HasDerivAt (fun s : ℝ => c + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add c
      exact h1.unique (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => c + s • v) t hL hline)
    obtain ⟨K, hK'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun t : ℝ => developForm g (c + t • v) v)
      (((((contDiffOn_developForm h).mono hVU).continuousOn.comp (by fun_prop)
        fun t ht => hseg t ht)).clm_apply continuousOn_const)
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 2 * max K 0)
      (f := b) (f' := deriv b) (fun t ht => (hb t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hb t (Ico_subset_Icc_self ht)).hasDerivWithinAt) ?_ ?_ 1
      (right_mem_Icc.2 zero_le_one)
    · have := congrArg (fun L : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ => L p q) hzero
      simpa [b, hBD] using this
    · refine ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext fun q => ?_
      simp [b, hBD, D, F, hT1, P', hP]
    · intro t ht
      have ht' := Ico_subset_Icc_self ht
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun p q => ?_
      rw [hb' t ht']
      refine (norm_add_le _ _).trans ?_
      set A := developForm g (c + t • v) v
      have hA : ‖A‖ ≤ max K 0 := (hK' t ht').trans (le_max_left _ _)
      calc ‖b t (A p) q‖ + ‖b t p (A q)‖ ≤
          ‖b t‖ * ‖A p‖ * ‖q‖ + ‖b t‖ * ‖p‖ * ‖A q‖ :=
            add_le_add ((b t).le_opNorm₂ _ _) ((b t).le_opNorm₂ _ _)
        _ ≤ ‖b t‖ * (max K 0 * ‖p‖) * ‖q‖ + ‖b t‖ * ‖p‖ * (max K 0 * ‖q‖) := by
            gcongr <;> exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
        _ = _ := by ring
  refine ⟨V, fun y => (F y (1, 0)).2, isOpen_ball, hcV, hVU,
    (P'.contDiff.comp (hT.clm_apply contDiff_const)).snd, fun y hy u w => ?_⟩
  have hd : ∀ u, fderiv ℝ (fun z => (F z (1, 0)).2) y u = (F y (0, u)).2 := fun u => by
    rw [((hFd y hy (1, 0)).snd).fderiv]
    simp [developForm_apply, -Riemannian.christoffelCLM_apply]
  have e1 := hD0 y hy (1, 0) (1, 0)
  have e2 := hD0 y hy (1, 0) (0, u)
  have e3 := hD0 y hy (1, 0) (0, w)
  have e4 := hD0 y hy (0, u) (0, w)
  simp only [D, map_zero, zero_apply, mul_zero, mul_one, sub_zero, zero_sub,
    real_inner_self_eq_norm_sq] at e1 e2 e3 e4
  rw [HyperboloidCoord.metric_apply, hd, hd]
  simp only []
  generalize hα : (F y (1, 0)).1 = α at *
  generalize hX : (F y (1, 0)).2 = X at *
  have hα0 : α ≠ 0 := fun hα0 => by
    rw [hα0] at e1
    nlinarith [sq_nonneg ‖X‖]
  rw [show (F y (0, u)).1 = ⟪X, (F y (0, u)).2⟫ / α by field_simp; linarith,
    show (F y (0, w)).1 = ⟪X, (F y (0, w)).2⟫ / α by field_simp; linarith] at e4
  have hα2 : 1 + ‖X‖ ^ 2 = α * α := by linarith
  rw [hα2]
  field_simp at e4 ⊢
  linarith

end Hyperbolic

end
