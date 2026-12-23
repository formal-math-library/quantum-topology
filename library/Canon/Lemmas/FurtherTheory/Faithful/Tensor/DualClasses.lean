/-
The dual classes of a frame of twisted one-forms are holomorphic in the parameters.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Gram

/-!
# The dual classes of a frame

The classes dual to a frame of twisted holomorphic one-forms are covariantly constant along the
conjugate directions, so their products for an invariant bilinear form are holomorphic in the
parameters.

## Main results

* `FurtherTheory.Faithful.FormFrame.cderiv_dual`
* `FurtherTheory.Faithful.FormFrame.cderiv_integral_dual`: integrals of the products.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ContDiff MatrixGroups InnerProduct ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful.FormFrame

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E}
  {κ : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (F : FormFrame ι U κ V W) {s : E} {p : E × ℂ}

omit [FiniteDimensional ℝ E] in
/-- The Gram operator is self-adjoint. -/
theorem adjoint_gram (hχ : IsCutoff ι χ) (hs : s ∈ U) : (F.gram χ s)† = F.gram χ s := by
  have hc : ContinuousOn (fun z => F.frame (s, z) ∘L (F.frame (s, z))†) upperHalfPlaneSet :=
    (F.continuousOn_frame hs).clm_comp
      ((adjointReal V W).continuous.comp_continuousOn (F.continuousOn_frame hs))
  refine ((adjointReal W W).integral_comp_comm (integrable_cutoff hχ hc)).symm.trans
    (integral_congr_ae (Eventually.of_forall fun z => ?_))
  simp only [map_smul, adjointReal_apply, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- **The dual classes are covariantly constant** along the conjugate directions. -/
theorem cderiv_dual (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) (i : κ)
    (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    cderiv (paramVector (conjVector (F.vec i))) (F.dual χ) p = F.connBar i p ∘L F.dual χ p := by
  obtain ⟨s, z⟩ := p
  set N : E → W →L[ℂ] W := fun s => Ring.inverse (F.gram χ s) with hN
  set G := F.christoffel χ i s with hG
  have hf := (F.contDiffOn_frame.contDiffAt (F.isOpen_prod.mem_nhds hp)).differentiableAt (by simp)
  have hNd := ((F.contDiffOn_inverse_gram h hχ).contDiffAt
    (F.isOpen.mem_nhds hp.1)).differentiableAt (by simp)
  have hgd := ((F.contDiffOn_gram hχ).contDiffAt (F.isOpen.mem_nhds hp.1)).differentiableAt
    (by simp)
  have h1 : ∀ r ∈ U, F.gram χ r ∘L N r = ContinuousLinearMap.id ℂ W := fun r hr =>
    Ring.mul_inverse_cancel _ (F.isUnit_gram h hχ hr)
  have h2 : N s ∘L F.gram χ s = ContinuousLinearMap.id ℂ W :=
    Ring.inverse_mul_cancel _ (F.isUnit_gram h hχ hp.1)
  -- the derivative of the Gram operator and of its inverse
  have h3 : cderiv (conjVector (F.vec i)) (F.gram χ) s = F.gram χ s ∘L G† := by
    have e := cderiv_adjoint (ξ := conjVector (F.vec i)) hgd
    rw [conjVector_conjVector, F.cderiv_gram h hχ i hp.1, ContinuousLinearMap.adjoint_comp,
      F.adjoint_gram hχ hp.1, cderiv_congr (eventually_of_mem (F.isOpen.mem_nhds hp.1)
        fun r hr => F.adjoint_gram hχ hr)] at e
    exact e
  have h4 : cderiv (conjVector (F.vec i)) N s = -(G† ∘L N s) := by
    have e := cderiv_comp (ξ := conjVector (F.vec i)) hgd hNd
    rw [cderiv_congr (eventually_of_mem (F.isOpen.mem_nhds hp.1) h1), cderiv_const, h3] at e
    have e' := congrArg (N s ∘L ·) e
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_add] at e'
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, h2,
      ← ContinuousLinearMap.comp_assoc, h2, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.id_comp] at e'
    exact eq_neg_of_add_eq_zero_right e'.symm
  have h5 := F.covForms_eq h hχ i hp.1 hp.2
  rw [covForms, ← eq_sub_iff_add_eq] at h5
  have hNd' : DifferentiableAt ℝ (fun p : E × ℂ => Ring.inverse (F.gram χ p.1)) (s, z) :=
    hNd.comp (s, z) differentiableAt_fst
  have hfd : DifferentiableAt ℝ (fun p => (F.frame p)†) (s, z) :=
    (adjointReal V W).differentiableAt.comp _ hf
  have h6 := cderiv_paramVector (ξ := conjVector (F.vec i)) hNd'
  unfold dual
  rw [cderiv_comp hfd hNd', h6, h4, cderiv_adjoint hf, conjVector_paramVector,
    conjVector_conjVector, h5, map_sub, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, connBar]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc]
  abel

/-- **Products of the dual classes** for an invariant bilinear form are holomorphic in the
parameters. -/
theorem cderiv_dual_dual (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) (i : κ)
    {β : V →L[ℂ] V →L[ℂ] ℂ} (hβ : ∀ x y, β (F.connBar i p x) y + β x (F.connBar i p y) = 0)
    (hp : p ∈ U ×ˢ upperHalfPlaneSet) (a b : W) :
    cderiv (paramVector (conjVector (F.vec i))) (fun p => β (F.dual χ p a) (F.dual χ p b)) p =
      0 := by
  have hd := ((F.contDiffOn_dual h hχ).contDiffAt (F.isOpen_prod.mem_nhds hp)).differentiableAt
    (by simp)
  have hv : ∀ a v, DifferentiableAt ℝ (fun p => F.dual χ p a) p ∧
      fderiv ℝ (fun p => F.dual χ p a) p v = fderiv ℝ (F.dual χ) p v a := fun a v => by
    have e := ((ContinuousLinearMap.apply ℂ V a).restrictScalars ℝ).hasFDerivAt.comp p
      hd.hasFDerivAt
    exact ⟨e.differentiableAt, congrArg (fun L : E × ℂ →L[ℝ] V => L v) e.fderiv⟩
  have hb : ∀ v, fderiv ℝ (fun p => β (F.dual χ p a) (F.dual χ p b)) p v =
      β (F.dual χ p a) (fderiv ℝ (F.dual χ) p v b) + β (fderiv ℝ (F.dual χ) p v a) (F.dual χ p b) :=
    fun v => by
    have e := (β.bilinearRestrictScalars ℝ).hasFDerivAt_of_bilinear (hv a v).1.hasFDerivAt
      (hv b v).1.hasFDerivAt
    refine (congrArg (fun L : E × ℂ →L[ℝ] ℂ => L v) e.fderiv).trans ?_
    simp [(hv _ v).2]
  have e := F.cderiv_dual h hχ i hp
  have ea := DFunLike.congr_fun e a
  have eb := DFunLike.congr_fun e b
  simp only [cderiv, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply] at ea eb
  rw [← hβ (F.dual χ p a) (F.dual χ p b), ← ea, ← eb, cderiv, hb, hb]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- **Integrals of products of the dual classes** are holomorphic in the parameters. -/
theorem cderiv_integral_dual (h : IsProperCocompact ι) (hχ : IsCutoff ι χ) (i : κ)
    {β : V →L[ℂ] V →L[ℂ] ℂ} (hs : s ∈ U) (hβ : ∀ z ∈ upperHalfPlaneSet, ∀ x y,
      β (F.connBar i (s, z) x) y + β x (F.connBar i (s, z) y) = 0) {ν : ℂ → ℂ}
    (hν : ContDiffOn ℝ ∞ ν upperHalfPlaneSet) (a b : W) :
    ContDiffOn ℝ ∞ (fun s => ∫ z, χ z • (ν z * β (F.dual χ (s, z) a) (F.dual χ (s, z) b))) U ∧
      cderiv (conjVector (F.vec i))
        (fun s => ∫ z, χ z • (ν z * β (F.dual χ (s, z) a) (F.dual χ (s, z) b))) s = 0 := by
  have h0 : ContDiffOn ℝ ∞ (fun p : E × ℂ => β (F.dual χ p a) (F.dual χ p b))
      (U ×ˢ upperHalfPlaneSet) := by
    have hv : ∀ a, ContDiffOn ℝ ∞ (fun p => F.dual χ p a) (U ×ˢ upperHalfPlaneSet) := fun a =>
      ((ContinuousLinearMap.apply ℂ V a).restrictScalars ℝ).contDiff.comp_contDiffOn
        (F.contDiffOn_dual h hχ)
    exact (β.bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff.comp_contDiffOn
      ((hv a).prodMk (hv b))
  have h1 : ContDiffOn ℝ ∞ (fun p : E × ℂ => ν p.2 * β (F.dual χ p a) (F.dual χ p b))
      (U ×ˢ upperHalfPlaneSet) := (hν.comp contDiffOn_snd fun p hp => hp.2).mul h0
  refine ⟨contDiffOn_integral_cutoff hχ F.isOpen h1, ?_⟩
  rw [cderiv_integral hχ F.isOpen h1 hs]
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans (integral_zero _ _)
  by_cases hz : z ∈ upperHalfPlaneSet
  · have hn := F.isOpen_prod.mem_nhds (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)
    have hd := (h0.contDiffAt hn).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (fun r => β (F.dual χ (r, z) a) (F.dual χ (r, z) b)) s :=
      DifferentiableAt.comp (g := fun p => β (F.dual χ p a) (F.dual χ p b)) (f := fun r => (r, z)) s
        hd (by fun_prop)
    have e := F.cderiv_dual_dual h hχ i (hβ z hz) ⟨hs, hz⟩ a b
    rw [cderiv_paramVector hd] at e
    rw [cderiv_paramVector ((h1.contDiffAt hn).differentiableAt (by simp))]
    refine (congrArg (χ z • ·) ((cderiv_const_smul (ν z) hd').trans ?_)).trans (smul_zero _)
    rw [e, smul_zero]
  · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)]

end FurtherTheory.Faithful.FormFrame
