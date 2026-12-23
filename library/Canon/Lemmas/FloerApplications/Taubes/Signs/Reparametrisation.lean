/-
The normal operators of reparametrised curves correspond to each other.
-/
import Canon.Lemmas.EmbeddedContact.Index.Reparametrisation
import Canon.Lemmas.FloerApplications.Taubes.Frames.NormalPlanes
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv

/-!
# The normal operator of a reparametrised curve

A biholomorphic map of the closed surfaces that carries one holomorphic curve to another carries
normal sections to normal sections and forms of type `(0,1)` to forms of type `(0,1)`, and the
normal operators of the curves correspond to each other.

## Main definitions

* `FarFloer.Taubes.sectionEquiv`, `formEquiv`: sections and forms in the other parametrisation.

## Main results

* `FarFloer.Taubes.normalOperator_sectionEquiv`: the normal operators.
* `FarFloer.Taubes.exists_borderEquiv_reparametrisation`: admitted sections, right-hand sides and
  forms correspond.
-/

open Complex EmbeddedContact Filter Manifold3 Set Topology
open FarTopology.InstantonClosed (BorderEquiv)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} {v v' : Parametrisation M} {φ : v.Domain ≃ₜ v'.Domain}

theorem IsReparametrisation.symm (h : IsReparametrisation v v' φ) :
    IsReparametrisation v' v φ.symm where
  contMDiff := h.contMDiff_symm
  contMDiff_symm := h.contMDiff
  mem_punctures_iff w := not_iff_not.1 (h.mem_interior_iff w)
  map_eq _ hw := (h.map_eq_symm hw).symm

/-- The differentials of a biholomorphic map and its inverse. -/
theorem IsReparametrisation.mfderiv_comp_mfderiv (h : IsReparametrisation v v' φ) (z : v.Domain) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ z)).comp
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) = ContinuousLinearMap.id ℝ ℂ := by
  obtain ⟨c, hc0, hc, hc'⟩ := exists_hasMFDerivAt_symm h.contMDiff h.contMDiff_symm (φ z)
  rw [φ.symm_apply_apply] at hc'
  refine ContinuousLinearMap.ext fun a => ?_
  exact (congrArg (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ z))
    (DFunLike.congr_fun (hasMFDerivAt_real hc').mfderiv a)).trans
      ((DFunLike.congr_fun (hasMFDerivAt_real hc).mfderiv (c⁻¹ * a)).trans
        (mul_inv_cancel_left₀ hc0 a))

end EmbeddedContact

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

section Point

variable {v v' : Parametrisation M} {φ : v.Domain ≃ₜ v'.Domain} {w : v'.Domain} {c : ℂ}
  (h : IsReparametrisation v v' φ) (hw : w ∈ v'.interior)
  (hc : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) φ.symm w (c • ContinuousLinearMap.id ℂ ℂ))
  (hc' : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) φ (φ.symm w) (c⁻¹ • ContinuousLinearMap.id ℂ ℂ))
  {η : v.Domain → ℝ × Space} {η' : v'.Domain → ℝ × Space} (hη : η' =ᶠ[𝓝 w] η ∘ φ.symm)

include h hw hc hc'

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a reparametrised curve. -/
theorem curveDeriv_comp_symm (a : ℂ) :
    curveDeriv v' w a = curveDeriv v (φ.symm w) (c * a) :=
  pairDeriv_comp_symm hc hc' (h.map_eventuallyEq hw) a

include hη

/-- The derivative of a section along a reparametrised curve. -/
theorem alongDeriv_comp_symm (a : ℂ) :
    alongDeriv v' η' w a = alongDeriv v η (φ.symm w) (c * a) := by
  have hv := h.map_eventuallyEq hw
  let F (z : v.Domain) : Space := tangentCoordChange (𝓡 3) (v.map z).2 (v.map (φ.symm w)).2
    (v.map z).2 (η z).2
  have h1 := (hη.fun_comp Prod.fst).mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ))
  have h2 : (fun w' => tangentCoordChange (𝓡 3) (v'.map w').2 (v'.map w).2 (v'.map w').2
      (η' w').2) =ᶠ[𝓝 w] fun w' => F (φ.symm w') := by
    filter_upwards [hv, hη] with w' h3 h4
    rw [h3, h4, hv.self_of_nhds]
    rfl
  have h3 := h2.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, Space))
  exact Prod.ext
    ((DFunLike.congr_fun h1 a).trans (mfderiv_comp_symm (I := 𝓘(ℝ, ℝ)) hc hc' (fun z => (η z).1) a))
    ((DFunLike.congr_fun h3 a).trans (mfderiv_comp_symm (I := 𝓘(ℝ, Space)) hc hc' F a))

/-- The linearised equation along a reparametrised curve. -/
theorem linearisedEquation_comp_symm (a : ℂ) :
    linearisedEquation α J v' η' w a = linearisedEquation α J v η (φ.symm w) (c * a) := by
  have h1 := alongDeriv_comp_symm h hw hc hc' hη
  have h2 := curveDeriv_comp_symm h hw hc hc'
  have h3 (a : ℂ) : c * mulI a = mulI (c * a) := mul_left_comm _ _ _
  simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply, h1, h2, h3,
    h.map_eq_symm hw, hη.self_of_nhds, Function.comp_apply]

end Point

/-- Reparametrised curves have the same normal planes. -/
theorem normalPart_comp_symm (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {v v' : Parametrisation M} {φ : v.Domain ≃ₜ v'.Domain} (h : IsReparametrisation v v' φ)
    (hv : v.IsCurve α J) (hv' : v'.IsCurve α J) {w : v'.Domain} (hw : w ∈ v'.interior) :
    normalPart α J v' w = normalPart α J v (φ.symm w) := by
  obtain ⟨c, hc0, hc, hc'⟩ := exists_hasMFDerivAt_symm h.contMDiff h.contMDiff_symm w
  refine ContinuousLinearMap.ext fun e => ?_
  rw [normalPart_apply hα hJ (hv'.2.2.2.2.2.1 w hw) one_ne_zero,
    normalPart_apply hα hJ (hv.2.2.2.2.2.1 _ ((h.mem_interior_iff w).2 hw)) hc0,
    curveDeriv_comp_symm h hw hc hc', mul_one, h.map_eq_symm hw]

/-- The value of a form of type `(0,1)` at a complex multiple. -/
theorem apply_mul_eq {x : M} {f : ℂ →L[ℝ] ℝ × Space}
    (hf : ∀ a, f (I * a) = -complexStructure α J x (f a)) (c a : ℂ) :
    f (c * a) = complexLine α J x (f a) (starRingEnd ℂ c) := by
  have h1 : c * a = c.re • a + c.im • (I * a) := by
    rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im]
  rw [h1, map_add, map_smul, map_smul, hf, complexLine_apply]
  simp

section Forms

variable {ι : Type*} {u u' : ι → Parametrisation M} {k : ι} {φ : (u k).Domain ≃ₜ (u' k).Domain}
  [IsManifold 𝓘(ℂ) ω (u k).Domain] [IsManifold 𝓘(ℂ) ω (u' k).Domain]

/-- The derivative of a holomorphic map of surfaces is the product with a number. -/
theorem exists_hasMFDerivAt_real {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [TopologicalSpace D'] [ChartedSpace ℂ D'] {f : D → D'} {z : D}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    ∃ c : ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (c • ContinuousLinearMap.id ℝ ℂ) := by
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) f z
  refine ⟨L 1, hasMFDerivAt_real (hf.hasMFDerivAt.congr_mfderiv
    (ContinuousLinearMap.ext fun e : ℂ => ?_))⟩
  exact (congrArg L (mul_one e).symm).trans ((L.map_smul e 1).trans (mul_comm e (L 1)))

/-- A form of type `(0,1)` that is smooth in the charts of a surface is smooth in the charts of a
reparametrised surface. -/
theorem contMDiffOn_chartValue (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (h : IsReparametrisation (u k) (u' k) φ) {f : (u k).Domain → ℂ →L[ℝ] ℝ × Space}
    (hf : ∀ z₀ ∈ (u k).interior,
      let S := (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' (u k).interior
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w : ℂ => (chartValue u f z₀ w).1) S ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
        (fun w : ℂ => (⟨((u k).map ((chartAt ℂ z₀).symm w)).2, (chartValue u f z₀ w).2⟩ :
          TangentBundle (𝓡 3) M)) S)
    (hI : ∀ z ∈ (u k).interior, ∀ a, f z (I * a) = -complexStructure α J ((u k).map z).2 (f z a))
    (w₀ : (u' k).Domain) :
    let f' (w : (u' k).Domain) : ℂ →L[ℝ] ℝ × Space := (f (φ.symm w)).comp
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm w)
    let S := (chartAt ℂ w₀).target ∩ (chartAt ℂ w₀).symm ⁻¹' (u' k).interior
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w : ℂ => (chartValue u' f' w₀ w).1) S ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
        (fun w : ℂ => (⟨((u' k).map ((chartAt ℂ w₀).symm w)).2, (chartValue u' f' w₀ w).2⟩ :
          TangentBundle (𝓡 3) M)) S := by
  intro f' S
  have : T1Space (u k).Domain := ChartedSpace.t1Space ℂ _
  have : T1Space (u' k).Domain := ChartedSpace.t1Space ℂ _
  have hui : IsOpen (u k).interior := (u k).punctures.finite_toSet.isClosed.isOpen_compl
  have hui' : IsOpen (u' k).interior := (u' k).punctures.finite_toSet.isClosed.isOpen_compl
  let χ := chartAt ℂ w₀
  let v₁ : Parametrisation M := ⟨ℂ, ∅, fun ζ => (u' k).map (χ.symm ζ)⟩
  change IsSmoothAlong v₁ (chartValue u' f' w₀) S
  have hS : IsOpen S := χ.isOpen_inter_preimage_symm hui'
  refine isSmoothAlong_of_forall_exists fun ζ₀ hζ₀ => ?_
  let z₁ : (u k).Domain := φ.symm (χ.symm ζ₀)
  let e := chartAt ℂ z₁
  let H (ζ : ℂ) : (u k).Domain := φ.symm (χ.symm ζ)
  have hz₁ : z₁ ∈ (u k).interior := (h.mem_interior_iff _).2 hζ₀.2
  have hH : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω H χ.target :=
    h.contMDiff_symm.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℂ)))
  let W : Set ℂ := S ∩ (χ.target ∩ H ⁻¹' e.source)
  have hW : IsOpen W := hS.inter (hH.continuousOn.isOpen_inter_preimage χ.open_target e.open_source)
  let g (ζ : ℂ) : ℂ := e (H ζ)
  have hg : ContDiffOn ℂ ω g W := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chart (I := 𝓘(ℂ)) (x := z₁)).comp (hH.mono fun ζ hζ => hζ.2.1) fun ζ hζ => hζ.2.2)
  refine ⟨W, hW, ⟨hζ₀, hζ₀.1, mem_chart_source ℂ z₁⟩, ?_⟩
  have hv (ζ) (hζ : ζ ∈ W) : H ζ ∈ (u k).interior := (h.mem_interior_iff _).2 hζ.1.2
  have hgS : MapsTo g W (e.target ∩ e.symm ⁻¹' (u k).interior) := fun ζ hζ =>
    ⟨e.map_source hζ.2.2, by
      rw [mem_preimage, show e.symm (g ζ) = H ζ from e.left_inv hζ.2.2]; exact hv ζ hζ⟩
  -- the values in the chart of the first surface
  have h1 : IsSmoothAlong v₁ (fun ζ => chartValue u f z₁ (g ζ)) W := by
    have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g W :=
      ((hg.restrict_scalars ℝ).of_le le_top).contMDiffOn
    refine ⟨(hf z₁ hz₁).1.comp h2 hgS, ((hf z₁ hz₁).2.comp h2 hgS).congr fun ζ hζ => ?_⟩
    have h3 : (v₁.map ζ).2 = ((u k).map (e.symm (g ζ))).2 := by
      rw [show e.symm (g ζ) = H ζ from e.left_inv hζ.2.2]
      exact congrArg Prod.snd (h.map_eq_symm hζ.1.2)
    rw [h3]
    rfl
  have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun ζ => starRingEnd ℂ (deriv g ζ)) W :=
    conjCLE.contDiff.comp_contDiffOn (((hg.deriv_of_isOpen hW le_top).restrict_scalars ℝ).of_le
      le_top) |>.contMDiffOn
  refine (h1.complexLine hα hJ hW h2).congr fun ζ hζ => ?_
  have hW' := hW.mem_nhds hζ
  obtain ⟨a, ha⟩ := exists_hasMFDerivAt_real
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ w₀) hζ.1.1)
  obtain ⟨b, hb⟩ := exists_hasMFDerivAt_real
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ z₁) (hgS hζ).1)
  obtain ⟨c, hc⟩ := exists_hasMFDerivAt_real
    ((h.contMDiff_symm (χ.symm ζ)).mdifferentiableAt (by simp))
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g ζ (deriv g ζ • ContinuousLinearMap.id ℝ ℂ) := by
    refine ((((hg.contDiffAt hW').differentiableAt (by simp)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).congr_fderiv ?_).hasMFDerivAt
    exact ContinuousLinearMap.ext fun x => mul_comm x (deriv g ζ)
  have h3 : c * (a * 1) = b * (deriv g ζ * 1) := by
    have h4 := (hb.comp ζ hd).congr_of_eventuallyEq (f₁ := H) (by
      filter_upwards [hW'] with ζ' hζ'
      exact (e.left_inv hζ'.2.2).symm)
    exact DFunLike.congr_fun (hasMFDerivAt_unique (hc.comp ζ ha) h4) (1 : ℂ)
  have h4 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (χ.symm ζ))
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ.symm ζ (1 : ℂ)) = c * (a * 1) :=
    (DFunLike.congr_fun hc.mfderiv _).trans
      (congrArg (c * ·) (DFunLike.congr_fun ha.mfderiv (1 : ℂ)))
  have h5 : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (g ζ) (1 : ℂ)) = b * 1 :=
    DFunLike.congr_fun hb.mfderiv (1 : ℂ)
  have h6 : e.symm (g ζ) = H ζ := e.left_inv hζ.2.2
  have h7 : (v₁.map ζ).2 = ((u k).map (H ζ)).2 := congrArg Prod.snd (h.map_eq_symm hζ.1.2)
  refine (congrArg (f (H ζ)) (h4.trans (h3.trans ?_))).trans
    ((apply_mul_eq (hI (H ζ) (hv ζ hζ)) (deriv g ζ) (b * 1)).trans ?_)
  · ring
  · rw [h7]
    exact congrArg (fun x => complexLine α J ((u k).map (H ζ)).2 x _)
      (congrArg₂ (fun z a => f z a) h6.symm h5.symm)

end Forms

variable {ι : Type*} {u u' : ι → Parametrisation M} {φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain}

/-- Sections along reparametrised surfaces. -/
def sectionEquiv (φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain) :
    SectionAlong u ≃ₗ[ℝ] SectionAlong u' where
  toFun η k w := η k ((φ k).symm w)
  invFun η k z := η k (φ k z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv η := funext fun k => funext fun z => congrArg (η k) ((φ k).symm_apply_apply z)
  right_inv η := funext fun k => funext fun w => congrArg (η k) ((φ k).apply_symm_apply w)

/-- Forms along reparametrised surfaces. -/
def formEquiv (hφ : ∀ k, IsReparametrisation (u k) (u' k) (φ k)) :
    FormAlong u ≃ₗ[ℝ] FormAlong u' where
  toFun f k w := (f k ((φ k).symm w)).comp
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ k).symm w)
  invFun f k z := (f k (φ k z)).comp (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ k) z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun k => funext fun z =>
    (congrArg₂ ContinuousLinearMap.comp (congrArg (f k) ((φ k).symm_apply_apply z))
      ((hφ k).mfderiv_comp_mfderiv z)).trans (ContinuousLinearMap.comp_id _)
  right_inv f := funext fun k => funext fun w =>
    (congrArg₂ ContinuousLinearMap.comp (congrArg (f k) ((φ k).apply_symm_apply w))
      ((hφ k).symm.mfderiv_comp_mfderiv w)).trans (ContinuousLinearMap.comp_id _)

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : ∀ k, (u k).IsCurve α J)
  (hu' : ∀ k, (u' k).IsCurve α J) (hφ : ∀ k, IsReparametrisation (u k) (u' k) (φ k))
include hα hJ hu hu' hφ

/-- The normal equation along reparametrised curves. -/
theorem normalEquation_comp_symm {η : SectionAlong u} {η' : SectionAlong u'}
    (hη : ∀ k, ∀ w ∈ (u' k).interior, η' k w = η k ((φ k).symm w)) :
    normalEquation α J u' η' = formEquiv hφ (normalEquation α J u η) := by
  funext k w
  have : T1Space (u' k).Domain := ChartedSpace.t1Space ℂ _
  by_cases hw : w ∈ (u' k).punctures
  · have h1 : (φ k).symm w ∈ (u k).punctures := by
      rwa [← (hφ k).mem_punctures_iff, (φ k).apply_symm_apply]
    exact (if_pos hw).trans ((congrArg (ContinuousLinearMap.comp · _) (if_pos h1)).trans
      (ContinuousLinearMap.zero_comp _)).symm
  · have h1 : (φ k).symm w ∉ (u k).punctures := ((hφ k).mem_interior_iff w).2 hw
    obtain ⟨c, hc0, hc, hc'⟩ := exists_hasMFDerivAt_symm (hφ k).contMDiff (hφ k).contMDiff_symm w
    have h2 : η' k =ᶠ[𝓝 w] η k ∘ (φ k).symm := by
      filter_upwards [(u' k).punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hw] with y hy
      exact hη k y hy
    refine (if_neg hw).trans ((congrArg (ContinuousLinearMap.comp · _) (if_neg h1)).trans ?_).symm
    refine ContinuousLinearMap.ext fun a => ?_
    have h3 := linearisedEquation_comp_symm (α := α) (J := J) (hφ k) hw hc hc' h2 a
    rw [normalPart_comp_symm hα hJ (hφ k) (hu k) (hu' k) hw, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h3]
    exact congrArg (fun a => normalPart α J (u k) ((φ k).symm w)
      (linearisedEquation α J (u k) (η k) ((φ k).symm w) a))
        (DFunLike.congr_fun (hasMFDerivAt_real hc).mfderiv a)

/-- Admitted sections correspond. -/
theorem sectionEquiv_mem_normalSections {η : SectionAlong u} (hη : η ∈ normalSections α J u) :
    sectionEquiv φ η ∈ normalSections α J u' := by
  intro k
  obtain ⟨h0, h1, h2, h3, ⟨δ, hδ, C, h4⟩, h5⟩ := hη k
  have hi (w) (hw : w ∈ (u' k).interior) : (φ k).symm w ∈ (u k).interior :=
    ((hφ k).mem_interior_iff w).2 hw
  have hm (w) (hw : w ∈ (u' k).interior) := (hφ k).map_eq_symm hw
  have hs := (contMDiff_of_holomorphic (hφ k).contMDiff_symm).contMDiffOn (s := (u' k).interior)
  refine ⟨fun w hw => h0 _ (((hφ k).symm.mem_punctures_iff w).2 hw), h1.comp hs hi,
    (h2.comp hs hi).congr fun w hw => ?_, fun w hw => ?_, ⟨δ, hδ, C, fun w hw h => ?_⟩,
    fun ε hε => (h5 ε hε).imp fun C h6 w hw h => ?_⟩
  · rw [hm w hw]
    rfl
  · rw [normalPart_comp_symm hα hJ (hφ k) (hu k) (hu' k) hw]
    exact h3 _ (hi w hw)
  · rw [hm w hw] at h ⊢
    exact h4 _ (hi w hw) h
  · rw [hm w hw] at h ⊢
    exact h6 _ (hi w hw) h

/-- Admitted forms correspond. -/
theorem formEquiv_mem_normalTargets {f : FormAlong u} (hf : f ∈ normalTargets α J u) :
    formEquiv hφ f ∈ normalTargets α J u' := by
  intro k
  obtain ⟨h0, h1, h3, ⟨δ, hδ, C, h4⟩, h5⟩ := hf k
  have := (hu k).2.2.2.1
  have := (hu' k).2.2.2.1
  have hi (w) (hw : w ∈ (u' k).interior) : (φ k).symm w ∈ (u k).interior :=
    ((hφ k).mem_interior_iff w).2 hw
  have hm (w) (hw : w ∈ (u' k).interior) := (hφ k).map_eq_symm hw
  have hd (w) : ∃ c : ℂ, (∀ a, formEquiv hφ f k w a = f k ((φ k).symm w) (c * a)) ∧
      (w ∈ (u' k).interior →
        ∀ a, curveDeriv (u' k) w a = curveDeriv (u k) ((φ k).symm w) (c * a)) := by
    obtain ⟨c, hc0, hc, hc'⟩ := exists_hasMFDerivAt_symm (hφ k).contMDiff (hφ k).contMDiff_symm w
    exact ⟨c, fun a => congrArg (f k ((φ k).symm w))
      (DFunLike.congr_fun (hasMFDerivAt_real hc).mfderiv a), fun hw =>
        curveDeriv_comp_symm (hφ k) hw hc hc'⟩
  refine ⟨fun w hw => ?_, fun w₀ _ => contMDiffOn_chartValue hα hJ (hφ k) h1
    (fun z hz a => (h3 z hz a).2) w₀, fun w hw a => ?_, ⟨δ, hδ, C, fun w hw a h => ?_⟩,
    fun ε hε => (h5 ε hε).imp fun C h6 w hw a h => ?_⟩
  · exact (congrArg (ContinuousLinearMap.comp · _) (h0 _ (((hφ k).symm.mem_punctures_iff w).2
      hw))).trans (ContinuousLinearMap.zero_comp _)
  · obtain ⟨c, hc, -⟩ := hd w
    rw [normalPart_comp_symm hα hJ (hφ k) (hu k) (hu' k) hw, hc, hc, mul_left_comm, hm w hw]
    exact h3 _ (hi w hw) _
  · obtain ⟨c, hc, hc'⟩ := hd w
    rw [hm w hw] at h ⊢
    rw [hc, hc' hw]
    exact h4 _ (hi w hw) _ h
  · obtain ⟨c, hc, hc'⟩ := hd w
    rw [hm w hw] at h ⊢
    rw [hc, hc' hw]
    exact h6 _ (hi w hw) _ h

omit hα hJ hu hu' in
/-- The structure on forms along reparametrised surfaces. -/
theorem rotateForm_formEquiv {f : FormAlong u} (hf : ∀ k, ∀ z ∈ (u k).punctures, f k z = 0) :
    rotateForm α J u' (formEquiv hφ f) = formEquiv hφ (rotateForm α J u f) := by
  funext k w
  by_cases hw : w ∈ (u' k).punctures
  · have h1 : formEquiv hφ f k w = 0 := (congrArg (ContinuousLinearMap.comp · _)
      (hf k _ (((hφ k).symm.mem_punctures_iff w).2 hw))).trans (ContinuousLinearMap.zero_comp _)
    have h2 : rotateForm α J u f k ((φ k).symm w) = 0 := by
      rw [rotateForm, hf k _ (((hφ k).symm.mem_punctures_iff w).2 hw),
        ContinuousLinearMap.comp_zero]
    exact (congrArg _ h1).trans ((ContinuousLinearMap.comp_zero _).trans
      ((congrArg (ContinuousLinearMap.comp · _) h2).trans (ContinuousLinearMap.zero_comp _)).symm)
  · rw [rotateForm, (hφ k).map_eq_symm hw]
    rfl

omit hα hJ hu hu' in
/-- The structure on sections along reparametrised surfaces. -/
theorem rotateSection_sectionEquiv (η : SectionAlong u) (k : ι) {w : (u' k).Domain}
    (hw : w ∈ (u' k).interior) :
    rotateSection α J u' (sectionEquiv φ η) k w = rotateSection α J u η k ((φ k).symm w) := by
  rw [rotateSection, (hφ k).map_eq_symm hw]
  rfl

/-- The normal operator along reparametrised curves. -/
theorem normalOperator_sectionEquiv (b : (k : ι) → (u' k).Domain → ℝ) (η : SectionAlong u) :
    normalOperator α J u' b (sectionEquiv φ η) =
      formEquiv hφ (normalOperator α J u (fun k z => b k (φ k z)) η) := by
  have h1 := normalEquation_comp_symm hα hJ hu hu' hφ (η := η) (η' := sectionEquiv φ η)
    fun _ _ _ => rfl
  have h2 := normalEquation_comp_symm hα hJ hu hu' hφ (η := rotateSection α J u η)
    (η' := rotateSection α J u' (sectionEquiv φ η)) fun k w hw =>
      rotateSection_sectionEquiv hφ η k hw
  have h3 := rotateForm_formEquiv (α := α) (J := J) hφ
    (f := normalEquation α J u (rotateSection α J u η)) fun k z hz => if_pos hz
  funext k w
  rw [normalOperator, h1, h2, h3]
  refine ContinuousLinearMap.ext fun a => ?_
  change _ = normalOperator α J u (fun k z => b k (φ k z)) η k ((φ k).symm w) _
  rw [normalOperator, (φ k).apply_symm_apply]
  rfl

/-- **Reparametrised curves** have the same normal sections, forms of type `(0,1)` and normal
operators. -/
theorem exists_borderEquiv_reparametrisation :
    ∃ E : BorderEquiv (normalSections α J u) (normalTargets α J u) (normalForms u)
        (normalSections α J u') (normalTargets α J u') (normalForms u'),
      (∀ η k z, E.unknown η k (φ k z) = η k z) ∧
      (∀ f k z, (E.rhs f k (φ k z)).comp
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ k) z) = f k z) ∧
      (∀ b η, normalOperator α J u' b (E.unknown η) =
        E.rhs (normalOperator α J u (fun k z => b k (φ k z)) η)) ∧
      (∀ η ∈ normalSections α J u,
        E.unknown (rotateSection α J u η) = rotateSection α J u' (E.unknown η)) ∧
      (∀ f ∈ normalTargets α J u, E.rhs (rotateForm α J u f) = rotateForm α J u' (E.rhs f)) ∧
      E.unknown (translationField α J u) = translationField α J u' := by
  have hφ' := fun k => (hφ k).symm
  refine ⟨{
    unknown := sectionEquiv φ
    rhs := formEquiv hφ
    mem_unknown := fun η => ⟨fun h => (sectionEquiv φ).symm_apply_apply η ▸
      sectionEquiv_mem_normalSections hα hJ hu' hu hφ' h,
      sectionEquiv_mem_normalSections hα hJ hu hu' hφ⟩
    mem_rhs := fun f => ⟨fun h => (formEquiv hφ).symm_apply_apply f ▸
      formEquiv_mem_normalTargets hα hJ hu' hu hφ' h, formEquiv_mem_normalTargets hα hJ hu hu' hφ⟩
    mem_form := fun q => ⟨fun ⟨k, w, hw, l, h⟩ => ⟨k, (φ k).symm w,
      ((hφ k).mem_interior_iff w).2 hw, l, funext fun η => ?_⟩, ?_⟩ },
    fun η k z => congrArg (η k) ((φ k).symm_apply_apply z),
    fun f k z => congrFun (congrFun ((formEquiv hφ).symm_apply_apply f) k) z,
    normalOperator_sectionEquiv hα hJ hu hu' hφ, fun η hη => funext fun k => funext fun w => ?_,
    fun f hf => (rotateForm_formEquiv hφ fun k => (hf k).1).symm,
    funext fun k => funext fun w => ?_⟩
  · exact (congrArg q ((sectionEquiv φ).symm_apply_apply η).symm).trans
      (congrFun h (sectionEquiv φ η))
  · rintro ⟨k, z, hz, l, rfl⟩
    exact ⟨k, φ k z, ((hφ k).apply_mem_interior_iff z).2 hz, l, rfl⟩
  · by_cases hw : w ∈ (u' k).punctures
    · have h1 : η k ((φ k).symm w) = 0 := (hη k).1 _ (((hφ k).symm.mem_punctures_iff w).2 hw)
      have h2 (x : M) : complexStructure α J x (η k ((φ k).symm w)) = 0 := by rw [h1, map_zero]
      exact (h2 _).trans (h2 _).symm
    · exact (rotateSection_sectionEquiv hφ η k hw).symm
  · by_cases hw : w ∈ (u' k).punctures
    · exact (if_pos (((hφ k).symm.mem_punctures_iff w).2 hw)).trans (if_pos hw).symm
    · refine (if_neg (((hφ k).mem_interior_iff w).2 hw)).trans (Eq.trans ?_ (if_neg hw).symm)
      rw [normalPart_comp_symm hα hJ (hφ k) (hu k) (hu' k) hw]

end FarFloer.Taubes
