/-
Complex structures of surfaces pulled back to the plane.
-/
import Canon.Geometry.Manifold.SurfaceComplexStructure
import Canon.Lemmas.Kleinian.Uniformisation.DilatationTensor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex structures of surfaces pulled back to the plane

Let `q` be a smooth map of an open set of the plane to a surface with bijective differential and
`J` a complex structure of the surface.  The field `dq⁻¹ ∘ J ∘ dq` is a smooth field of complex
structures of the plane.  Where it turns in the positive sense it has a dilatation `μ`; the maps
holomorphic for `J`, read through `q`, are the maps of dilatation `μ`, and a map `p` with
`p ∘ R = q` is holomorphic into the surface exactly where `R` has the dilatation `μ`.

## Main definitions

* `Kleinian.Uniformisation.pullTensor`: the field `dq⁻¹ ∘ J ∘ dq`.

## Main results

* `contDiffOn_pullTensor`: it is smooth.
* `intertwines_iff_comp`: holomorphic maps from the plane to the surface.
* `pullTensor_deck`: invariance under holomorphic deck maps.
-/

open Bundle Complex Filter Set Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

namespace Kleinian.Uniformisation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {X : Surface.ComplexStructure ℂ S} {q : ℂ → S} {U : Set ℂ} {z : ℂ}

/-- The differential of a map of the plane to the surface, as a map of the model plane. -/
def planeDeriv (q : ℂ → S) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q z

/-- The differential of a map of the surface to the plane, as a map of the model plane. -/
def surfaceDeriv (φ : S → ℂ) (x : S) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x

/-- The endomorphism of the model plane given by the complex structure at a point. -/
def structureAt (X : Surface.ComplexStructure ℂ S) (x : S) : ℂ →L[ℝ] ℂ :=
  X.J x

/-- The complex structure of the surface pulled back to the plane by `q`. -/
def pullTensor (X : Surface.ComplexStructure ℂ S) (q : ℂ → S) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (planeDeriv q z).inverse.comp ((structureAt X (q z)).comp (planeDeriv q z))

/-- The square of a complex structure is `-1`. -/
theorem structureAt_sq (X : Surface.ComplexStructure ℂ S) (x : S) (v : ℂ) :
    structureAt X x (structureAt X x v) = -v :=
  congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x => L v) (X.J_comp_J x)

/-- A bijective real-linear map of the plane is invertible. -/
theorem isInvertible_of_bijective {L : ℂ →L[ℝ] ℂ} (h : Function.Bijective L) :
    L.IsInvertible :=
  ⟨(LinearEquiv.ofBijective (L : ℂ →ₗ[ℝ] ℂ) h).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- The defining property of the pulled-back field. -/
theorem planeDeriv_pullTensor (hb : Function.Bijective (planeDeriv q z)) (v : ℂ) :
    planeDeriv q z (pullTensor X q z v) = structureAt X (q z) (planeDeriv q z v) := by
  simp [pullTensor, (isInvertible_of_bijective hb).self_apply_inverse]

/-- The square of the pulled-back field is `-1`. -/
theorem pullTensor_sq (hb : Function.Bijective (planeDeriv q z)) (v : ℂ) :
    pullTensor X q z (pullTensor X q z v) = -v :=
  hb.1 (by rw [planeDeriv_pullTensor hb, planeDeriv_pullTensor hb, structureAt_sq, map_neg])

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The chain rule for a map of the plane into the surface followed by one to the plane. -/
theorem fderiv_comp_eq {φ : S → ℂ} (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (q z))
    (hq : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q z) (v : ℂ) :
    fderiv ℝ (φ ∘ q) z v = surfaceDeriv φ (q z) (planeDeriv q z v) := by
  have h := mfderiv_comp_apply z hφ hq v
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- The pulled-back field is smooth. -/
theorem contDiffOn_pullTensor (hU : IsOpen U) (hq : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q U)
    (hb : ∀ z ∈ U, Function.Bijective (planeDeriv q z)) :
    ContDiffOn ℝ ∞ (pullTensor X q) U := by
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  set e := chartAt ℂ (q z₀)
  set triv := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : S → Type _) (q z₀)
  -- the structure in the chart
  set Jc : S → ℂ →L[ℝ] ℂ := fun x =>
    ((triv.continuousLinearMapAt ℝ x).comp ((X.J x).comp (triv.symmL ℝ x)) : ℂ →L[ℝ] ℂ) with hJc
  have hJ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ Jc (q z₀) := by
    refine ((contMDiffAt_section (q z₀)).1 (X.contMDiff_J (q z₀))).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun x => by
      simp only [hJc, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
      rfl
  have hN : U ∩ q ⁻¹' e.source ∈ 𝓝 z₀ :=
    (hq.continuousOn.isOpen_inter_preimage hU e.open_source).mem_nhds ⟨hz₀, mem_chart_source ℂ _⟩
  have hqAt : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q z := fun z hz =>
    hq.contMDiffAt (hU.mem_nhds hz)
  have hf : ∀ z ∈ U ∩ q ⁻¹' e.source, ContDiffAt ℝ ∞ (e ∘ q) z := fun z hz =>
    contMDiffAt_iff_contDiffAt.1 (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
      (e.open_source.mem_nhds hz.2)).comp z (hqAt z hz.1))
  set D : ℂ → ℂ →L[ℝ] ℂ := fderiv ℝ (e ∘ q)
  -- the differential in the chart
  have hD : ∀ z ∈ U ∩ q ⁻¹' e.source, ∀ v,
      D z v = triv.continuousLinearMapAt ℝ (q z) (planeDeriv q z v) := by
    intro z hz v
    rw [show D z v = _ from fderiv_comp_eq (φ := e)
      (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
        (e.open_source.mem_nhds hz.2)).mdifferentiableAt (by simp))
      ((hqAt z hz.1).mdifferentiableAt (by simp)) v,
      TangentBundle.continuousLinearMapAt_trivializationAt hz.2]
    simp only [surfaceDeriv, extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv]
    rfl
  have hinvDF : ∀ z ∈ U ∩ q ⁻¹' e.source, (D z).IsInvertible := by
    intro z hz
    have hzb : q z ∈ triv.baseSet := by simpa [triv] using hz.2
    refine isInvertible_of_bijective ?_
    rw [show (D z : ℂ → ℂ) = (triv.continuousLinearEquivAt ℝ (q z) hzb) ∘ planeDeriv q z from
      funext fun v => (hD z hz v).trans
        (congrFun (triv.coe_continuousLinearEquivAt_eq hzb).symm _)]
    exact (triv.continuousLinearEquivAt ℝ (q z) hzb).bijective.comp (hb z hz.1)
  have hz₀N : z₀ ∈ U ∩ q ⁻¹' e.source := ⟨hz₀, mem_chart_source ℂ _⟩
  have hDs : ContDiffAt ℝ ∞ D z₀ := (hf z₀ hz₀N).fderiv_right (by simp)
  have hinv : ContDiffAt ℝ ∞ (fun z => (D z).inverse) z₀ :=
    ((hinvDF z₀ hz₀N).contDiffAt_map_inverse).comp z₀ hDs
  have hJq : ContDiffAt ℝ ∞ (fun z => Jc (q z)) z₀ :=
    contMDiffAt_iff_contDiffAt.1 (hJ.comp z₀ (hqAt z₀ hz₀))
  refine (hinv.clm_comp (hJq.clm_comp hDs)).congr_of_eventuallyEq ?_
  filter_upwards [hN] with z hz
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨L, hL⟩ := hinvDF z hz
  have hzb : q z ∈ triv.baseSet := by simpa [triv] using hz.2
  have hkey : D z (pullTensor X q z v) = Jc (q z) (D z v) := by
    rw [hD z hz, hD z hz, planeDeriv_pullTensor (hb z hz.1)]
    simp only [hJc, ContinuousLinearMap.comp_apply]
    exact congrArg (fun w : TangentSpace 𝓘(ℝ, ℂ) (q z) => triv.continuousLinearMapAt ℝ (q z) (X.J (q z) w))
      (triv.symmL_continuousLinearMapAt (R := ℝ) hzb _).symm
  simp only [ContinuousLinearMap.comp_apply]
  rw [← hkey, (hinvDF z hz).inverse_apply_self]

/-- Let `p ∘ R = q` near `z`.  The map `p` into the surface is holomorphic at `R z` exactly when
`R` is holomorphic at `z` for the pulled-back field. -/
theorem intertwines_iff_comp {p : ℂ → S} {R : ℂ → ℂ}
    (hp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (R z)) (hR : DifferentiableAt ℝ R z)
    (he : p ∘ R =ᶠ[𝓝 z] q) (hb : Function.Bijective (planeDeriv q z)) :
    (∀ u, planeDeriv p (R z) (I * u) = structureAt X (q z) (planeDeriv p (R z) u)) ↔
      ∀ v, fderiv ℝ R z (pullTensor X q z v) = I * fderiv ℝ R z v := by
  have hchain : ∀ v, planeDeriv q z v = planeDeriv p (R z) (fderiv ℝ R z v) := by
    intro v
    have h := mfderiv_comp_apply z hp hR.mdifferentiableAt v
    rw [mfderiv_eq_fderiv] at h
    unfold planeDeriv
    rw [← he.mfderiv_eq]
    exact h
  have hRb : Function.Bijective (fderiv ℝ R z) := by
    have hi : Function.Injective (fderiv ℝ R z) := fun a b hab =>
      hb.1 (by rw [hchain, hchain, hab])
    exact ⟨hi, LinearMap.injective_iff_surjective (f := (fderiv ℝ R z : ℂ →ₗ[ℝ] ℂ)).1 hi⟩
  have hpb : Function.Injective (planeDeriv p (R z)) := fun a b hab => by
    obtain ⟨u, rfl⟩ := hRb.2 a
    obtain ⟨v, rfl⟩ := hRb.2 b
    rw [← hchain, ← hchain] at hab
    rw [hb.1 hab]
  constructor
  · intro h v
    refine hpb ?_
    rw [← hchain, planeDeriv_pullTensor hb, h, ← hchain]
  · intro h u
    obtain ⟨v, rfl⟩ := hRb.2 u
    rw [← h, ← hchain, planeDeriv_pullTensor hb, hchain]

/-- The pulled-back field is invariant under a holomorphic deck map `γ`. -/
theorem pullTensor_deck {γ : ℂ → ℂ} (hγ : DifferentiableAt ℂ γ z)
    (hq : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q (γ z)) (he : q ∘ γ =ᶠ[𝓝 z] q)
    (hb : Function.Bijective (planeDeriv q z)) (hb' : Function.Bijective (planeDeriv q (γ z)))
    (v : ℂ) : pullTensor X q (γ z) (deriv γ z * v) = deriv γ z * pullTensor X q z v := by
  have hchain : ∀ v, planeDeriv q z v = planeDeriv q (γ z) (deriv γ z * v) := by
    intro v
    have h := mfderiv_comp_apply z hq (hγ.restrictScalars ℝ).mdifferentiableAt v
    rw [mfderiv_eq_fderiv, hγ.fderiv_restrictScalars ℝ] at h
    have h2 : (fderiv ℂ γ z).restrictScalars ℝ v = deriv γ z * v := by simp [mul_comm]
    rw [← h2]
    unfold planeDeriv
    rw [← he.mfderiv_eq]
    exact h
  refine hb'.1 ?_
  rw [planeDeriv_pullTensor hb', ← hchain, ← hchain, planeDeriv_pullTensor hb]
  exact congrArg (fun x => structureAt X x _) he.self_of_nhds

/-- The dilatation of the pulled-back field is invariant under a holomorphic deck map. -/
theorem tensorDilatation_pullTensor_deck {γ : ℂ → ℂ} (hγ : DifferentiableAt ℂ γ z)
    (hγ' : deriv γ z ≠ 0) (hq : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q (γ z))
    (he : q ∘ γ =ᶠ[𝓝 z] q) (hb : Function.Bijective (planeDeriv q z))
    (hb' : Function.Bijective (planeDeriv q (γ z))) :
    tensorDilatation (pullTensor X q (γ z)) * conj (deriv γ z) =
      tensorDilatation (pullTensor X q z) * deriv γ z :=
  tensorDilatation_of_intertwine hγ' (pullTensor_deck hγ hq he hb hb')

end Kleinian.Uniformisation
