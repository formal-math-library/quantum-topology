/-
Straightening the zero set of a submersion to the plane.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Straightening by a pair of equations

If a linear map `π` completes the differential of `G` at a point to an isomorphism, then `(π, G)`
is a system of coordinates near the point, in which the zero set of `G` is a coordinate plane.

## Main results

* `Lasagna.GlTwo.exists_straightening_of_equation`: the coordinates.
* `Lasagna.GlTwo.exists_complement`: a completing map exists.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

variable {E F G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Coordinates `(π, G)` near a point at which `π` completes the differential of `G`. -/
theorem exists_straightening_of_equation {G : E → G'} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) {p : E} (hp : p ∈ U) (π : E →L[ℝ] F)
    (hbij : Function.Bijective (π.prod (fderiv ℝ G p))) :
    ∃ Φ : OpenPartialHomeomorph E (F × G'), p ∈ Φ.source ∧ Φ.source ⊆ U ∧
      (∀ x ∈ Φ.source, Φ x = (π x, G x)) ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target ∧
      ∀ x ∈ Φ.source, Function.Bijective (π.prod (fderiv ℝ G x)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set f : E → F × G' := fun x => (π x, G x)
  set e : E ≃L[ℝ] F × G' :=
    (LinearEquiv.ofBijective (π.prod (fderiv ℝ G p)).toLinearMap hbij).toContinuousLinearEquiv
  have hd : ∀ x ∈ U, HasFDerivAt f (π.prod (fderiv ℝ G x)) x := fun x hx =>
    π.hasFDerivAt.prodMk
      (((hG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
  have hs : ∀ x ∈ U, ContDiffAt ℝ ∞ f x := fun x hx =>
    π.contDiff.contDiffAt.prodMk (hG.contDiffAt (hU.mem_nhds hx))
  have he : HasFDerivAt f (e : E →L[ℝ] F × G') p := hd p hp
  set Φ₀ := (hs p hp).toOpenPartialHomeomorph f he (by simp)
  -- the points of invertible differential
  have hopen : IsOpen {x | x ∈ U ∧ Function.Bijective (π.prod (fderiv ℝ G x))} := by
    have hset : {x | x ∈ U ∧ Function.Bijective (π.prod (fderiv ℝ G x))} =
        U ∩ (fun x => (e.symm : F × G' →L[ℝ] E).comp (π.prod (fderiv ℝ G x))) ⁻¹'
          {T | IsUnit T} := by
      ext x
      refine and_congr_right fun _ => ?_
      simp only [mem_preimage, mem_ofPred_eq, ContinuousLinearMap.isUnit_iff_bijective,
        ContinuousLinearMap.coe_comp]
      exact ⟨e.symm.bijective.comp, fun h => (Function.Bijective.of_comp_iff' e.symm.bijective _).1 h⟩
    rw [hset]
    refine ContinuousOn.isOpen_inter_preimage ?_ hU Units.isOpen
    have hc : ContinuousOn (fun x => π.prod (fderiv ℝ G x)) U := by
      have hsum : (fun x => π.prod (fderiv ℝ G x)) = fun x =>
          (ContinuousLinearMap.inl ℝ F G').comp π +
            (ContinuousLinearMap.inr ℝ F G').comp (fderiv ℝ G x) := by
        funext x
        ext v <;> simp
      rw [hsum]
      exact continuousOn_const.add
        (continuousOn_const.clm_comp (hG.continuousOn_fderiv_of_isOpen hU (by simp)))
    exact continuousOn_const.clm_comp hc
  set Φ := Φ₀.restrOpen _ hopen
  have hsrc : ∀ x ∈ Φ.source, x ∈ U ∧ Function.Bijective (π.prod (fderiv ℝ G x)) :=
    fun x hx => hx.2
  refine ⟨Φ, ⟨(hs p hp).mem_toOpenPartialHomeomorph_source he (by simp), hp, hbij⟩,
    fun x hx => (hsrc x hx).1, fun x _ => rfl, ?_, fun x hx => (hsrc x hx).2⟩
  intro y hy
  obtain ⟨hU', hb⟩ := hsrc _ (Φ.map_target hy)
  refine (OpenPartialHomeomorph.contDiffAt_symm Φ
    (f₀' := (LinearEquiv.ofBijective (π.prod (fderiv ℝ G (Φ.symm y))).toLinearMap
      hb).toContinuousLinearEquiv) hy (hd _ hU') (hs _ hU')).contDiffWithinAt

/-- Some linear map to a space of the right dimension completes a surjection. -/
theorem exists_complement [FiniteDimensional ℝ F] [FiniteDimensional ℝ G'] (D : E →L[ℝ] G')
    (hD : Function.Surjective D)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + Module.finrank ℝ G') :
    ∃ π : E →L[ℝ] F, Function.Bijective (π.prod D) := by
  obtain ⟨P, hP⟩ := (LinearMap.ker D.toLinearMap).exists_isCompl
  have hk : Module.finrank ℝ (LinearMap.ker D.toLinearMap) = Module.finrank ℝ F := by
    have h := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
    rw [LinearMap.range_eq_top.2 hD, finrank_top] at h
    omega
  set e := LinearEquiv.ofFinrankEq _ _ hk
  set π : E →L[ℝ] F :=
    LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ Submodule.projectionOnto _ P hP)
  have hinj : Function.Injective (π.prod D) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hx
    have hxk : x ∈ LinearMap.ker D.toLinearMap := hx.2
    have h := hx.1
    simp only [π, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_coe, map_eq_zero_iff _ e.injective] at h
    have h' := Submodule.projectionOnto_apply_left hP ⟨x, hxk⟩
    rw [h] at h'
    exact congrArg Subtype.val h'.symm
  exact ⟨π, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_prod, hdim])).1 hinj⟩

end Lasagna.GlTwo

end
