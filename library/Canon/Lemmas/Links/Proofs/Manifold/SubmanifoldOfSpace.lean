import Canon.Lemmas.Bordism.Torus.GraphChart
import Canon.Other.Proofs.TQFT.Extended.SubmanifoldChart

/-!
# Submanifolds of a normed space, by charts and by equations

A smooth submanifold of a real normed space is defined in the library by parametrisations with
smooth retractions (`Canon.IsSubmanifold`) and by local equations (`HigherBord.IsSubmanifold`).
In a space of finite dimension the two notions agree. The first one also makes sense in a space of
infinite dimension, which the second one does not allow for: there they differ already on a point.

## Main results

* `Published.Links.Submanifold.isSubmanifold_iff`: the agreement in finite dimension.
* `Published.Links.Submanifold.isSubmanifold_singleton_of_infinite`: the difference in infinite
  dimension.
-/

open Set Metric
open scoped ContDiff

namespace Published.Links.Submanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The submanifolds `Canon.IsSubmanifold`, given by smooth parametrisations with smooth
retractions, are the submanifolds `HigherBord.IsSubmanifold`, given by smooth local equations, for
all subsets of a real normed space of finite dimension. -/
theorem isSubmanifold_iff [FiniteDimensional ℝ V] {d : ℕ} {S : Set V} :
    Canon.IsSubmanifold d S ↔ HigherBord.IsSubmanifold d S := by
  constructor
  · intro h p hp
    obtain ⟨c, hc⟩ := h p hp
    have hu : c.coord p ∈ c.domain := c.coord_mem p hc
    have hpc : c.param (c.coord p) = p := c.param_coord p ⟨hp, hc⟩
    have himage : c.param '' c.domain = S ∩ c.source :=
      Subset.antisymm (image_subset_iff.2 c.param_mem) fun q hq =>
        ⟨c.coord q, c.coord_mem q hq.2, c.param_coord q hq⟩
    have hinj : Function.Injective (fderiv ℝ c.param (c.coord p)) := by
      have h₁ := ((c.contDiffOn_param.contDiffAt (c.isOpen_domain.mem_nhds hu)).differentiableAt
        (by simp)).hasFDerivAt
      have h₂ := ((c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hc)).differentiableAt
        (by simp)).hasFDerivAt
      rw [← hpc] at h₂
      have h₃ := (h₂.comp _ h₁).unique ((hasFDerivAt_id (c.coord p)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (c.isOpen_domain.mem_nhds hu) c.coord_param))
      exact Function.LeftInverse.injective (DFunLike.congr_fun h₃)
    obtain ⟨k, F, hk, hF, -⟩ := HigherBord.exists_isLocalEquation_of_parametrization
      c.isOpen_domain hu c.contDiffOn_param hinj c.isOpen_source himage
      (c.contDiffOn_coord.continuousOn.mono (himage ▸ inter_subset_right)) c.coord_param
    exact ⟨k, F, hk, hpc ▸ hF⟩
  · intro h p hp
    obtain ⟨C⟩ := h.exists_graphChart hp
    let e := EuclideanSpace.equiv (Fin d) ℝ
    refine ⟨{
      domain := e.symm ⁻¹' ball 0 C.radius
      source := C.nhd ∩ (fun q => C.proj (q - p)) ⁻¹' ball 0 C.radius
      param := C.param ∘ e.symm
      coord := fun q => e (C.proj (q - p))
      isOpen_domain := isOpen_ball.preimage e.symm.continuous
      isOpen_source := C.isOpen_nhd.inter (isOpen_ball.preimage (by fun_prop))
      contDiffOn_param := (C.contDiff_param.comp e.symm.contDiff).contDiffOn
      contDiffOn_coord := (e.contDiff.comp (C.proj.contDiff.comp
        (contDiff_id.sub contDiff_const))).contDiffOn
      param_mem := fun u hu => ⟨(C.param_mem hu).1, (C.param_mem hu).2, by
        rwa [mem_preimage, Function.comp_apply, C.proj_param]⟩
      coord_mem := fun q hq => by simpa using hq.2
      coord_param := fun u _ => by simp [C.proj_param]
      param_coord := fun q hq => by simpa using (C.param_proj hq.1 hq.2.1).2 }, C.mem_nhd, ?_⟩
    simpa using C.radius_pos

/-- In a space of infinite dimension a point is a submanifold `Canon.IsSubmanifold`, but not a
submanifold `HigherBord.IsSubmanifold`. -/
theorem isSubmanifold_singleton_of_infinite (hV : ¬ FiniteDimensional ℝ V) :
    Canon.IsSubmanifold 0 ({0} : Set V) ∧ ¬ HigherBord.IsSubmanifold 0 ({0} : Set V) := by
  refine ⟨fun p _ => ⟨{
      domain := univ
      source := univ
      param := fun _ => 0
      coord := fun _ => 0
      isOpen_domain := isOpen_univ
      isOpen_source := isOpen_univ
      contDiffOn_param := contDiffOn_const
      contDiffOn_coord := contDiffOn_const
      param_mem := by simp
      coord_mem := by simp
      coord_param := fun _ _ => Subsingleton.elim _ _
      param_coord := fun q hq => hq.1.symm }, mem_univ p⟩, fun h => ?_⟩
  obtain ⟨c, F, hc, -, -, U, hU, h0, hUF⟩ := h 0 rfl
  obtain rfl : c = 0 := by
    rw [Module.finrank_of_not_finite hV] at hc
    omega
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun _ => hV inferInstance
  have hU0 : ({0} : Set V) = U := by
    rw [← inter_eq_left.2 (singleton_subset_iff.2 h0), hUF, inter_eq_right]
    exact fun _ _ => Subsingleton.elim _ _
  exact not_isOpen_singleton (0 : V) (hU0 ▸ hU)

end Published.Links.Submanifold
