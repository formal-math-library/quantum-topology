/-
The internal hom of modules over a Hopf algebra is exact.
-/
import Canon.Published3.Hopf.TensorHomAdjunction

/-!
# Exactness of the internal hom

Over a field the functor `Hom(M, -)` of modules over a Hopf algebra is linear and exact.
-/

namespace Published3

universe u

open CategoryTheory Limits
open scoped ModuleCat

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] (M : ModuleCat.{u} H)

instance : (moduleHom k M).Additive where
  map_add {_ _} g g' := ModuleCat.hom_ext (LinearMap.ext fun f =>
    LinearMap.add_comp f (g'.hom.restrictScalars k) (g.hom.restrictScalars k))

instance : PreservesFiniteLimits (moduleHom k M) :=
  have : PreservesLimitsOfSize.{0, 0} (moduleHom k M) :=
    (tensorHomAdjunction k M).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- The internal hom is exact. -/
theorem exact_moduleHom : PreservesFiniteLimits (moduleHom k M) ∧
    PreservesFiniteColimits (moduleHom k M) := by
  refine ((moduleHom k M).exact_tfae.out 0 3).1 fun S hS => ?_
  have h := (moduleHom k M).preservesFiniteLimits_iff_forall_exact_map_and_mono.1 inferInstance S hS
  have := h.2
  refine { exact := h.1, mono_f := this, epi_g := (ModuleCat.epi_iff_surjective _).2 fun f => ?_ }
  obtain ⟨s, hs⟩ := (S.g.hom.restrictScalars k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective S.g).1 hS.epi_g))
  refine ⟨s ∘ₗ f, ?_⟩
  exact (LinearMap.comp_assoc f s (S.g.hom.restrictScalars k)).symm.trans (hs ▸ LinearMap.id_comp f)

instance : PreservesFiniteColimits (moduleHom k M) :=
  (exact_moduleHom M).2

end Published3
