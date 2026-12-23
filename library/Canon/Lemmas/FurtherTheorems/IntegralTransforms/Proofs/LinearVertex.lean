import Canon.Bridge.Proofs.InfinityCat.LinearTransform.GeneratedEquivalence
import Canon.Lemmas.InfinityCat.LinearTransform.Postcomposition
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.ImageClosure

/-!
# Linear functors as objects

A linear functor with a property is an object of the infinity-category of these functors.  Its
composites and its values are computed here.

## Main definitions

* `FurtherTheorems.IntegralTransforms.linearVertex`
* `FurtherTheorems.IntegralTransforms.cocontinuousVertex`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

variable {A M N L : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : N ⟶ A} {t : L ⟶ A}
  {R : (M ⟶ N) → Prop}

/-- A linear functor with a property, as an object of the infinity-category of these. -/
noncomputable def linearVertex {F : M ⟶ N} (hF : IsLinearFunctor p r s F) (hR : R F) :
    (linearFunctorsOn p r s R : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv M N F, (vertex_mem_linearFunctors_iff _).2
    (by rwa [Equiv.symm_apply_apply]), (vertex_mem_fullSubcomplex_iff _).2
      (by rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply])⟩

/-- Equal linear functors are equal objects. -/
theorem linearVertex_congr {F F' : M ⟶ N} (h : F = F') (hF : IsLinearFunctor p r s F) (hR : R F)
    (hF' : IsLinearFunctor p r s F') (hR' : R F') : linearVertex hF hR = linearVertex hF' hR' := by
  subst h
  rfl

/-- Each object of the linear functors with a property is one of these functors. -/
theorem exists_linearVertex_eq (x : (linearFunctorsOn p r s R : SSet.{u}) _⦋0⦌) :
    ∃ (F : M ⟶ N) (hF : IsLinearFunctor p r s F) (hR : R F), x = linearVertex hF hR :=
  ⟨_, (linearFunctorsOn_vertex x).1, (linearFunctorsOn_vertex x).2,
    Subtype.ext ((homVertexEquiv M N).apply_symm_apply x.1).symm⟩

/-- The value of a linear functor at an object. -/
theorem evalAt_linearVertex {F : M ⟶ N} (hF : IsLinearFunctor p r s F) (hR : R F)
    (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    (linearFunctorsUnderlying p r s R ≫ SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m).app _
      (linearVertex hF hR) = hF.underlying.app _ m := by
  refine Subtype.ext ((congrArg (fun φ => φ.app _ (linearVertex hF hR))
    (linearFunctorsUnderlying_evalAt_ι (P := R) m)).trans ?_)
  exact evalAt_app_eq_homOfVertex_app (homVertexEquiv M N F) m.1

/-- A colimit-preserving linear functor, as an object of the infinity-category of these. -/
noncomputable def cocontinuousVertex {F : M ⟶ N} (hF : IsLinearFunctor p r s F)
    (hFc : SSet.PreservesSmallColimits.{w} hF.underlying) :
    (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌ :=
  linearVertex (R := fun F => ∃ h : IsLinearFunctor p r s F,
    SSet.PreservesSmallColimits.{w} h.underlying) hF ⟨hF, hFc⟩

/-- Each object of the colimit-preserving linear functors is one of these functors. -/
theorem exists_cocontinuousVertex_eq (x : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌) :
    ∃ (F : M ⟶ N) (hF : IsLinearFunctor p r s F)
      (hFc : SSet.PreservesSmallColimits.{w} hF.underlying), x = cocontinuousVertex hF hFc := by
  obtain ⟨F, hF, ⟨h, hFc⟩, hx⟩ := exists_linearVertex_eq (p := p) (r := r) (s := s)
    (R := fun F => ∃ h : IsLinearFunctor p r s F, SSet.PreservesSmallColimits.{w} h.underlying) x
  exact ⟨F, hF, hFc, hx⟩

/-- The value of a colimit-preserving linear functor at an object. -/
theorem evalAt_cocontinuousVertex {F : M ⟶ N} (hF : IsLinearFunctor p r s F)
    (hFc : SSet.PreservesSmallColimits.{w} hF.underlying)
    (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    (cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m).app _ (cocontinuousVertex hF hFc) =
      hF.underlying.app _ m :=
  evalAt_linearVertex (R := fun F => ∃ h : IsLinearFunctor p r s F,
    SSet.PreservesSmallColimits.{w} h.underlying) hF ⟨hF, hFc⟩ m

/-- Composition of linear functors. -/
theorem linearPostcomposition_linearVertex {G : N ⟶ L} (hG : IsLinearFunctor p s t G)
    {R' : (M ⟶ L) → Prop} (hR : ∀ F : M ⟶ N, IsLinearFunctor p r s F → R F → R' (F ≫ G))
    {F : M ⟶ N} (hF : IsLinearFunctor p r s F) (hF' : R F) :
    (linearPostcomposition hG hR).app _ (linearVertex hF hF') =
      linearVertex (hF.comp hG) (hR F hF hF') :=
  rfl

end FurtherTheorems.IntegralTransforms
