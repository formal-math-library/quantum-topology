import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Full simplicial subsets in a larger universe

## Main results

* `SSet.IsFullInclusion.ulift`: the lift of a full inclusion to a larger universe is one.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {S X : SSet.{u}} {i : S ⟶ X}

/-- The lift of a full inclusion to a larger universe is a full inclusion. -/
theorem IsFullInclusion.ulift (hi : IsFullInclusion i) :
    IsFullInclusion (uliftFunctor.{v}.map i) := by
  have := hi.mono
  refine ⟨?_, fun {T} f hf => ?_⟩
  · have : ∀ n, Mono ((uliftFunctor.{v}.map i).app n) := fun n =>
      (mono_iff_injective _).2 fun a b h => ULift.ext _ _ (hi.app_injective (congrArg ULift.down h))
    exact NatTrans.mono_of_mono_app _
  · have key : ∀ n (t : T.obj n), ∃ s : S.obj n, i.app n s = (f.app n t).down := fun ⟨n⟩ t => by
      obtain ⟨g, hg⟩ := hi.exists_lift (yonedaEquiv.symm (f.app _ t).down) fun v => by
        obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective v
        obtain ⟨s, hs⟩ := hf (T.map θ.op t)
        refine ⟨s.down, (congrArg ULift.down hs).trans ?_⟩
        rw [NatTrans.naturality_apply]
        rfl
      exact ⟨yonedaEquiv g, by rw [← yonedaEquiv_comp, hg, Equiv.apply_symm_apply]⟩
    choose s hs using key
    have hθ {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (t : T.obj n) :
        s m (T.map θ t) = S.map θ (s n t) := hi.app_injective (by
      rw [hs, NatTrans.naturality_apply, NatTrans.naturality_apply, hs]
      rfl)
    refine ⟨{ app n := ↾fun t => ⟨s n t⟩, naturality n m θ := ?_ }, ?_⟩
    · exact ConcreteCategory.hom_ext (C := Type (max u v)) _ _ fun t => congrArg ULift.up (hθ θ t)
    · ext n t
      exact ULift.ext _ _ (hs n t)

end SSet
