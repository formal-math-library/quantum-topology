import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.FurtherTheory.LinearFunctors.LinearSection
import Canon.Lemmas.InfinityCat.TensorExchange

/-!
# Linear endofunctors of a monoidal infinity-category

A monoidal infinity-category acts on itself.  An endofunctor that is linear for this action is
determined by its value at the unit.  If the tensor product preserves colimits in each variable,
the linear endofunctors that preserve colimits are the objects.

## Main results

* `InfinityCat.exists_isEquivalence_selfEndofunctors`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
open FurtherTheory.ModuleAlong FurtherTheory.UnitValue InfinityCat.leftModuleOfFunctor

namespace InfinityCat

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- **The colimit-preserving linear endofunctors of a monoidal infinity-category are its objects**,
if its tensor product preserves colimits. -/
theorem exists_isEquivalence_selfEndofunctors (hp : IsDeltaMonoidal 1 p)
    (hpc : ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T) :
    ∃ e : (cocontinuousLinearFunctors.{w} p (toAlgebra p (𝟙 C)) (toAlgebra p (𝟙 C)) : SSet.{u}) ⟶
      deltaUnderlying 1 p, IsEquivalence e := by
  have hid := isMonoidalFunctor_id p
  obtain ⟨u₀, u, -, -, h⟩ := exists_isEquivalence_cocontinuousLinearFunctors_of_section hp hp hid
    (z := 𝟙 _) ⟨Category.id_comp _, fun e he => by simpa using he⟩
    (by rw [Category.id_comp, Category.comp_id]) hpc
  exact ⟨_, (h inf_le_left).comp (isEquivalence_source₀ hp)⟩

end InfinityCat
