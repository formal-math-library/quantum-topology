/-
The linear structure on the weight representations of the h-adic quantum group.
-/
import Canon.QuantumGroup.HadicWeightRep

/-!
# The linear structure on weight representations is that of the underlying linear maps

The morphisms between two weight representations of the h-adic quantum group are linear maps over
`ℂ⟦X⟧`.  The category has other linear structures over `ℂ⟦X⟧`, for instance those obtained by first
applying an automorphism to the scalars; `HadicWeightRep.linear` is the one whose scalars multiply
the underlying linear maps.

## Main results

* `FurtherTheory.eq_hadicWeightRep_linear_iff`
-/

namespace FurtherTheory

open CategoryTheory PowerSeries QuantumGroup

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- A linear structure over `ℂ⟦X⟧` on the category of weight representations is
`HadicWeightRep.linear` exactly if a series `s` sends every morphism `f` to the morphism whose
underlying linear map is `s` times that of `f`. -/
theorem eq_hadicWeightRep_linear_iff (L : Linear ℂ⟦X⟧ (HadicWeightRep Λ B α)) :
    L = HadicWeightRep.linear ↔
      ∀ (M N : HadicWeightRep Λ B α) (s : ℂ⟦X⟧) (f : M ⟶ N),
        ((L.homModule M N).smul s f).hom = s • f.hom := by
  refine ⟨fun h M N s f => h ▸ rfl, fun h => ?_⟩
  have hL : L.homModule = HadicWeightRep.linear.homModule := by
    funext M N
    exact Module.ext' _ _ fun s f => HadicWeightRep.Hom.ext (h M N s f)
  cases L
  cases hL
  rfl

end FurtherTheory
