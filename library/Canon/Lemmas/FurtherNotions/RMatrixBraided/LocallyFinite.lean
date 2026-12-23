/-
The braided category of the locally finite representations of the h-adic quantum group.
-/
import Canon.FurtherNotions.RMatrixBraided

/-!
# The braiding of the locally finite representations

The braided structure of the universal R-matrix on the representations of finite rank extends to
exactly one braided structure on the category of the locally finite representations.

## Main results

* `FurtherNotions.existsUnique_hadicRep_braidedCategory`.
-/

open CategoryTheory FurtherTheory QuantumGroup

namespace FurtherNotions

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- **`FurtherNotions.rMatrixBraided` extends to exactly one braided structure on the category of the
locally finite representations** of the h-adic quantum group. -/
theorem existsUnique_hadicRep_braidedCategory :
    ∃! b : BraidedCategory (HadicRep Λ B α), ∀ M N : HadicWeightRep Λ B α,
      (b.braiding (HadicRep.ofRep M) (HadicRep.ofRep N)).hom.hom =
        ((rMatrixBraided Λ B α).braiding M N).hom.hom := by
  let _ := rMatrixBraided Λ B α
  exact ⟨HadicRep.braidedCategory, HadicRep.braiding_ofRep, fun b hb =>
    HadicRep.braidedCategory_ext fun M N => (hb M N).trans (HadicRep.braiding_ofRep M N).symm⟩

end FurtherNotions
