import Canon.Lemmas.Hopf.FDRepPivotal

/-!
# The pivotal structure of a spherical element

A pivotal element `g` of a Hopf algebra gives the category of finite-dimensional representations a
pivotal structure.  It is spherical if and only if `g` is a spherical element in the sense of
Barrett and Westbury, and then the trace of an endomorphism `θ` is the trace of the linear map
`θ g`.

## Main results

* `Hopf.FDRep.isSpherical_pivotalCategory_iff`
* `Hopf.FDRep.leftTrace_pivotalCategory`
-/

universe u v

open CategoryTheory MonoidalCategory

namespace Hopf.FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- **The pivotal structure of `g` is spherical if and only if `g` is a spherical element.** -/
theorem isSpherical_pivotalCategory_iff (hg : IsPivotalElem k g) :
    @IsSpherical (FDRep k A) _ _ _ (pivotalCategory hg) ↔ IsSphericalElem k g :=
  ⟨fun h => ⟨hg, fun n ρ θ hθ =>
    (isSpherical_iff hg).1 h (⟨Fin n → k, ρ⟩ : FDRep k A) ⟨θ, mem_intertwiners hθ⟩⟩,
    isSpherical_of_isSphericalElem⟩

/-- **The trace of an endomorphism `f`** for the pivotal structure of a spherical element `g` is the
trace of the linear map `f g`. -/
theorem leftTrace_pivotalCategory (hg : IsSphericalElem k g) {M : FDRep k A} (f : M ⟶ M) :
    @PivotalCategoryB.leftTrace _ _ _ _ (pivotalCategory hg.toIsPivotalElem) M f =
      LinearMap.trace k M.V (f.1 ∘ₗ M.ρ g) • 𝟙 (𝟙_ (FDRep k A)) := by
  rw [leftTrace_eq, LinearMap.trace_comp_comm' (M.ρ g) f.1]
  exact congrArg (· • 𝟙 (𝟙_ (FDRep k A))) (hg.quantumTrace_eq' M.ρ f.1 f.2).symm

end Hopf.FDRep
