import Canon.Lemmas.ModularExtension.Minimal.Classes
import Canon.Lemmas.ModularExtension.Sixteen.PositiveTwist

/-!
# The invariant of a minimal extension of super vector spaces is its central charge

The proof that there are sixteen classes of minimal extensions of `sVec` gives such an extension a
sixteenth root of unity, its braiding invariant. This root is the multiplicative central charge
`TensorCat.centralCharge` of the extension, taken with a twist for which all simple objects have
positive dimensions.

## Main results

* `Published2.Links.ModularExtension.invariantRoot_eq_iff`
* `Published2.Links.ModularExtension.classEquiv_eq_iff`
-/

open CategoryTheory TensorCat

namespace Published2.Links.ModularExtension

/-- The invariant root of a minimal extension of `sVec` is its central charge: the number that
occurs as central charge of the extension for some choice of duals and some twist with positive
dimensions. -/
theorem invariantRoot_eq_iff (E : MinimalExtension SVec.1) (c : ℂ) :
    ((E.invariantRoot : ℂˣ) : ℂ) = c ↔
      ∃ (_ : RightRigidCategory E.carrier) (θ : 𝟭 E.carrier ≅ 𝟭 E.carrier),
        IsPositiveTwist (RingHom.id ℂ) θ ∧ centralCharge (RingHom.id ℂ) θ = c := by
  have key : ∀ (_ : RightRigidCategory E.carrier) (θ : 𝟭 E.carrier ≅ 𝟭 E.carrier),
      IsPositiveTwist (RingHom.id ℂ) θ →
        centralCharge (RingHom.id ℂ) θ = ((E.invariantRoot : ℂˣ) : ℂ) := fun _ _ hθ =>
    E.isMinimalExtension.centralCharge_eq_of_isPositiveTwist hθ E.isInvariant_invariantRoot
  constructor
  · rintro rfl
    let r : RightRigidCategory E.carrier :=
      (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
    obtain ⟨θ, hθ⟩ := E.isMinimalExtension.exists_isPositiveTwist
    exact ⟨r, θ, hθ, key r θ hθ⟩
  · rintro ⟨r, θ, hθ, rfl⟩
    exact (key r θ hθ).symm

/-- The bijection of the classes of minimal extensions of `sVec` with the sixteenth roots of unity
sends a class to the number that occurs as central charge of an extension in this class, for some
choice of duals and some twist with positive dimensions. -/
theorem classEquiv_eq_iff (x : MinimalMext SVec.1) (c : ℂ) :
    ((MinimalExtension.classEquiv x : ℂˣ) : ℂ) = c ↔
      ∃ (E : MinimalExtension SVec.1) (_ : RightRigidCategory E.carrier)
        (θ : 𝟭 E.carrier ≅ 𝟭 E.carrier), Quot.mk _ E = x ∧ IsPositiveTwist (RingHom.id ℂ) θ ∧
          centralCharge (RingHom.id ℂ) θ = c := by
  constructor
  · induction x using Quot.ind with | _ E => ?_
    intro h
    obtain ⟨r, θ, hθ⟩ := (invariantRoot_eq_iff E c).1 h
    exact ⟨E, r, θ, rfl, hθ⟩
  · rintro ⟨E, r, θ, rfl, hθ⟩
    exact (invariantRoot_eq_iff E c).2 ⟨r, θ, hθ⟩

end Published2.Links.ModularExtension
