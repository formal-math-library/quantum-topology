import Canon.Knot.DiscStringLink.HomotopyClass

/-!
# Deleting strings and isotopy

Deleting strings respects isotopy and commutes with stacking, so it is a homomorphism of the
monoids of isotopy classes of string links, and it lies over the homomorphism of link-homotopy
classes.

## Main results

* `DiscStringLink.exists_sublink_classHom`: the homomorphism of isotopy classes.
* `DiscStringLink.exists_homotopyClass_classHom`: isotopy classes map onto link-homotopy classes.
-/

noncomputable section

namespace DiscStringLink

open Clasper (StringLinkClass)
open scoped Manifold

variable {n m : ℕ} {p : Fin n ↪ openDisc}

/-- Keeping the strings picked out by an injection is a homomorphism of the monoids of isotopy
classes of string links, the only one with this value on every class. -/
theorem exists_sublink_classHom (f : Fin m ↪ Fin n) :
    ∃! F : StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p) →*
        StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints (f.trans p)),
      ∀ γ : DiscStringLink p, F (StringLinkClass.mk γ) = StringLinkClass.mk (γ.sublink f) := by
  refine ⟨eraseHom f,
    fun _ => rfl, fun G hG => MonoidHom.ext fun a => ?_⟩
  obtain ⟨γ, rfl⟩ := StringLinkClass.exists_mk_eq a
  exact hG γ

/-- Passing from isotopy classes to link-homotopy classes is a surjective homomorphism. -/
theorem exists_homotopyClass_classHom :
    ∃ π : StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p) →* HomotopyClass p,
      Function.Surjective π ∧
        ∀ γ : DiscStringLink p, π (StringLinkClass.mk γ) = HomotopyClass.mk γ := by
  refine ⟨toHomotopyClass,
    fun a => ?_, fun _ => rfl⟩
  obtain ⟨γ, rfl⟩ := HomotopyClass.exists_mk_eq a
  exact ⟨StringLinkClass.mk γ, rfl⟩

/-- The homomorphism of isotopy classes lies over that of link-homotopy classes. -/
theorem sublinkHom_classHom (f : Fin m ↪ Fin n)
    {F : StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p) →*
      StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints (f.trans p))}
    (hF : ∀ γ : DiscStringLink p, F (StringLinkClass.mk γ) = StringLinkClass.mk (γ.sublink f))
    {π : StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p) →* HomotopyClass p}
    (hπ : ∀ γ : DiscStringLink p, π (StringLinkClass.mk γ) = HomotopyClass.mk γ)
    {π' : StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints (f.trans p)) →* HomotopyClass (f.trans p)}
    (hπ' : ∀ γ : DiscStringLink (f.trans p), π' (StringLinkClass.mk γ) = HomotopyClass.mk γ)
    (a : StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p)) :
    π' (F a) = HomotopyClass.sublinkHom f (π a) := by
  obtain ⟨γ, rfl⟩ := StringLinkClass.exists_mk_eq a
  rw [hF, hπ, hπ', HomotopyClass.sublinkHom_mk]

end DiscStringLink

end
