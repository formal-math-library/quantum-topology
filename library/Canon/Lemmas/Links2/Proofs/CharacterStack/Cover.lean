import Canon.Bridge.Proofs.FactorizationHomology.Stack.Cover
import Canon.Published2.CharacterStack.Framing

/-!
# Trivialisations of the points of a character stack

The proofs about the character stack of a space use trivialisations of its points: a homomorphism
to the points of the structure group in an algebra, with points of the torsors there that carry the
given maps to it. They are the framings of the points whose monodromy on every component is this
homomorphism. For a path connected space this is no condition.

## Main results

* `Published2.Links.CharacterStack.coverEquivMonodromy`: trivialisations are framings with the given
  monodromy, for each space.
* `Published2.Links.CharacterStack.coverEquiv`: for a path connected space, trivialisations are
  framings.
-/

open AffineGroup CategoryTheory FactorizationHomology.Bridge.Stack Published2.CharacterStack

universe u v

noncomputable section

namespace Published2.Links.CharacterStack

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Γ : Type u} [Group Γ]
  {X : Type v} [TopologicalSpace X] {e : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out ≃* Γ}
  {y : (CharacterStack k H X).obj}

/-- The framing that belongs to a trivialisation. -/
def toFraming (c : Cover e y) : Framing y c.base := ⟨c.sec, c.sec_str⟩

/-- The homomorphism of a trivialisation is the monodromy of its framing. -/
theorem monodromy_toFraming (c : Cover e y) (i : ZerothHomotopy X)
    (γ : FundamentalGroup X i.out) : (toFraming c).monodromy i γ = c.point.hom (e i γ) :=
  c.sec_rep i γ

variable (e y) in
/-- **Trivialisations are framings with a given monodromy**: the trivialisations of a point of the
character stack of a space are the framings of this point over all algebra maps, together with a
homomorphism that is their monodromy on every component. -/
def coverEquivMonodromy : Cover e y ≃ (S : CommAlgCat.{u} k) × (f : y.1 ⟶ S) ×
    {F : Framing y f × (Γ →* Points k H S) // ∀ i γ, F.1.monodromy i γ = F.2 (e i γ)} where
  toFun c := ⟨c.point.ring, c.base, (toFraming c, c.point.hom), monodromy_toFraming c⟩
  invFun F := ⟨⟨F.1, F.2.2.1.2⟩, F.2.1, F.2.2.1.1.point, F.2.2.1.1.comp_str, F.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (e y) in
/-- **Trivialisations are framings** for a path connected space: the trivialisations of a point of
its character stack are the framings of this point over all algebra maps. -/
def coverEquiv [Unique (ZerothHomotopy X)] :
    Cover e y ≃ (S : CommAlgCat.{u} k) × (f : y.1 ⟶ S) × Framing y f where
  toFun c := ⟨c.point.ring, c.base, toFraming c⟩
  invFun F :=
    { point := ⟨F.1, (F.2.2.monodromy default).comp (e default).symm.toMonoidHom⟩
      base := F.2.1
      sec := F.2.2.point
      sec_str := F.2.2.comp_str
      sec_rep i γ := by
        obtain rfl := Unique.eq_default i
        exact congrArg (F.2.2.monodromy default) ((e default).symm_apply_apply γ).symm }
  left_inv c := by
    obtain ⟨⟨R, ρ⟩, f, s, hs, h⟩ := c
    have key : ∀ ρ' : Γ →* Points k H R, ρ' = ρ → ∀ h',
        (⟨⟨R, ρ'⟩, f, s, hs, h'⟩ : Cover e y) = ⟨⟨R, ρ⟩, f, s, hs, h⟩ := by
      rintro _ rfl _
      rfl
    exact key _ (MonoidHom.ext fun γ =>
      (h default _).trans (congrArg ρ ((e default).apply_symm_apply γ))) _
  right_inv _ := rfl

end Published2.Links.CharacterStack

end
