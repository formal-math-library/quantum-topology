/-
Sheaves on the character stack and on its points with trivial torsors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Equivalence
import Canon.Published2.QuasiCoherent.Pullback

/-!
# Sheaves on the character stack and on its points with trivial torsors

For a path-connected space with fundamental group `Γ` the proofs on factorization homology compare
the quasi-coherent sheaves on its character stack with those on the prestack of homomorphisms of
`Γ`. The comparison is the official pullback `Published2.QuasiCoherent.pullback` along the map of
this prestack to the character stack that gives every homomorphism the trivial torsor.

## Main definitions and results

* `Published2.Links.TrivialTorsors.pointsMap`: the map along which sheaves are pulled back.
* `Published2.Links.TrivialTorsors.equivalencePointsStackIso`: the equivalence of the proofs is
  the pullback.
* `Published2.Links.TrivialTorsors.nonempty_iso_extend_iff`: the extension of a sheaf is the sheaf
  with this pullback.
-/

open CategoryTheory FactorizationHomology.Bridge.Stack

universe u v

noncomputable section

namespace Published2.Links.TrivialTorsors

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Γ : Type u} [Group Γ]
  {X : Type v} [TopologicalSpace X] (e : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out ≃* Γ)

variable (k H) in
/-- The map of the prestack of homomorphisms and conjugations to the character stack: it sends a
homomorphism to the point with the trivial torsor, and a conjugation to a translation of trivial
torsors. -/
def pointsMap : BasedFunctor (pointsStack k H Γ) (CharacterStack k H X) where
  obj := trivialObj e
  map := trivialMap e
  map_id := trivialMap_id e
  map_comp := trivialMap_comp e
  w := rfl

variable [Unique (ZerothHomotopy X)]

/-- **The equivalence of the proofs is the official pullback.** For a path-connected space `X` with
fundamental group `Γ`, the equivalence between the sheaves on the character stack and those on the
prestack of homomorphisms of `Γ` is the pullback along the map between the two. -/
def equivalencePointsStackIso :
    (equivalencePointsStack (k := k) (H := H) e).functor ≅
      QuasiCoherent.pullback (pointsMap k H e) :=
  NatIso.ofComponents
    (fun M => isoOfBijective
      (⟨fun _ =>
        { toFun := fun m => m
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl },
        fun _ _ => rfl⟩ :
        restrictSheaf e M ⟶ (QuasiCoherent.pullback (pointsMap k H e)).obj M)
      fun _ => Function.bijective_id)
    fun _ => rfl

/-- **The extension of a sheaf.** For a path-connected space `X` with fundamental group `Γ`, a sheaf
on the character stack is isomorphic to the extension of a sheaf `F` on the prestack of
homomorphisms of `Γ` if and only if its official pullback is isomorphic to `F`. -/
theorem nonempty_iso_extend_iff (E : (CharacterStack k H X).QCoh) (F : (pointsStack k H Γ).QCoh) :
    Nonempty (E ≅ extend e F) ↔
      Nonempty ((QuasiCoherent.pullback (pointsMap k H e)).obj E ≅ F) := by
  let β := (equivalencePointsStackIso e).app E
  constructor
  · rintro ⟨α⟩
    exact ⟨β.symm ≪≫ (restriction e).mapIso α ≪≫ (counitIso e).app F⟩
  · rintro ⟨α⟩
    exact ⟨(unitIso e).app E ≪≫ (extension e).mapIso (β ≪≫ α)⟩

end Published2.Links.TrivialTorsors
