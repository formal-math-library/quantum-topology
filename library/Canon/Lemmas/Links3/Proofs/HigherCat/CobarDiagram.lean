import Canon.Other.Proofs.HigherCategory.SimplicialSpace.InjectiveReplacement
import Canon.Published3.HomotopyCoherent.CobarDiagram

/-!
# The cobar construction of a diagram of simplicial sets

The injectively fibrant replacement of a diagram of Kan complexes has as simplices the families of
prisms on the strings of arrows under an index.  It is the official cobar construction, whose
simplices are the homotopy coherent natural transformations out of a representable diagram.

## Main results

* `Published3.Links.CobarDiagram.exists_family_equiv`: families of prisms are homotopy coherent
  natural transformations.
* `Published3.Links.CobarDiagram.exists_iso`: the cobar constructions, with their maps and their
  coaugmentations.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (fst snd lift)
open Canon.InjectiveReplacement (Family)

namespace Published3.Links.CobarDiagram

variable {J : Type} [SmallCategory J] {Y : J ⥤ SSet.{u}} {j : J} {C : SSet.{u}}

/-- The homotopy coherent natural transformation given by a family of prisms. -/
def toCoherent (y : Family Y j C) : CoherentFamily (corepresented.{u} j ⋙ discrete) Y C :=
  fun n σ => discreteDesc fun p => lift (snd Δ[n] C) (fst Δ[n] C) ≫ y.app σ p.down

theorem isCoherent_toCoherent (y : Family Y j C) : (toCoherent y).IsCoherent := by
  intro k n θ σ
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨p, t, c⟩ => ?_
  exact (congrArg (fun f => f.app l (c, t)) (y.app_restrict σ p.down θ)).symm

/-- The family of prisms given by a homotopy coherent natural transformation. -/
def ofCoherent (φ : CoherentFamily (corepresented.{u} j ⋙ discrete) Y C) (h : φ.IsCoherent) :
    Family Y j C :=
  ⟨fun m σ a => lift (snd C Δ[m]) (fst C Δ[m]) ≫
    lift (SSet.const (Y := discrete.obj ((corepresented.{u} j).obj σ.left)) (ULift.up a)) (𝟙 _) ≫
      φ m σ, by
    intro m N σ a θ
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨c, t⟩ => ?_
    exact (congrArg (fun f => f.app l (ULift.up a, t, c)) (h m N θ σ)).symm⟩

/-- Families of prisms are homotopy coherent natural transformations. -/
def equiv (Y : J ⥤ SSet.{u}) (j : J) (C : SSet.{u}) :
    Family Y j C ≃ {φ : CoherentFamily (corepresented.{u} j ⋙ discrete) Y C // φ.IsCoherent} where
  toFun y := ⟨toCoherent y, isCoherent_toCoherent y⟩
  invFun φ := ofCoherent φ.1 φ.2
  left_inv _ := Family.ext' fun _ _ _ => rfl
  right_inv _ := Subtype.ext (funext fun _ => funext fun _ => rfl)

/-- **Families of prisms.**  On a string of arrows under the index `j` the homotopy coherent natural
transformation out of the diagram represented by `j` has the prism of the family as its value. -/
theorem exists_family_equiv (Y : J ⥤ SSet.{u}) (j : J) (l : SimplexCategoryᵒᵖ) :
    ∃ e : Family Y j (SSet.stdSimplex.obj l.unop) ≃
        (coherentNat (corepresented.{u} j ⋙ discrete) Y).obj l,
      ∀ (y : Family Y j (SSet.stdSimplex.obj l.unop)) (n : ℕ) (σ : ComposableArrows J n)
        (a : j ⟶ σ.left),
        lift (SSet.const (Y := discrete.obj ((corepresented.{u} j).obj σ.left)) (ULift.up a))
          (𝟙 _) ≫ (e y).1 n σ = lift (snd _ _) (fst _ _) ≫ y.app σ a :=
  ⟨equiv Y j _, fun _ _ _ _ => rfl⟩

/-- The cobar constructions of a diagram are isomorphic. -/
def iso (Y : J ⥤ SSet.{u}) : Canon.InjectiveReplacement.obj Y ≅ (cobarDiagram J).obj Y :=
  NatIso.ofComponents (fun j => NatIso.ofComponents (fun _ => (equiv Y j _).toIso)
    fun _ => rfl) fun _ => rfl

/-- **The cobar construction.**  The isomorphisms are natural in the diagram and compatible with the
coaugmentations. -/
theorem exists_iso : ∃ e : ∀ Y : J ⥤ SSet.{u},
      Canon.InjectiveReplacement.obj Y ≅ (cobarDiagram J).obj Y,
    (∀ (Y Z : J ⥤ SSet.{u}) (F : Y ⟶ Z), Canon.InjectiveReplacement.map F ≫ (e Z).hom =
      (e Y).hom ≫ (cobarDiagram J).map F) ∧
    ∀ Y, Canon.InjectiveReplacement.unit Y ≫ (e Y).hom = (cobarDiagram.unit J).app Y :=
  ⟨iso, fun _ _ _ => rfl, fun _ => rfl⟩

end Published3.Links.CobarDiagram
