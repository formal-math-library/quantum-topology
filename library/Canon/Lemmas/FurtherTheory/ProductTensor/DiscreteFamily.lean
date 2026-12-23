import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.InfinityCat.Equivalence

/-!
# Families of maps indexed by a type

Maps `X ⟶ Y` of simplicial sets indexed by a type `J` are one map out of the product of `X` with
the discrete simplicial set on `J`, and natural equivalences between the members of two such
families are one natural equivalence.

## Main results

* `FurtherTheory.DiscreteDiagram.mapFamily`: the map given by a family.
* `FurtherTheory.DiscreteDiagram.areNaturallyEquivalent_mapFamily`: equivalent families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.DiscreteDiagram

namespace FurtherTheory.DiscreteDiagram

variable {J : Type u} {X Y Z : SSet.{u}}

/-- The maps of a family indexed by a type, as one map out of the product with the discrete
simplicial set on it. -/
def mapFamily (f : J → (X ⟶ Y)) : sset J ⊗ X ⟶ Y where
  app d := ↾fun q => (f q.1).app d q.2
  naturality d d' θ := by
    ext q
    exact NatTrans.naturality_apply (f q.1) θ q.2

/-- A family followed by a map. -/
theorem mapFamily_comp (f : J → (X ⟶ Y)) (g : Y ⟶ Z) :
    mapFamily f ≫ g = mapFamily fun j => f j ≫ g :=
  rfl

/-- A map followed by a family. -/
theorem whiskerLeft_mapFamily (g : Z ⟶ X) (f : J → (X ⟶ Y)) :
    sset J ◁ g ≫ mapFamily f = mapFamily fun j => g ≫ f j :=
  rfl

/-- The family that repeats one map. -/
theorem mapFamily_const (f : X ⟶ Y) : (mapFamily fun _ : J => f) = snd (sset J) X ≫ f :=
  rfl

/-- The members of a family of cylinders, as one cylinder. -/
def cylinder (h : J → (X ⊗ Δ[1] ⟶ Y)) : (sset J ⊗ X) ⊗ Δ[1] ⟶ Y :=
  (α_ _ _ _).hom ≫ mapFamily h

/-- The start of a cylinder of families. -/
theorem ι₀_cylinder (h : J → (X ⊗ Δ[1] ⟶ Y)) : ι₀ ≫ cylinder h = mapFamily fun j => ι₀ ≫ h j :=
  rfl

/-- The end of a cylinder of families. -/
theorem ι₁_cylinder (h : J → (X ⊗ Δ[1] ⟶ Y)) : ι₁ ≫ cylinder h = mapFamily fun j => ι₁ ≫ h j :=
  rfl

/-- A cylinder of families, restricted to a vertex of the parameters. -/
theorem whiskerRight_cylinder (h : J → (X ⊗ Δ[1] ⟶ Y)) (x : X _⦋0⦌) :
    lift (𝟙 (sset J)) (SSet.const x) ▷ Δ[1] ≫ cylinder h =
      mapFamily fun j => lift (SSet.const x) (𝟙 Δ[1]) ≫ h j :=
  rfl

/-- **Families with equivalent members are equivalent.** -/
theorem areNaturallyEquivalent_mapFamily {f g : J → (X ⟶ Y)}
    (h : ∀ j, AreNaturallyEquivalent (f j) (g j)) :
    AreNaturallyEquivalent (mapFamily f) (mapFamily g) := by
  choose H H₀ H₁ hH using h
  refine ⟨cylinder H, ?_, ?_, fun ⟨j, x⟩ => hH j x⟩
  · rw [ι₀_cylinder, funext H₀]
  · rw [ι₁_cylinder, funext H₁]

end FurtherTheory.DiscreteDiagram
