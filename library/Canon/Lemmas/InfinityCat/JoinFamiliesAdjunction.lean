import Canon.InfinityCat.ProjectionMap
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.JoinFamiliesMonotone
import Canon.Lemmas.InfinityCat.JoinFamiliesUnit
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Right adjoints between join-semilattices as symmetric monoidal infinity-categories

A monotone map that preserves finite joins and has an upper adjoint gives a symmetric monoidal
functor between the families in two join-semilattices, whose functor of underlying
infinity-categories is left adjoint to the map of the upper adjoint.

## Main definitions and results

* `InfinityCat.JoinFam.joinCat`, `InfinityCat.JoinFam.lowerMap`, `InfinityCat.JoinFam.upperMap`.
* `InfinityCat.JoinFam.nonempty_adjunction`: the two maps are adjoint.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace JoinFam

open SymmetricMonoidalInfinityCategory

variable {L L' : Type w} [SemilatticeSup L] [OrderBot L] [SemilatticeSup L'] [OrderBot L']

variable (L) in
/-- A join-semilattice as a symmetric monoidal infinity-category. -/
abbrev joinCat : SymmetricMonoidalInfinityCategory.{w} :=
  ⟨nerve (JoinFam L), proj L, isSymmetricMonoidal_proj L⟩

/-- The map of families given by a monotone map that preserves finite joins is a symmetric
monoidal functor. -/
theorem isSymmetricMonoidalFunctor_mapMonotone (φ : L →o L') (h0 : φ ⊥ = ⊥)
    (h2 : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    IsSymmetricMonoidalFunctor (joinCat L) (joinCat L') (nerveMap (mapMonotone φ)) :=
  (isSymMonFunctor_nerveMap_mapMonotone_iff φ).2 ⟨h0, h2⟩

/-- The functor on one-member families given by a monotone map. -/
def memberMap (φ : L →o L') : Fibre L 1 ⥤ Fibre L' 1 where
  obj x := ⟨fun i => φ (x.mem i)⟩
  map f := ⟨fun i => φ.monotone (f.down i)⟩

/-- The functors of a Galois connection on one-member families are adjoint. -/
def memberAdjunction {φ : L →o L'} {ψ : L' →o L} (gc : GaloisConnection φ ψ) :
    memberMap φ ⊣ memberMap ψ :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => ⟨fun i => (gc _ _).1 (f.down i)⟩
          invFun := fun f => ⟨fun i => (gc _ _).2 (f.down i)⟩
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ } }

variable (L) in
/-- The one-member families, as the underlying infinity-category. -/
def toUnderlying : nerveQCat (Fibre L 1) ⟶ underlyingQCat (joinCat L) :=
  ObjectProperty.homMk (fibreIso (L := L) 1).hom

variable (L) in
/-- The inverse of the identification of the underlying infinity-category. -/
def ofUnderlying : underlyingQCat (joinCat L) ⟶ nerveQCat (Fibre L 1) :=
  ObjectProperty.homMk (fibreIso (L := L) 1).inv

/-- The map of underlying infinity-categories given by a monotone map. -/
def upperMap (ψ : L' →o L) : underlyingQCat (joinCat L') ⟶ underlyingQCat (joinCat L) :=
  (ofUnderlying L' ≫ nerveQCatMap (memberMap ψ)) ≫ toUnderlying L

/-- The map of underlying infinity-categories of the functor of a monotone map is the map of
one-member families. -/
theorem underlyingFunctor_eq (φ : L →o L') (h0 : φ ⊥ = ⊥) (h2 : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    (ofUnderlying L ≫ nerveQCatMap (memberMap φ)) ≫ toUnderlying L' =
      underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2) := by
  refine ObjectProperty.hom_ext _ ?_
  change ((fibreIso (L := L) 1).inv ≫ nerveMap (memberMap φ)) ≫ (fibreIso (L := L') 1).hom =
    underlyingMap (nerveMap (mapMonotone φ)) (nerveMap_mapMonotone_comp_proj φ)
  rw [Category.assoc, Iso.inv_comp_eq, ← cancel_mono (fibre (proj L') (NFin.pt 1)).ι,
    Category.assoc, Category.assoc]
  rfl

/-- The functors of a Galois connection between join-semilattices are adjoint. -/
theorem nonempty_adjunction {φ : L →o L'} {ψ : L' →o L} (gc : GaloisConnection φ ψ)
    (h0 : φ ⊥ = ⊥) (h2 : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y) :
    Nonempty (Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_mapMonotone φ h0 h2))
      (upperMap ψ)) := by
  rw [← underlyingFunctor_eq φ h0 h2]
  let a : Adjunction (nerveQCatMap (memberMap φ)) (nerveQCatMap (memberMap ψ)) :=
    { unit := nerveHomotopy (memberAdjunction gc).unit
      counit := nerveHomotopy (memberAdjunction gc).counit
      ι₀_unit := ι₀_nerveHomotopy _
      ι₁_unit := ι₁_nerveHomotopy _
      ι₀_counit := ι₀_nerveHomotopy _
      ι₁_counit := ι₁_nerveHomotopy _
      left_triangle := (exists_prisms_of_adjunction (memberAdjunction gc)).1
      right_triangle := (exists_prisms_of_adjunction (memberAdjunction gc)).2 }
  obtain ⟨b⟩ := Adjunction.nonempty_comp
    (Adjunction.ofIso (ofUnderlying L) (toUnderlying L) (fibreIso (L := L) 1).inv_hom_id
      (fibreIso (L := L) 1).hom_inv_id) a
  obtain ⟨c⟩ := Adjunction.nonempty_comp b
    (Adjunction.ofIso (toUnderlying L') (ofUnderlying L') (fibreIso (L := L') 1).hom_inv_id
      (fibreIso (L := L') 1).inv_hom_id)
  exact ⟨c⟩

end JoinFam

end InfinityCat

end
