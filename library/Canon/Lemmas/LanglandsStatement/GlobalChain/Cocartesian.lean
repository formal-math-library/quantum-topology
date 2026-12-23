import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.LanglandsSpectral.HK.GlobalChainPush
import Mathlib.CategoryTheory.Products.Basic

/-!
# Morphisms of points with chains are cocartesian

Every morphism of points with chains is cocartesian over the operations and the algebras.  So one
with invertible operation and map of algebras is invertible, and the points over one operation and
one algebra form a groupoid.

## Main results

* `LanglandsStatement.GlobalChain.isStronglyCocartesian`
* `LanglandsStatement.GlobalChain.isIso_of_isIso`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry

namespace LanglandsStatement.GlobalChain

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B : GlobalChain.{u, w} X G}

/-- The operation and the algebra of a point. -/
abbrev toBase : GlobalChain.{u, w} X G ⥤ ModuleOperation.{w} × CommAlgCat.{u} k :=
  toOperation.prod' toAlgebra

/-- **Every morphism of points with chains is cocartesian** over the operations and the algebras. -/
theorem isStronglyCocartesian (f : A ⟶ B) :
    (toBase (X := X) (G := G)).IsStronglyCocartesian ((toBase (X := X) (G := G)).map f) f :=
  DerivedGeometry.ClassicalPrestack.isStronglyCocartesian_of_unique _ f fun {C} g m h => by
    obtain ⟨χ, ⟨h₁, h₂, h₃⟩, hu⟩ := LanglandsSpectral.GlobalChain.existsUnique_factor f m g.1 g.2
      (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm
    exact ⟨χ, ⟨Prod.ext h₁ h₂, h₃⟩, fun χ' h' =>
      hu χ' ⟨congrArg Prod.fst h'.1, congrArg Prod.snd h'.1, h'.2⟩⟩

/-- A morphism of points with invertible operation and map of algebras is invertible. -/
theorem isIso_of_isIso (f : A ⟶ B) [h : IsIso (toOperation.map f)] [h' : IsIso (toAlgebra.map f)] :
    IsIso f :=
  have := isStronglyCocartesian f
  have : IsIso ((toBase (X := X) (G := G)).map f) := (isIso_prod_iff _ _).2 ⟨h, h'⟩
  Functor.IsStronglyCocartesian.isIso_of_base_isIso (toBase (X := X) (G := G))
    ((toBase (X := X) (G := G)).map f) f

end LanglandsStatement.GlobalChain

end
