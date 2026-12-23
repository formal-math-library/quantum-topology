/-
Kelly products of finite families of finitely cocomplete linear categories.
-/
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Kelly products of finite families

A functor of several variables, in finitely cocomplete `ℂ`-linear categories, that is right exact
in some of the variables and does not depend on the others, is a Kelly product of the former when
every such functor factors through it by a right exact functor, uniquely up to a unique
isomorphism.

## Main definitions

* `FurtherProofs.CatC.IsRex`: right exact linear functors.
* `FurtherProofs.CatC.IsMultiRex S T`: functors of several variables that are right exact in
  those in `S` and do not depend on the others.
* `FurtherProofs.CatC.IsKelly S q`: the functor `q` is a Kelly product of the variables in `S`.
-/

open CategoryTheory CategoryTheory.Limits

universe v u u' w

namespace FurtherProofs.CatC

/-- A right exact `ℂ`-linear functor. -/
structure IsRex {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {D : Type u'}
    [Category.{v} D] [Preadditive D] [Linear ℂ D] (F : C ⥤ D) : Prop where
  /-- It is additive. -/
  additive : F.Additive
  /-- It is linear. -/
  linear : F.Linear ℂ
  /-- It preserves finite colimits. -/
  preservesFiniteColimits : PreservesFiniteColimits F

variable {ι : Type w} {A : ι → Type u} [∀ i, Category.{v} (A i)]

/-- A functor into a product that runs through one of the factors and is constant in the others. -/
structure IsSlot (i : ι) (φ : A i ⥤ ∀ j, A j) : Prop where
  /-- It is the identity in the given factor. -/
  eval : Nonempty (φ ⋙ Pi.eval A i ≅ 𝟭 (A i))
  /-- It is constant in the others. -/
  const : ∀ j ≠ i, ∃ b, Nonempty (φ ⋙ Pi.eval A j ≅ (Functor.const (A i)).obj b)

variable [∀ i, Preadditive (A i)] [∀ i, Linear ℂ (A i)]

/-- A functor of several variables that is right exact in each variable in `S` and does not depend
on the others. -/
structure IsMultiRex (S : Set ι) {E : Type u'} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    (T : (∀ i, A i) ⥤ E) : Prop where
  /-- It is right exact in the variables in `S`. -/
  isRex : ∀ i ∈ S, ∀ φ : A i ⥤ ∀ j, A j, IsSlot i φ → IsRex (φ ⋙ T)
  /-- It does not depend on the other variables. -/
  isIso_map : ∀ {a b : ∀ i, A i} (f : a ⟶ b), (∀ i ∈ S, IsIso (f i)) → IsIso (T.map f)

/-- A functor of several variables exhibits `K` as the Kelly product of the variables in `S`: it
is right exact in these and does not depend on the others, and restriction along it is an
equivalence from the right exact functors on `K` to the functors of this kind, for all finitely
cocomplete linear targets. -/
structure IsKelly (S : Set ι) {K : Type u'} [Category.{v} K] [Preadditive K] [Linear ℂ K]
    (q : (∀ i, A i) ⥤ K) : Prop where
  /-- It is right exact in the variables in `S` and does not depend on the others. -/
  isMultiRex : IsMultiRex S q
  /-- Restriction is fully faithful. -/
  existsUnique : ∀ {E : Type 1} [Category.{v} E] [Preadditive E] [Linear ℂ E] {G G' : K ⥤ E},
    IsRex G → IsRex G' → ∀ η : q ⋙ G ⟶ q ⋙ G', ∃! θ : G ⟶ G', Functor.whiskerLeft q θ = η
  /-- Restriction is essentially surjective. -/
  exists_extension : ∀ {E : Type 1} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    [HasFiniteColimits E] {T : (∀ i, A i) ⥤ E}, IsMultiRex S T →
      ∃ G : K ⥤ E, IsRex G ∧ Nonempty (q ⋙ G ≅ T)

end FurtherProofs.CatC
