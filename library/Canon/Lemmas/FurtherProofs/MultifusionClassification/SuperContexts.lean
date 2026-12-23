import Canon.Lemmas.FurtherProofs.MultifusionClassification.Contexts
import Canon.Lemmas.ShortProofs.HigherFusion.WittStrings

/-!
# Contexts with zero morphisms

A string of Witt equivalences over super vector spaces is a context of invertible bimodules without
zero morphisms.  Contexts that may have zero morphisms are closed under more constructions.

## Main definitions

* `FurtherProofs.MultifusionClassification.SuperContext`: the category of these contexts on a
  fixed finite set.
* `FurtherProofs.MultifusionClassification.superNerve`: the nerves of these categories.
* `FurtherProofs.MultifusionClassification.SuperContext.ofWitt`: the strings of Witt equivalences
  among them.
-/

universe u v₁ u₁

open CategoryTheory HigherFusion Opposite TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

variable (k : Type u) [Field k]

/-- A context of invertible bimodules over super vector spaces on the objects `0, …, n`. -/
structure SuperContext (n : ℕ) where
  /-- The linear Gray category with its central functor. -/
  toCentralCat : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1
  /-- It is a context of invertible bimodules. -/
  isInvertible : InvertibleContext k toCentralCat

namespace SuperContext

variable {k} {m n : ℕ}

/-- The morphisms are the weak equivalences. -/
instance : Category (SuperContext k n) where
  Hom X Y := {Φ : X.toCentralCat ⟶ Y.toCentralCat //
    LinearGrayCat.Functor.IsWeakEquivalence Φ.functor}
  id X := ⟨𝟙 X.toCentralCat, LinearGrayCat.Functor.isWeakEquivalence_id _⟩
  comp Φ Ψ := ⟨Φ.1 ≫ Ψ.1, Φ.2.comp Ψ.2⟩
  id_comp Φ := Subtype.ext (Category.id_comp Φ.1)
  comp_id Φ := Subtype.ext (Category.comp_id Φ.1)
  assoc Φ Ψ Θ := Subtype.ext (Category.assoc Φ.1 Ψ.1 Θ.1)

/-- Restriction along a map of sets of objects. -/
def reindex (f : Fin (m + 1) → Fin (n + 1)) : SuperContext k n ⥤ SuperContext k m where
  obj X :=
    { toCentralCat := X.toCentralCat.reindex f
      isInvertible :=
        { isFiniteSemisimple := fun i j => X.isInvertible.isFiniteSemisimple (f i) (f j)
          hasAdjoints := fun g => X.isInvertible.hasAdjoints g
          hasDuals := fun x => X.isInvertible.hasDuals x
          isFusion := fun i => X.isInvertible.isFusion (f i)
          mugerCenter_eq := fun i => X.isInvertible.mugerCenter_eq (f i)
          detectedByUnit := fun i => X.isInvertible.detectedByUnit (f i)
          exists_not_isZero := fun i j => X.isInvertible.exists_not_isZero (f i) (f j) } }
  map Φ := ⟨CentralCat.reindexHom f Φ.1,
    { isEquivalence := fun a b => Φ.2.isEquivalence (f a) (f b)
      generates := fun a b => Φ.2.generates (f a) (f b) }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Functors to the contexts. -/
def lift {A : Type u₁} [Category.{v₁} A]
    (F : A ⥤ CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1)
    (h : ∀ a, InvertibleContext k (F.obj a))
    (h' : ∀ {a b} (f : a ⟶ b), LinearGrayCat.Functor.IsWeakEquivalence (F.map f).functor) :
    A ⥤ SuperContext k n where
  obj a := ⟨F.obj a, h a⟩
  map f := ⟨F.map f, h' f⟩
  map_id a := Subtype.ext (F.map_id a)
  map_comp f g := Subtype.ext (F.map_comp f g)

/-- The contexts as linear Gray categories with central functors. -/
def forget : SuperContext k n ⥤ CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1 where
  obj X := X.toCentralCat
  map Φ := Φ.1

/-- The strings of Witt equivalences as contexts. -/
def ofWitt : WittContext.{u, u} k n ⥤ SuperContext k n where
  obj X := ⟨X.1, WittContext.invertibleContext X⟩
  map Φ := ⟨Φ.1, WittContext.isWeakEquivalence Φ⟩

end SuperContext

/-- The nerves of the categories of contexts, on which all maps of finite sets act. -/
noncomputable def superNerve : FiniteSetsᵒᵖ ⥤ SSet.{u + 1} where
  obj S := nerve (SuperContext k S.unop.last)
  map f := nerveMap (SuperContext.reindex f.unop)

/-- The strings of Witt equivalences among the contexts. -/
noncomputable def ofWittNerve : contextNerve k ⟶ superNerve k where
  app _ := nerveMap SuperContext.ofWitt

end FurtherProofs.MultifusionClassification
