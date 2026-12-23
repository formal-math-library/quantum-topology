/-
Contexts of invertible bimodules over super vector spaces.
-/
import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Numbering
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.FiniteSets
import Canon.Lemmas.ShortProofs.HigherFusion.InvertibleContext

/-!
# Contexts of invertible bimodules

The contexts of invertible bimodules over super vector spaces on the sets `{0, …, n}`, with their
weak equivalences. They differ from strings of Witt equivalences in that their 2-categories of
morphisms may have zero objects.

## Main definitions

* `BimoduleContext k n`: the contexts on `n + 1` objects, as a category.
* `bimoduleNerve k`: the nerves of these categories, on which all maps of finite sets act.
* `NumberedBimodules k`: the category of contexts on finite sets.
-/

universe u

open CategoryTheory HigherFusion TensorCat Opposite

namespace FurtherProofs.MultifusionClassification

open ShortProofs.HigherFusion (InvertibleContext)

variable (k : Type u) [Field k]

/-- A context of invertible bimodules over super vector spaces, on `n + 1` objects. -/
structure BimoduleContext (n : ℕ) where
  /-- The linear Gray category with its central functor. -/
  toCentralCat : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1
  /-- Its bimodules are invertible. -/
  isInvertible : InvertibleContext k toCentralCat

namespace BimoduleContext

variable {k} {m n : ℕ}

/-- The morphisms are the weak equivalences. -/
instance category : Category (BimoduleContext k n) where
  Hom X Y := {Φ : X.toCentralCat ⟶ Y.toCentralCat //
    LinearGrayCat.Functor.IsWeakEquivalence Φ.functor}
  id X := ⟨𝟙 X.toCentralCat, LinearGrayCat.Functor.isWeakEquivalence_id _⟩
  comp Φ Ψ := ⟨Φ.1 ≫ Ψ.1, Φ.2.comp Ψ.2⟩
  id_comp Φ := Subtype.ext (Category.id_comp Φ.1)
  comp_id Φ := Subtype.ext (Category.comp_id Φ.1)
  assoc Φ Ψ Θ := Subtype.ext (Category.assoc Φ.1 Ψ.1 Θ.1)

/-- Restriction along a map of sets of objects. -/
def reindex (f : Fin (m + 1) → Fin (n + 1)) : BimoduleContext k n ⥤ BimoduleContext k m where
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

theorem reindex_id (n : ℕ) : reindex (k := k) (id : Fin (n + 1) → Fin (n + 1)) = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

theorem reindex_comp {l : ℕ} (f : Fin (l + 1) → Fin (m + 1)) (g : Fin (m + 1) → Fin (n + 1)) :
    reindex (k := k) (g ∘ f) = reindex g ⋙ reindex f :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- Precomposition of the central functors with the parity of super vector spaces. -/
def parityAction (n : ℕ) : IdInvolution (BimoduleContext k n) where
  app X := ⟨(CentralCat.twist (parity k)).app X.toCentralCat,
    LinearGrayCat.Functor.isWeakEquivalence_id _⟩
  naturality Φ := Subtype.ext ((CentralCat.twist (parity k)).naturality Φ.1)
  square X := Subtype.ext ((CentralCat.twist (parity k)).square X.toCentralCat)

end BimoduleContext

/-- The nerves of the categories of contexts, on which all maps of finite sets act. -/
noncomputable def bimoduleNerve : FiniteSetsᵒᵖ ⥤ SSet.{u + 1} where
  obj S := nerve (BimoduleContext k S.unop.last)
  map f := nerveMap (BimoduleContext.reindex f.unop)
  map_id S := congrArg nerveMap (BimoduleContext.reindex_id S.unop.last)
  map_comp f g := congrArg nerveMap (BimoduleContext.reindex_comp g.unop f.unop)

/-- A context on a numbered finite set of objects. -/
structure NumberedBimodules where
  /-- The objects. -/
  objects : Numbers
  /-- The context. -/
  context : BimoduleContext k objects.last

namespace NumberedBimodules

variable {k}

/-- The morphisms are weak equivalences that may renumber the objects. -/
instance : Category (NumberedBimodules k) where
  Hom X Y := (σ : X.objects ⟶ Y.objects) ×
    (X.context ⟶ (BimoduleContext.reindex σ.toFun).obj Y.context)
  id X := ⟨𝟙 X.objects, 𝟙 X.context⟩
  comp f g := ⟨f.1 ≫ g.1, f.2 ≫ (BimoduleContext.reindex f.1.toFun).map g.2⟩
  id_comp f := Sigma.ext rfl (heq_of_eq (Category.id_comp f.2))
  comp_id f := Sigma.ext rfl (heq_of_eq (Category.comp_id f.2))
  assoc f g h := Sigma.ext rfl (heq_of_eq ((Category.assoc _ _ _).trans (congrArg (f.2 ≫ ·)
    ((BimoduleContext.reindex f.1.toFun).map_comp g.2
      ((BimoduleContext.reindex g.1.toFun).map h.2)).symm)))

/-- The set of objects of a context. -/
def numbers : NumberedBimodules k ⥤ Numbers where
  obj X := X.objects
  map f := f.1

/-- Precomposition of the central functors with the parity of super vector spaces. -/
def parityAction : IdInvolution (NumberedBimodules k) where
  app X := ⟨𝟙 X.objects, (BimoduleContext.parityAction X.objects.last).app X.context⟩
  naturality {X Y} f := by
    have h : f.2 ≫ (BimoduleContext.reindex f.1.toFun).map
        ((BimoduleContext.parityAction Y.objects.last).app Y.context) =
          (BimoduleContext.parityAction X.objects.last).app X.context ≫ f.2 :=
      (BimoduleContext.parityAction X.objects.last).naturality f.2
    exact congrArg (Sigma.mk f.1) h
  square X := Sigma.ext rfl (heq_of_eq
    ((BimoduleContext.parityAction X.objects.last).square X.context))

end NumberedBimodules

end FurtherProofs.MultifusionClassification
