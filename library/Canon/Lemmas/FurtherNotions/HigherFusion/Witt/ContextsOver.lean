import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Restrict
import Canon.Lemmas.FurtherNotions.CentralEnd.Lift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.VecG.SuperLine

/-!
# Witt equivalences over a symmetric multifusion category

The contexts whose realisation is the Witt space over `sVect` make sense over every braided category
`E`.  They are restricted along braided equivalences, and this is an equivalence on nerves.

## Main definitions

* `FurtherNotions.MugerFibre.ContextOver k E n`: strings of `n` Witt equivalences over `E`.
* `FurtherNotions.MugerFibre.SymmetricMultifusion k`: symmetric multifusion categories and their braided
  equivalences.

## Main results

* `FurtherNotions.MugerFibre.isWeakEquivalence_restrictContexts`: restriction along an equivalence.
-/

universe v₁ v₂ u₁ u₂ w u

open CategoryTheory MonoidalCategory HigherFusion TensorCat
open HigherCat (IsWeakEquivalence)
open FurtherProofs.MultifusionClassification

namespace FurtherNotions.MugerFibre

section Restrict

variable {k : Type w} [Field k] {ι ι' : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E']

/-- Categories that are nondegenerate over `E'` are so over equivalent categories. -/
theorem isNondegenerateOver_comp (t : E ⥤ E') [t.Braided] [t.Additive] [t.Linear k]
    [t.IsEquivalence] {B : Type*} [Category* B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] {F : E' ⥤ B} [F.Braided] (h : IsNondegenerateOver k F) :
    IsNondegenerateOver k (t ⋙ F) := by
  obtain ⟨h₁, ⟨_, _⟩, ⟨_, _⟩, h₂⟩ := h
  refine ⟨h₁, ⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩, ?_⟩
  rw [← h₂]
  exact Functor.essImage_comp_of_essSurj ..

/-- Witt equivalences over `E'` are so over equivalent categories. -/
theorem isWittEquivalence_restricted (t : E ⥤ E') [t.Braided] [t.Additive] [t.Linear k]
    [t.IsEquivalence] {X : CentralCat.{w, u} k ι E'} {i j : ι} {x : X.toGrayCat.hom i j}
    (h : X.IsWittEquivalence x) : (restricted t X).IsWittEquivalence x := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨_, _⟩ := h₃.fullyFaithful
  exact ⟨isNondegenerateOver_comp t h₁, isNondegenerateOver_comp t h₂,
    { h₃ with
      isMonoidal := (restricted t X).central.isMonoidal_centreIso x
      fullyFaithful :=
        ⟨inferInstanceAs (t ⋙ X.central.fn j ⋙ X.toGrayCat.centralLeft x).Full,
          inferInstanceAs (t ⋙ X.central.fn j ⋙ X.toGrayCat.centralLeft x).Faithful⟩
      essImage_eq := (Functor.essImage_comp_of_essSurj (F := t)
        (G := X.central.fn j ⋙ X.toGrayCat.centralLeft x)).trans h₃.essImage_eq }⟩

end Restrict

section Over

variable (k : Type w) [Field k] (E : Type u₁) [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E]

/-- Strings of `E`-Witt equivalences: the contexts of `WittContext` with any braided category `E` in
place of super vector spaces. -/
def ContextOver (n : ℕ) : Type _ := InducedWideCategory (CentralCat.{w, u} k (Fin (n + 1)) E)
  (fun X : {X : CentralCat.{w, u} k (Fin (n + 1)) E //
    (∀ i, (X.toGrayCat.hom i i).Generates fun _ : PUnit.{1} => X.toGrayCat.unit i) ∧
    (∀ i j, Nonempty (X.toGrayCat.hom i j) ∧ ∀ x y : X.toGrayCat.hom i j,
      X.IsWittEquivalence x ∧ Linear.IsFiniteSemisimple k (x ⟶ y) ∧
        ∀ f : x ⟶ y, Bicategory.HasAdjoints f) ∧
    X.toGrayCat.HasDuals} => X.1) CentralCat.weakEquivalences

instance (n : ℕ) : Category (ContextOver.{v₁, u₁, w, u} k E n) :=
  inferInstanceAs (Category (InducedWideCategory _ _ _))

/-- Restriction of contexts along a map of sets of objects. -/
def reindexOver {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    ContextOver.{v₁, u₁, w, u} k E n ⥤ ContextOver.{v₁, u₁, w, u} k E m where
  obj X := ⟨X.1.reindex f, fun i => X.2.1 (f i), fun i j => ⟨(X.2.2.1 (f i) (f j)).1, fun x y =>
    let h := (X.2.2.1 (f i) (f j)).2 x y
    ⟨⟨h.1.1, h.1.2, h.1.3⟩, h.2⟩⟩, fun x => X.2.2.2 x⟩
  map Φ := ⟨CentralCat.reindexHom f Φ.1, fun i => Φ.2 (f i)⟩

end Over

section Strict

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type u₁} [Category.{v₁} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {E'' : Type u₁}
  [Category.{v₁} E''] [Preadditive E''] [Linear k E''] [MonoidalCategory E''] [BraidedCategory E'']
  (t : E ⥤ E') [t.Braided] [t.Additive] [t.Linear k] (t' : E' ⥤ E'') [t'.Braided] [t'.Additive]
  [t'.Linear k]

/-- Restriction along the identity is strictly the identity. -/
theorem restricted_id (X : CentralCat.{w, u} k ι E) : restricted (𝟭 E) X = X :=
  congrArg (CentralCat.mk X.toGrayCat) (CentralEnd.ext_centralFunctor rfl (heq_of_eq (funext
    fun i => Functor.Braided.toMonoidal_injective _ (Functor.Monoidal.toLaxMonoidal_injective _
      (Functor.LaxMonoidal.ext
        ((congrArg (_ ≫ ·) ((X.central.fn i).map_id _)).trans (Category.comp_id _))
        (funext₂ fun _ _ => (congrArg (_ ≫ ·) ((X.central.fn i).map_id _)).trans
          (Category.comp_id _)))))) HEq.rfl)

/-- Restriction along a composite is strictly the composite of the restrictions. -/
theorem restricted_comp (X : CentralCat.{w, u} k ι E'') :
    restricted (t ⋙ t') X = restricted t (restricted t' X) :=
  congrArg (CentralCat.mk X.toGrayCat) (CentralEnd.ext_centralFunctor rfl (heq_of_eq (funext
    fun i => Functor.Braided.toMonoidal_injective _ (Functor.Monoidal.toLaxMonoidal_injective _
      (Functor.LaxMonoidal.ext
        ((congrArg (_ ≫ ·) ((X.central.fn i).map_comp _ _)).trans (Category.assoc _ _ _).symm)
        (funext₂ fun _ _ => (congrArg (_ ≫ ·) ((X.central.fn i).map_comp _ _)).trans
          (Category.assoc _ _ _).symm))))) HEq.rfl)

/-- Morphisms between equal objects agree if their functors and compatibilities do. -/
theorem hom_heq {X X' Y Y' : CentralCat.{w, u} k ι E} {Φ : X ⟶ Y} {Φ' : X' ⟶ Y'} (hX : X = X')
    (hY : Y = Y') (h : HEq Φ.functor Φ'.functor)
    (h' : ∀ i e, HEq ((Φ.compat.iso i).hom.app e) ((Φ'.compat.iso i).hom.app e)) : HEq Φ Φ' := by
  subst hX hY
  exact heq_of_eq (CentralCat.Hom.ext' (eq_of_heq h) h')

/-- Restriction of contexts along a braided equivalence. -/
def restrictContexts [t.IsEquivalence] (n : ℕ) :
    ContextOver.{v₁, u₁, w, u} k E' n ⥤ ContextOver.{v₁, u₁, w, u} k E n where
  obj X := ⟨restricted t X.1, X.2.1, fun i j => ⟨(X.2.2.1 i j).1, fun x y =>
    have h := (X.2.2.1 i j).2 x y
    ⟨isWittEquivalence_restricted t h.1, h.2⟩⟩, X.2.2.2⟩
  map Φ := ⟨restrictHom t Φ.1, Φ.2⟩
  map_id X := InducedWideCategory.Hom.ext ((restrictOver t).map_id X.1)
  map_comp Φ Ψ := InducedWideCategory.Hom.ext ((restrictOver t).map_comp Φ.1 Ψ.1)

/-- Morphisms between equal contexts agree if their morphisms of central categories do. -/
theorem contexts_hom_heq {n : ℕ} {X X' Y Y' : ContextOver.{v₁, u₁, w, u} k E n} {Φ : X ⟶ Y}
    {Φ' : X' ⟶ Y'} (hX : X = X') (hY : Y = Y') (h : HEq Φ.1 Φ'.1) : HEq Φ Φ' := by
  subst hX hY
  exact heq_of_eq (InducedWideCategory.Hom.ext (eq_of_heq h))

/-- Restriction of contexts along the identity. -/
theorem restrictContexts_id (n : ℕ) :
    restrictContexts.{v₁, u₁, w, u} (k := k) (𝟭 E) n = 𝟭 _ :=
  Functor.hext (fun X => Subtype.ext (restricted_id X.1)) fun X Y Φ =>
    contexts_hom_heq (Subtype.ext (restricted_id X.1)) (Subtype.ext (restricted_id Y.1))
      (hom_heq (restricted_id X.1) (restricted_id Y.1) HEq.rfl fun i e =>
        heq_of_eq (restrictIso_app (𝟭 E) Φ.1 i e))

/-- Restriction of contexts along a composite. -/
theorem restrictContexts_comp [t.IsEquivalence] [t'.IsEquivalence] (n : ℕ) :
    restrictContexts.{v₁, u₁, w, u} (k := k) (t ⋙ t') n =
      restrictContexts t' n ⋙ restrictContexts t n :=
  Functor.hext (fun X => Subtype.ext (restricted_comp t t' X.1)) fun X Y Φ =>
    contexts_hom_heq (Subtype.ext (restricted_comp t t' X.1))
      (Subtype.ext (restricted_comp t t' Y.1))
      (hom_heq (restricted_comp t t' X.1) (restricted_comp t t' Y.1) HEq.rfl fun i e =>
        heq_of_eq ((restrictIso_app (t ⋙ t') Φ.1 i e).trans
          ((restrictIso_app t (restrictHom t' Φ.1) i e).trans
            (restrictIso_app t' Φ.1 i (t.obj e))).symm))

variable {t} in
/-- A monoidal isomorphism of braided equivalences gives a morphism of the restrictions. -/
def restrictContextsMap {t₁ : E ⥤ E'} [t₁.Braided] [t₁.Additive] [t₁.Linear k] [t.IsEquivalence]
    [t₁.IsEquivalence] (u : t ≅ t₁) [NatTrans.IsMonoidal u.hom] (n : ℕ) :
    restrictContexts.{v₁, u₁, w, u} (k := k) t n ⟶ restrictContexts t₁ n where
  app X := ⟨(restrictOverMap u).app X.1, fun i =>
    inferInstanceAs (𝟭 (X.1.toGrayCat.EndUnit i)).IsEquivalence⟩
  naturality _ _ Φ := InducedWideCategory.Hom.ext ((restrictOverMap u).naturality Φ.1)

/-- Restriction along the functor of a braided equivalence is a weak equivalence of nerves. -/
theorem isWeakEquivalence_restrictContexts_functor (e : E ≌ E') [e.functor.Braided]
    [e.functor.Additive] [e.functor.Linear k] (n : ℕ) :
    IsWeakEquivalence (nerveMap (restrictContexts.{v₁, u₁, w, u} (k := k) e.functor n)) := by
  let _ := inverseBraided e
  have h := isMonoidal_inverseMonoidal e
  have h₁ : NatTrans.IsMonoidal e.unitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.unit)
  have h₂ : NatTrans.IsMonoidal e.counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.counit)
  refine isWeakEquivalence_nerveMap_of_zigzag _ (restrictContexts e.inverse n) ?_ ?_
  · rw [← restrictContexts_comp, ← restrictContexts_id]
    exact .of_hom (restrictContextsMap e.counitIso n)
  · rw [← restrictContexts_comp, ← restrictContexts_id]
    exact .of_inv (restrictContextsMap e.unitIso n)

/-- Restriction along a braided equivalence is a weak equivalence of nerves. -/
theorem isWeakEquivalence_restrictContexts [t.IsEquivalence] (n : ℕ) :
    IsWeakEquivalence (nerveMap (restrictContexts.{v₁, u₁, w, u} (k := k) t n)) :=
  let _ : t.asEquivalence.functor.Braided := inferInstanceAs t.Braided
  have : t.asEquivalence.functor.Additive := inferInstanceAs t.Additive
  have : t.asEquivalence.functor.Linear k := inferInstanceAs (t.Linear k)
  isWeakEquivalence_restrictContexts_functor t.asEquivalence n

end Strict

/-! ### Symmetric multifusion categories -/

/-- Symmetric multifusion categories. -/
structure SymmetricMultifusion (k : Type w) [Field k] where
  /-- The objects of the category. -/
  carrier : Type 1
  /-- The category. -/
  [category : Category.{w} carrier]
  /-- Addition of morphisms. -/
  [preadditive : Preadditive carrier]
  /-- Scalar multiplication of morphisms. -/
  [linear : Linear k carrier]
  /-- The tensor product. -/
  [monoidal : MonoidalCategory carrier]
  /-- The braiding. -/
  [braidedCategory : BraidedCategory carrier]
  /-- It is a multifusion category. -/
  isMultifusion : IsMultifusion k carrier
  /-- The braiding is symmetric. -/
  symmetry (X Y : carrier) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _

namespace SymmetricMultifusion

variable {k : Type w} [Field k]

instance (A : SymmetricMultifusion k) : Category.{w} A.carrier := A.category

instance (A : SymmetricMultifusion k) : Preadditive A.carrier := A.preadditive

instance (A : SymmetricMultifusion k) : Linear k A.carrier := A.linear

instance (A : SymmetricMultifusion k) : MonoidalCategory A.carrier := A.monoidal

instance (A : SymmetricMultifusion k) : BraidedCategory A.carrier := A.braidedCategory

/-- Braided linear equivalences. -/
structure Hom (A B : SymmetricMultifusion k) where
  /-- The functor. -/
  functor : A.carrier ⥤ B.carrier
  /-- It is braided. -/
  [braided : functor.Braided]
  /-- It is linear. -/
  [additive : functor.Additive]
  /-- It is linear. -/
  [linear : functor.Linear k]
  /-- It is an equivalence. -/
  [isEquivalence : functor.IsEquivalence]

instance {A B : SymmetricMultifusion k} (f : Hom A B) : f.functor.Braided := f.braided

instance {A B : SymmetricMultifusion k} (f : Hom A B) : f.functor.Additive := f.additive

instance {A B : SymmetricMultifusion k} (f : Hom A B) : f.functor.Linear k := f.linear

instance {A B : SymmetricMultifusion k} (f : Hom A B) : f.functor.IsEquivalence := f.isEquivalence

/-- Braided equivalences with the same functor and tensor cells are equal. -/
theorem Hom.ext' {A B : SymmetricMultifusion k} {f g : Hom A B} (h : f.functor = g.functor)
    (hε : HEq (Functor.LaxMonoidal.ε f.functor) (Functor.LaxMonoidal.ε g.functor))
    (hμ : ∀ X Y, HEq (Functor.LaxMonoidal.μ f.functor X Y)
      (Functor.LaxMonoidal.μ g.functor X Y)) : f = g := by
  rcases f with @⟨F, bF, _, _, _⟩
  rcases g with @⟨G, bG, _, _, _⟩
  dsimp only at h hε hμ
  subst h
  obtain rfl : bF = bG := Functor.Braided.toMonoidal_injective F
    (Functor.Monoidal.toLaxMonoidal_injective F (Functor.LaxMonoidal.ext (eq_of_heq hε)
      (funext fun X => funext fun Y => eq_of_heq (hμ X Y))))
  rfl

instance : Category (SymmetricMultifusion k) where
  Hom := Hom
  id A := { functor := 𝟭 A.carrier }
  comp f g := { functor := f.functor ⋙ g.functor }
  id_comp f := Hom.ext' rfl
    (heq_of_eq ((congrArg (_ ≫ ·) (f.functor.map_id _)).trans (Category.comp_id _)))
    fun _ _ => heq_of_eq ((congrArg (_ ≫ ·) (f.functor.map_id _)).trans (Category.comp_id _))
  comp_id _ := Hom.ext' rfl (heq_of_eq (Category.id_comp _)) fun _ _ =>
    heq_of_eq (Category.id_comp _)
  assoc _ _ h := Hom.ext' rfl
    (heq_of_eq ((congrArg (_ ≫ ·) (h.functor.map_comp _ _)).trans (Category.assoc _ _ _).symm))
    fun _ _ => heq_of_eq
      ((congrArg (_ ≫ ·) (h.functor.map_comp _ _)).trans (Category.assoc _ _ _).symm)

end SymmetricMultifusion

/-- Super vector spaces. -/
noncomputable def superVec (k : Type w) [Field k] : SymmetricMultifusion k where
  carrier := (SuperVec k).1
  category := SuperVec.instCategory k
  preadditive := SuperVec.instPreadditive k
  linear := SuperVec.instLinear k
  monoidal := SuperVec.instMonoidalCategory k
  braidedCategory := (SuperVec.instSymmetricCategory k).toBraidedCategory
  isMultifusion := VecG.isFusion.toIsMultifusion
  symmetry X Y := SymmetricCategory.symmetry X Y

end FurtherNotions.MugerFibre
