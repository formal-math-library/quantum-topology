/-
Base changes and dense embeddings of multifusion 2-categories are multifusion.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Condensed
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SubcategorySemisimple
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Adjoints
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Dense
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.DualPair
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Recognition
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.RetractDuals
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Semisimple
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Sums

/-!
# Base changes of multifusion 2-categories are multifusion

Let the values of a strict functor from a multifusion 2-category have all objects of its target as
retracts.  If idempotents and separable monads on the values split in the target, it is multifusion
as soon as the 1-morphisms between the values are finite semisimple and have adjoints.

* `FurtherProofs.MultifusionClassification.isMultifusion_of_retracts`: the criterion.
* `FurtherProofs.MultifusionClassification.IsBaseChange.isMultifusion`: base changes to super
  vector spaces.
* `FurtherProofs.MultifusionClassification.IsDenseEmbedding.isMultifusion`: dense embeddings.
-/

universe w w' v u v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion TensorCat Limits

namespace FurtherProofs.MultifusionClassification

/-- Finite semisimplicity passes along linear equivalences. -/
theorem isFiniteSemisimple_of_isEquivalence {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A]
    [Preadditive A] [Linear k A] {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B]
    (F : A ⥤ B) [F.IsEquivalence] [F.Additive] [F.Linear k] (hA : Linear.IsFiniteSemisimple k A) :
    Linear.IsFiniteSemisimple k B := by
  have := hA.1
  let G := F.asEquivalence.inverse
  have : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
  have : F.asEquivalence.functor.Linear k := inferInstanceAs (F.Linear k)
  exact Reduction.isFiniteSemisimple_of_closed G
    (fun _ Y _ => ⟨_, ⟨G.objObjPreimageIso Y⟩⟩)
    (fun X => ⟨_, biproduct.bicone _, ⟨biproduct.isBilimit _⟩, ⟨G.objObjPreimageIso _⟩⟩) hA

/-- Retracts of retracts are retracts. -/
theorem nonempty_retract_id_trans {B : Type u} [Bicategory.{w', v} B] {a b c : B} {l : a ⟶ b}
    {r : b ⟶ a} (h : Retract (𝟙 a) (l ≫ r)) {l' : b ⟶ c} {r' : c ⟶ b}
    (h' : Retract (𝟙 b) (l' ≫ r')) : Nonempty (Retract (𝟙 a) ((l ≫ l') ≫ r' ≫ r)) :=
  ⟨h.trans ((Retract.ofIso (whiskerRightIso (ρ_ l).symm r)).trans
    ((h'.map (precomp _ l ⋙ postcomp _ r)).trans (Retract.ofIso
      (whiskerRightIso (α_ _ _ _).symm r ≪≫ α_ _ _ _))))⟩

/-- A linear Gray monoid in which idempotents split is multifusion if all objects are retracts of
one object that has duals, on which separable monads split, and whose 1-endomorphisms have adjoints
and form a finite semisimple category. -/
theorem isMultifusion_of_retracts {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {D : LinearGrayCat.{u, u} k (Fin 1)} (a : D.hom 0 0) (h₁ : Linear.IsFiniteSemisimple k (a ⟶ a))
    (h₂ : ∀ f : a ⟶ a, HasAdjoints f) (h₃ : ∀ b c : D.hom 0 0, IsIdempotentComplete (b ⟶ c))
    (h₄ : ∀ (p : a ⟶ a) [MonObj p], IsSeparableMonad p →
      ∃ (b : D.hom 0 0) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r), IsSplitEpi S.adj.counit)
    (h₅ : ∀ b : D.hom 0 0, ∃ (l : b ⟶ a) (r : a ⟶ b), Nonempty (Retract (𝟙 b) (l ≫ r)))
    (h₆ : ∃ z, D.IsDualPair a z) (h₇ : ∃ z, D.IsDualPair z a) : D.IsMultifusion := by
  have h := isFiniteSemisimpleTwoCategory_of_retracts (B := (D.hom 0 0).Obj) a h₁ h₂ h₃ h₄ h₅
  exact ⟨h, hasDuals_of_retracts h fun y => let ⟨l, r, i⟩ := h₅ y; ⟨a, l, r, i, h₆, h₇⟩⟩

/-- Strict functors preserve retracts of objects. -/
theorem LinearTwoFun.nonempty_retract_id {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k}
    {f : B → C} (F : LinearTwoFun B C f) {a b : B} {l : a ⟶ b} {r : b ⟶ a}
    (h : Retract (𝟙 a) (l ≫ r)) :
    Nonempty (Retract (𝟙 (f a)) ((F.map a b).obj l ≫ (F.map b a).obj r)) :=
  ⟨(Retract.ofIso (eqToIso (F.map_id a).symm)).trans ((h.map (F.map a a)).trans
    (Retract.ofIso (eqToIso (F.map_comp l r))))⟩

/-- **A linear Gray monoid with a dense embedding of a multifusion 2-category is multifusion** if
idempotents split and separable monads on values split. -/
theorem IsDenseEmbedding.isMultifusion {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {D D' : LinearGrayCat.{u, u} k (Fin 1)} {Φ : LinearGrayCat.Functor D D'}
    (hΦ : IsDenseEmbedding Φ) (hD : D.IsMultifusion)
    (h₁ : ∀ y y' : D'.hom 0 0, IsIdempotentComplete (y ⟶ y'))
    (h₂ : ∀ (x : D.hom 0 0) (p : (Φ.obj 0 0 x : D'.hom 0 0) ⟶ Φ.obj 0 0 x) [MonObj p],
      IsSeparableMonad p → ∃ (b : D'.hom 0 0) (l : Φ.obj 0 0 x ⟶ b) (r : b ⟶ Φ.obj 0 0 x)
        (S : MonadSplitting p l r), IsSplitEpi S.adj.counit) : D'.IsMultifusion := by
  obtain ⟨a, ha⟩ := hD.isFiniteSemisimpleTwoCategory.exists_forall_retract
  obtain ⟨⟨z, hz⟩, z', hz'⟩ := hD.hasDuals a
  refine isMultifusion_of_retracts (Φ.obj 0 0 a) ?_ (fun f => ?_) h₁ (h₂ a) (fun y => ?_)
    ⟨_, isDualPair_map Φ hz⟩ ⟨_, isDualPair_map Φ hz'⟩
  · have := (hΦ.isWeakEquivalence fun i j x y => by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y).1.toIsIdempotentComplete
      ).isEquivalence 0 0 a a
    have := ((Φ.fn 0 0).linear a a).1
    have := ((Φ.fn 0 0).linear a a).2
    exact isFiniteSemisimple_of_isEquivalence ((Φ.fn 0 0).map a a)
      (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple a a)
  · obtain ⟨g, ⟨r⟩⟩ := hΦ.exists_retract f
    obtain ⟨⟨g₁, ⟨a₁⟩⟩, g₂, ⟨a₂⟩⟩ := hD.isFiniteSemisimpleTwoCategory.hasAdjoints g
    have := h₁ (Φ.obj 0 0 a) (Φ.obj 0 0 a)
    exact Bicategory.HasAdjoints.of_retract ⟨⟨_, ⟨mapAdjunction (Φ.fn 0 0) a₁⟩⟩, _,
      ⟨mapAdjunction (Φ.fn 0 0) a₂⟩⟩ r
  · obtain ⟨x, l, r, ⟨i⟩⟩ := hΦ.exists_retract_id y
    obtain ⟨r', l', η, ε, h⟩ := ha x
    obtain ⟨j⟩ := LinearTwoFun.nonempty_retract_id (Φ.fn 0 0) ⟨η, ε, h⟩
    exact ⟨_, _, nonempty_retract_id_trans i j⟩

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] {t : SuperFiberFunctor k E}
  {X : CentralCat.{u, u} k (Fin 1) E} {Y : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

/-- **A base change of a multifusion 2-category to super vector spaces is multifusion** if
idempotents split, separable monads on values split, and every object is a retract of a value. -/
theorem IsBaseChange.isMultifusion [IsAlgClosed k] [CharZero k] [IsMultifusion k E]
    (hX : X.toGrayCat.IsMultifusion)
    {Φ : X ⟶ restricted t.functor Y} (hΦ : IsBaseChange Φ)
    (h₁ : ∀ y y' : Y.toGrayCat.hom 0 0, IsIdempotentComplete (y ⟶ y'))
    (h₂ : ∀ (x : X.toGrayCat.hom 0 0)
      (p : (Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0) ⟶ Φ.functor.obj 0 0 x) [MonObj p],
      IsSeparableMonad p → ∃ (b : Y.toGrayCat.hom 0 0) (l : Φ.functor.obj 0 0 x ⟶ b)
        (r : b ⟶ Φ.functor.obj 0 0 x) (S : MonadSplitting p l r), IsSplitEpi S.adj.counit)
    (h₃ : ∀ y : Y.toGrayCat.hom 0 0, ∃ (x : X.toGrayCat.hom 0 0) (l : y ⟶ Φ.functor.obj 0 0 x)
      (r : (Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0) ⟶ y), Nonempty (Retract (𝟙 y) (l ≫ r))) :
    Y.toGrayCat.IsMultifusion := by
  obtain ⟨a, ha⟩ := hX.isFiniteSemisimpleTwoCategory.exists_forall_retract
  obtain ⟨⟨z, hz⟩, z', hz'⟩ := hX.hasDuals a
  refine isMultifusion_of_retracts (Φ.functor.obj 0 0 a)
    (hΦ.isFiniteSemisimple t hX a a (hΦ.hasFiniteBiproducts t hX a a (h₁ _ _)) (h₁ _ _))
    (fun f => hΦ.hasAdjoints t hX h₁ f) h₁ (h₂ a) (fun y => ?_)
    ⟨_, isDualPair_map Φ.functor hz⟩ ⟨_, isDualPair_map Φ.functor hz'⟩
  obtain ⟨x, l, r, ⟨i⟩⟩ := h₃ y
  obtain ⟨r', l', η, ε, h⟩ := ha x
  obtain ⟨j⟩ := LinearTwoFun.nonempty_retract_id (Φ.functor.fn 0 0) ⟨η, ε, h⟩
  exact ⟨_, _, nonempty_retract_id_trans i j⟩

end FurtherProofs.MultifusionClassification
