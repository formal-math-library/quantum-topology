import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.HigherFusion.Suspension.UnitEndMonoidal
import Canon.Lemmas.TensorCat.SimpleFamily

/-!
# Endomorphisms of the unit under a homomorphism from a delooping

A monoidal homomorphism `F` from the delooping of a braided category `B` to a monoidal 2-category
`M` gives a functor from `B` to the endomorphisms of the unit of `M`. If it is a linear equivalence,
then the simple endomorphisms of the unit interchange with themselves by the scalars by which the
simple objects of `B` braid with themselves.

## Main definitions

* `FurtherTheory.unitEndFunctor`: the functor.

## Main results

* `FurtherTheory.isEquivalence_mapFunctor_of_equivalence`, `FurtherTheory.map₂_eq_smul_of_equivalence`:
  a homomorphism equivalent to one that is a linear equivalence on 1-cells is one.
* `FurtherTheory.exists_simple_endSwap_iff`: the scalars agree.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory MonoidalCategory Bicategory HigherFusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherTheory

/-- A homomorphism is an equivalence on 1-cells if it is equivalent to one that is. -/
theorem isEquivalence_mapFunctor_of_equivalence {A : Type*} [Bicategory A] {D : Type*}
    [Bicategory D] {P Q : A ⥤ᵖ D} (e : Bicategory.Equivalence P Q) (a b : A)
    [(Q.mapFunctor a b).IsEquivalence] : (P.mapFunctor a b).IsEquivalence := by
  obtain ⟨f, ⟨u⟩, ⟨v⟩⟩ := (TensorComparison.isEquivalence_app e a).1
  obtain ⟨g, ⟨u'⟩, ⟨v'⟩⟩ := (TensorComparison.isEquivalence_app e b).1
  have h₁ : (precomp (Q.obj b) (e.hom.app a)).IsEquivalence :=
    ((Bicategory.Equivalence.mkOfAdjointifyCounit u v).precompEquivalence _).isEquivalence_functor
  have h₂ : (postcomp (P.obj a) (e.hom.app b)).IsEquivalence :=
    ((Bicategory.Equivalence.mkOfAdjointifyCounit u' v').postcompEquivalence
      _).isEquivalence_functor
  have : (P.mapFunctor a b ⋙ postcomp (P.obj a) (e.hom.app b)).IsEquivalence :=
    Functor.isEquivalence_of_iso (e.hom.naturalityNatIso a b).symm
  exact Functor.isEquivalence_of_comp_right _ (postcomp (P.obj a) (e.hom.app b))

/-- Equivalent homomorphisms take the same 2-morphisms to multiples of each other. -/
theorem map₂_eq_smul_of_equivalence {k : Type w} [Field k] {A : Type*} [Bicategory A]
    {C : Type u₁} [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)]
    [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C] {F G : A ⥤ᵖ C}
    (e : Bicategory.Equivalence F G) {a b : A} {f g : a ⟶ b} {s t : f ⟶ g} {c : k}
    (h : G.map₂ s = c • G.map₂ t) : F.map₂ s = c • F.map₂ t := by
  obtain ⟨p, ⟨u⟩, -⟩ := (TensorComparison.isEquivalence_app e b).1
  refine eq_of_whiskerRight u.symm ?_
  rw [← cancel_mono (e.hom.naturality g).hom, e.hom.naturality_naturality, h,
    LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, e.hom.naturality_naturality]

/-- Conjugate endomorphisms are multiplication by the same scalars. -/
theorem eq_smul_iff_of_comp_eq {k : Type w} [Field k] {D : Type*} [Category* D] [Preadditive D]
    [Linear k D] {x y : D} (m : x ⟶ y) [IsIso m] {s : x ⟶ x} {t : y ⟶ y} (h : m ≫ t = s ≫ m)
    (c : k) : s = c • 𝟙 x ↔ t = c • 𝟙 y := by
  constructor
  · rintro rfl
    rw [← cancel_epi m, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  · rintro rfl
    rw [← cancel_mono m, ← h, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id]

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {C : Type u₁} [Bicategory.{w₁, v₁} C] {M : MonoidalBicategory C}
  (F : MonoidalHomomorphism (interchangeDelooping B) M)

/-- A monoidal homomorphism from the delooping of `B`, as a functor from `B` to the endomorphisms of
the unit. -/
def unitEndFunctor : B ⥤ (M.tensorUnit.unit ⟶ M.tensorUnit.unit) :=
  F.toPseudofunctor.endFunctor (interchangeDelooping B).tensorUnit.unit ⋙ F.ι.endFunctor

/-- It is an equivalence if the homomorphism is one on the endomorphisms of the point. -/
theorem isEquivalence_unitEndFunctor (h : (F.toPseudofunctor.mapFunctor (MonoidalSingleObj.star B)
    (MonoidalSingleObj.star B)).IsEquivalence) : (unitEndFunctor F).IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ (F.toPseudofunctor.endFunctor
    (interchangeDelooping B).tensorUnit.unit) F.ι.endFunctor h (endFunctor_isEquivalence F.ι)

variable {k : Type w} [Field k] [Preadditive B] [Linear k B] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)]

/-- It is linear if the homomorphism is equivalent to a linear one. -/
theorem linear_unitEndFunctor [LocallyLinear k C] {G : MonoidalSingleObj B ⥤ᵖ C}
    (e : Bicategory.Equivalence F.toPseudofunctor G)
    (h : ∀ {x y : MonoidalSingleObj.star B ⟶ MonoidalSingleObj.star B} (t : (x : B) ⟶ (y : B)) (c : k),
      G.map₂ (show x ⟶ y from c • t) = c • G.map₂ (show x ⟶ y from t)) :
    (unitEndFunctor F).Linear k where
  map_smul {x y} t c := by
    refine (congrArg (fun t => F.ι.hom ◁ t ▷ F.ι.inv) (map₂_eq_smul_of_equivalence e (h t c))).trans ?_
    rw [LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul]
    rfl

variable [(unitEndFunctor F).IsEquivalence] [(unitEndFunctor F).Linear k]
  (θ : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit)

/-- The braiding of `b` with itself is a scalar exactly if the interchange of its image is. -/
theorem endSwap_eq_smul_iff (b : B) (c : k) :
    (M.tensorUnit.endSwap θ ((unitEndFunctor F).obj b) ((unitEndFunctor F).obj b)).hom = c • 𝟙 _ ↔
      (β_ b b).hom = c • 𝟙 (b ⊗ b) := by
  let U := (interchangeDelooping B).tensorUnit.unit
  let b' : U ⟶ U := b
  let i₁ := Pseudofunctor.endFunctorMonoidal F.toPseudofunctor U
  let i₂ := Bicategory.Equivalence.endFunctorMonoidal F.ι
  let i := @Functor.Monoidal.instComp _ _ (instMonoidalCategoryHom U) _ _ _ _ _ _
    (F.toPseudofunctor.endFunctor U) F.ι.endFunctor i₁ i₂
  have h := UnitBraiding.map_endSwap F θ (θ := deloopTheta) b' b'
  refine (eq_smul_iff_of_comp_eq _ h c).trans (Iff.trans ?_ (unitEndFunctor F).map_injective.eq_iff)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  exact Eq.congr (congrArg (fun t => F.ι.hom ◁ F.map₂ t ▷ F.ι.inv) (endSwap_deloop deloopTheta b' b'))
    rfl

include F in
/-- **The simple endomorphisms of the unit interchange as the simple objects of `B` braid.** -/
theorem exists_simple_endSwap_iff (c : k) :
    (∃ f : M.tensorUnit.unit ⟶ M.tensorUnit.unit, Simple f ∧
        (M.tensorUnit.endSwap θ f f).hom = c • 𝟙 (f ≫ f)) ↔
      ∃ b : B, Simple b ∧ (β_ b b).hom = c • 𝟙 (b ⊗ b) := by
  constructor
  · rintro ⟨f, hf, h⟩
    let e := (unitEndFunctor F).objObjPreimageIso f
    let _ := UnitBraiding.endSwapBraided M.tensorUnit θ
    have := Simple.of_iso e
    exact ⟨_, Functor.simple_of_simple_obj (unitEndFunctor F) _, (endSwap_eq_smul_iff F θ _ c).1
      (TensorCat.braiding_self_eq_smul_of_iso (C := EndMonoidal M.tensorUnit.unit) e.symm h)⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨_, simple_obj (unitEndFunctor F) b, (endSwap_eq_smul_iff F θ b c).2 h⟩

end FurtherTheory

end
