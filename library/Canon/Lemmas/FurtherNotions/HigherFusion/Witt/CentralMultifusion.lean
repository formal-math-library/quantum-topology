import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.BraidedMultifusion
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralIso
import Canon.Lemmas.TensorCat.RevBraided

/-!
# Central multifusion categories

A 1-morphism from a braided multifusion category `B` to another one, `B'`, in the Morita 4-category
is a multifusion category `C` with a braided functor from `B ⊠ B'ʳᵉᵛ` to its Drinfeld centre, that
is, with braided functors from `B` and from `B'ʳᵉᵛ` whose images centralise each other.

## Main definitions

* `FurtherNotions.MugerFibre.CentralMultifusion k`: these multifusion categories with their
  equivalences.
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace FurtherNotions.MugerFibre

/-- Central multifusion categories, the 1-morphisms `B₁ ↛ B₂` of the Morita 4-category of braided
multifusion categories: multifusion categories `C` with a braided functor from `B₁ ⊠ B₂ʳᵉᵛ` to the
Drinfeld centre of `C`, that is, braided functors from `B₁` and from `B₂ʳᵉᵛ` whose images centralise
each other. -/
structure CentralMultifusion (k : Type 1) [Field k] where
  /-- The braided multifusion category `B₁`. -/
  source : BraidedMultifusion k
  /-- The braided multifusion category `B₂`. -/
  target : BraidedMultifusion k
  /-- The objects of the category `C`. -/
  carrier : Type 1
  /-- The category. -/
  [category : Category.{1} carrier]
  /-- Addition of morphisms. -/
  [preadditive : Preadditive carrier]
  /-- Scalar multiplication of morphisms. -/
  [linear : Linear k carrier]
  /-- The tensor product. -/
  [monoidal : MonoidalCategory carrier]
  /-- It is a multifusion category. -/
  isMultifusion : IsMultifusion k carrier
  /-- The functor from `B₁` to the Drinfeld centre of `C`. -/
  ofSource : source.carrier ⥤ DrinfeldCenter carrier
  /-- It is braided. -/
  [braided_ofSource : ofSource.Braided]
  /-- It is linear. -/
  linear_ofSource : (ofSource ⋙ DrinfeldCenter.forget carrier).Additive ∧
    (ofSource ⋙ DrinfeldCenter.forget carrier).Linear k
  /-- The functor from `B₂ʳᵉᵛ` to the Drinfeld centre of `C`. -/
  ofTarget : RevBraided target.carrier ⥤ DrinfeldCenter carrier
  /-- It is braided. -/
  [braided_ofTarget : ofTarget.Braided]
  /-- It is linear. -/
  linear_ofTarget : (ofTarget ⋙ DrinfeldCenter.forget carrier).Additive ∧
    (ofTarget ⋙ DrinfeldCenter.forget carrier).Linear k
  /-- The images centralise each other. -/
  centralize (a : source.carrier) (b : RevBraided target.carrier) :
    Centralize (ofSource.obj a) (ofTarget.obj b)

namespace CentralMultifusion

variable {k : Type 1} [Field k]

instance (X : CentralMultifusion k) : Category.{1} X.carrier := X.category

instance (X : CentralMultifusion k) : Preadditive X.carrier := X.preadditive

instance (X : CentralMultifusion k) : Linear k X.carrier := X.linear

instance (X : CentralMultifusion k) : MonoidalCategory X.carrier := X.monoidal

instance (X : CentralMultifusion k) : IsMultifusion k X.carrier := X.isMultifusion

instance (X : CentralMultifusion k) : X.ofSource.Braided := X.braided_ofSource

instance (X : CentralMultifusion k) : X.ofTarget.Braided := X.braided_ofTarget

/-- Equivalences of central multifusion categories: braided equivalences of the two braided
categories and a monoidal equivalence of the multifusion category, all linear, with identifications
of the functors to the Drinfeld centres. -/
structure Hom (X Y : CentralMultifusion k) where
  /-- The equivalence on `B₁`. -/
  source : X.source ⟶ Y.source
  /-- The equivalence on `B₂`. -/
  target : X.target ⟶ Y.target
  /-- The equivalence on `C`. -/
  functor : X.carrier ⥤ Y.carrier
  /-- It is monoidal. -/
  [monoidal : functor.Monoidal]
  /-- It is linear. -/
  [additive : functor.Additive]
  /-- It is linear. -/
  [linear : functor.Linear k]
  /-- It is an equivalence. -/
  [isEquivalence : functor.IsEquivalence]
  /-- The identification of the functors from `B₁`. -/
  ofSource : CentralIso X.ofSource Y.ofSource source.functor functor
  /-- The identification of the functors from `B₂`. -/
  ofTarget : CentralIso X.ofTarget Y.ofTarget (RevBraided.map target.functor) functor

instance {X Y : CentralMultifusion k} (f : Hom X Y) : f.functor.Monoidal := f.monoidal

instance {X Y : CentralMultifusion k} (f : Hom X Y) : f.functor.Additive := f.additive

instance {X Y : CentralMultifusion k} (f : Hom X Y) : f.functor.Linear k := f.linear

instance {X Y : CentralMultifusion k} (f : Hom X Y) : f.functor.IsEquivalence := f.isEquivalence

/-- Equivalences with the same functors, tensor cells and identifications are equal. -/
theorem Hom.ext' {X Y : CentralMultifusion k} {f g : Hom X Y} (hs : f.source = g.source)
    (ht : f.target = g.target) (h : f.functor = g.functor) (hε : HEq (ε f.functor) (ε g.functor))
    (hμ : ∀ x y, HEq (μ f.functor x y) (μ g.functor x y))
    (hs' : ∀ a, HEq (f.ofSource.iso.hom.app a) (g.ofSource.iso.hom.app a))
    (ht' : ∀ a, HEq (f.ofTarget.iso.hom.app a) (g.ofTarget.iso.hom.app a)) : f = g := by
  rcases f with @⟨s, t, F, m, _, _, _, a, b⟩
  rcases g with @⟨s', t', F', m', _, _, _, a', b'⟩
  dsimp only at hs ht h hε hμ hs' ht'
  subst hs ht h
  obtain rfl : m = m' := Functor.Monoidal.toLaxMonoidal_injective F
    (Functor.LaxMonoidal.ext (eq_of_heq hε) (funext fun x => funext fun y => eq_of_heq (hμ x y)))
  obtain rfl : a = a' := CentralIso.ext' fun x => eq_of_heq (hs' x)
  obtain rfl : b = b' := CentralIso.ext' fun x => eq_of_heq (ht' x)
  rfl

instance : Category (CentralMultifusion k) where
  Hom := Hom
  id X :=
    { source := 𝟙 _
      target := 𝟙 _
      functor := 𝟭 _
      ofSource := CentralIso.refl _
      ofTarget := CentralIso.refl _ }
  comp f g :=
    { source := f.source ≫ g.source
      target := f.target ≫ g.target
      functor := f.functor ⋙ g.functor
      ofSource := f.ofSource.trans g.ofSource
      ofTarget := (f.ofTarget.trans g.ofTarget :) }
  id_comp f := Hom.ext' (Category.id_comp _) (Category.id_comp _) rfl (heq_of_eq (by simp))
    (fun _ _ => heq_of_eq (by simp)) (fun a => heq_of_eq (f.ofSource.refl_trans_app a))
    fun a => heq_of_eq (f.ofTarget.refl_trans_app a)
  comp_id f := Hom.ext' (Category.comp_id _) (Category.comp_id _) rfl (heq_of_eq (by simp))
    (fun _ _ => heq_of_eq (by simp)) (fun a => heq_of_eq (f.ofSource.trans_refl_app a))
    fun a => heq_of_eq (f.ofTarget.trans_refl_app a)
  assoc f g h := Hom.ext' (Category.assoc _ _ _) (Category.assoc _ _ _) rfl (heq_of_eq (by simp))
    (fun _ _ => heq_of_eq (by simp))
    (fun a => heq_of_eq (f.ofSource.trans_assoc_app g.ofSource h.ofSource a))
    fun a => heq_of_eq (f.ofTarget.trans_assoc_app g.ofTarget h.ofTarget a)

end CentralMultifusion

end FurtherNotions.MugerFibre
