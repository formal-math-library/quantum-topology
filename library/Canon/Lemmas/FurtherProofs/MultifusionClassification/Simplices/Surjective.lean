/-
Surjective equivalences of linear Gray categories.
-/
import Canon.HigherFusion.FusionTwo.Classification.Action
import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.DualPair
import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential

/-!
# Surjective equivalences

A strict functor of linear Gray categories that is surjective on objects and an equivalence on the
categories of 1-morphisms is a weak equivalence.  Its source is multifusion if its target is, and
tensoring with an object of the source is an equivalence if tensoring with its image is one.

## Main results

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_of_surjective`
* `FurtherProofs.MultifusionClassification.isMultifusion_of_surjective`
* `FurtherProofs.MultifusionClassification.isEquivalence_of_square`
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

/-- A surjective equivalence is a weak equivalence. -/
theorem isWeakEquivalence_of_surjective {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {Φ : D ⟶ D'}
    (hs : ∀ i j, Function.Surjective (Φ.obj i j))
    (hΦ : ∀ i j x y, ((Φ.fn i j).map x y).IsEquivalence) :
    LinearGrayCat.Functor.IsWeakEquivalence Φ where
  isEquivalence := hΦ
  generates i j y := by
    obtain ⟨x, rfl⟩ := hs i j y
    exact (generates_id _ x).map (Φ.fn i j)

/-- A linear Gray monoid with a surjective equivalence to a multifusion 2-category is one. -/
theorem isMultifusion_of_surjective {C C' : LinearGrayCat.{w, u} k (Fin 1)} (Φ : C' ⟶ C)
    (hs : Function.Surjective (Φ.obj 0 0)) (hΦ : ∀ x y, ((Φ.fn 0 0).map x y).IsEquivalence)
    (h : C.IsMultifusion) : C'.IsMultifusion where
  isFiniteSemisimpleTwoCategory := by
    let F := ShortProofs.WeakEquivalence.toPseudofunctor (Φ.fn 0 0)
    have h₁ (x y) : (F.mapFunctor x y).Additive := ((Φ.fn 0 0).linear x y).1
    have h₂ (x y) : (F.mapFunctor x y).Linear k := ((Φ.fn 0 0).linear x y).2
    refine ShortProofs.HigherFusion.isFiniteSemisimpleTwoCategory_of_equivalence F hΦ
      (fun y => ?_) h.isFiniteSemisimpleTwoCategory
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, ⟨Bicategory.Equivalence.id (Φ.obj 0 0 x)⟩⟩
  hasDuals {i j} x := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    have hΦ' (i j) (x y : C'.hom i j) : ((Φ.fn i j).map x y).IsEquivalence := by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact hΦ x y
    obtain ⟨⟨y, hy⟩, z, hz⟩ := h.hasDuals (Φ.obj 0 0 x)
    obtain ⟨y, rfl⟩ := hs y
    obtain ⟨z, rfl⟩ := hs z
    exact ⟨⟨y, isDualPair_of_map Φ hΦ' hy⟩, z, isDualPair_of_map Φ hΦ' hz⟩

/-- Functors to 1-morphisms that agree up to their ends are equivalences together. -/
theorem isEquivalence_of_heq {A : Type*} [Category A] {B : LinearTwoCat.{w, u} k} {a b a' b' : B}
    (ha : a = a') (hb : b = b') {P : A ⥤ (a ⟶ b)} {Q : A ⥤ (a' ⟶ b')} (h : HEq P Q)
    [P.IsEquivalence] : Q.IsEquivalence := by
  subst ha hb
  obtain rfl := eq_of_heq h
  assumption

/-- Tensoring with a unit is an equivalence. -/
theorem isEquivalence_left_unit {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι} :
    (D.left (l := j) (D.unit i)).IsEquivalence :=
  ⟨fun x y => isEquivalence_of_heq (P := 𝟭 (x ⟶ y)) (D.unit_tensor x).symm (D.unit_tensor y).symm
    (D.left_unit x y).symm, fun c => ⟨c, by rw [D.unit_tensor]; exact ⟨.id c⟩⟩⟩

/-- A strict 2-functor is an equivalence if it is covered by one along a surjective equivalence. -/
theorem isEquivalence_of_square {B B' C C' : LinearTwoCat.{w, u} k} {l : B → B'} {l' : C → C'}
    {p : B → C} {p' : B' → C'} {L : LinearTwoFun B B' l} {L' : LinearTwoFun C C' l'}
    {P : LinearTwoFun B C p} {P' : LinearTwoFun B' C' p'} (h₀ : ∀ x, p' (l x) = l' (p x))
    (h : ∀ x y, HEq (L.map x y ⋙ P'.map _ _) (P.map x y ⋙ L'.map _ _))
    (hs : Function.Surjective p) (hP : ∀ x y, (P.map x y).IsEquivalence)
    (hP' : ∀ x y, (P'.map x y).IsEquivalence) (hL' : L'.IsEquivalence) : L.IsEquivalence := by
  refine ⟨fun x y => ?_, fun c => ?_⟩
  · have := hL'.1 (p x) (p y)
    have := isEquivalence_of_heq (h₀ x).symm (h₀ y).symm (h x y).symm
    exact Functor.isEquivalence_of_comp_right _ (P'.map (l x) (l y))
  · obtain ⟨d, ⟨e⟩⟩ := hL'.2 (p' c)
    obtain ⟨b, rfl⟩ := hs d
    rw [← h₀] at e
    exact ⟨b, ShortProofs.HigherFusion.nonempty_equivalence_of_map
      (ShortProofs.WeakEquivalence.toPseudofunctor P') hP' e⟩

end FurtherProofs.MultifusionClassification
