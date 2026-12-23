/-
Two of three for weak equivalences of linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Generates

/-!
# Two of three for weak equivalences

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_of_comp`: if a weak equivalence
  followed by a strict functor is a weak equivalence, the strict functor is one.
* `FurtherProofs.MultifusionClassification.isWeakEquivalence_of_comp_right`: if a strict functor
  followed by a weak equivalence is a weak equivalence, the strict functor is one.
-/

universe w u

open CategoryTheory Bicategory HigherFusion Limits

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

/-- If a weak equivalence followed by a strict functor is a weak equivalence, the strict functor is
one. -/
theorem isWeakEquivalence_of_comp {ι : Type} {X Y Z : LinearGrayCat.{w, u} k ι} {Φ : X ⟶ Y}
    {Ψ : Y ⟶ Z}
    (hY : ∀ (i j : ι) (x y : Y.hom i j),
      HasFiniteBiproducts (x ⟶ y) ∧ IsIdempotentComplete (x ⟶ y))
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ)
    (h : LinearGrayCat.Functor.IsWeakEquivalence (Φ ≫ Ψ)) :
    LinearGrayCat.Functor.IsWeakEquivalence Ψ where
  isEquivalence i j := isEquivalence_map_of_generates (LinearGrayCat.Functor.fn Ψ i j)
    (hΦ.generates i j) (hY i j) fun x y => by
      have := hΦ.isEquivalence i j x y
      have h' : ((LinearGrayCat.Functor.fn Φ i j).map x y ⋙
        (LinearGrayCat.Functor.fn Ψ i j).map _ _).IsEquivalence := h.isEquivalence i j x y
      exact Functor.isEquivalence_of_comp_left ((LinearGrayCat.Functor.fn Φ i j).map x y) _
  generates i j z := by
    obtain ⟨n, a, f, g, s, r, h⟩ := h.generates i j z
    exact ⟨n, fun t => LinearGrayCat.Functor.obj Φ i j (a t), f, g, s, r, h⟩

/-- A strict 2-functor that is an equivalence on 1-morphisms reflects condensates of sums. -/
theorem isCondensate_of_map {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
    (hΦ : ∀ x y, (Φ.map x y).IsEquivalence) {α : Sort*} {p : α → B} {y : B}
    (hy : C.IsCondensate (fun t => F (p t)) (F y)) : B.IsCondensate p y := by
  obtain ⟨n, a, f, g, s, r, h⟩ := hy
  have := (Φ.linear y y).1
  let f' t := (Φ.map _ _).objPreimage (f t)
  let g' t := (Φ.map _ _).objPreimage (g t)
  let e t : (Φ.map y y).obj (f' t ≫ g' t) ≅ f t ≫ g t := eqToIso (Φ.map_comp _ _) ≪≫
    whiskerRightIso ((Φ.map _ _).objObjPreimageIso (f t)) _ ≪≫
    whiskerLeftIso _ ((Φ.map _ _).objObjPreimageIso (g t))
  refine ⟨n, a, f', g',
    fun t => (Φ.map y y).preimage (eqToHom (Φ.map_id y) ≫ s t ≫ (e t).inv),
    fun t => (Φ.map y y).preimage ((e t).hom ≫ r t ≫ eqToHom (Φ.map_id y).symm),
    (Φ.map y y).map_injective ?_⟩
  have h' (t : Fin n) : (Φ.map y y).map ((Φ.map y y).preimage (eqToHom (Φ.map_id y) ≫ s t ≫
      (e t).inv) ≫ (Φ.map y y).preimage ((e t).hom ≫ r t ≫ eqToHom (Φ.map_id y).symm)) =
        eqToHom (Φ.map_id y) ≫ (s t ≫ r t) ≫ eqToHom (Φ.map_id y).symm := by
    simp
  rw [(Φ.map y y).map_sum, Finset.sum_congr rfl fun t _ => h' t, ← Preadditive.comp_sum,
    ← Preadditive.sum_comp, h]
  simp

/-- If a strict functor followed by a weak equivalence is a weak equivalence, the strict functor is
one. -/
theorem isWeakEquivalence_of_comp_right {ι : Type} {X Y Z : LinearGrayCat.{w, u} k ι} {Φ : X ⟶ Y}
    {Ψ : Y ⟶ Z} (hΨ : LinearGrayCat.Functor.IsWeakEquivalence Ψ)
    (h : LinearGrayCat.Functor.IsWeakEquivalence (Φ ≫ Ψ)) :
    LinearGrayCat.Functor.IsWeakEquivalence Φ where
  isEquivalence i j x y := by
    have := hΨ.isEquivalence i j (Φ.obj i j x) (Φ.obj i j y)
    have : ((Φ.fn i j).map x y ⋙ (Ψ.fn i j).map _ _).IsEquivalence := h.isEquivalence i j x y
    exact Functor.isEquivalence_of_comp_right _ ((Ψ.fn i j).map _ _)
  generates i j y := isCondensate_of_map (Ψ.fn i j) (hΨ.isEquivalence i j) (h.generates i j _)

end FurtherProofs.MultifusionClassification
