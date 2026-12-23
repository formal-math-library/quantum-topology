/-
Framed tangles without directions as values of tangle diagrams.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowValue
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Monoidal

/-!
# The framed tangles are the values of tangle diagrams

In the braided category of framed tangles without directions the powers of a point are all the
objects, and every morphism between them is the value of a tangle diagram: it is made of minima,
maxima and crossings.

## Main definitions

* `FurtherNotions.UndirectedTangleCat.IsValue`: a framed tangle is the value of a tangle diagram, its
  ends being read as powers of the point.

## Main results

* `TubaWenzl.IsTangleValue.beside`: values of tangle diagrams side by side.
* `FurtherNotions.UndirectedTangleCat.tensorPow_point_card`: every object is a power of the point.
* `FurtherNotions.UndirectedTangleCat.isTangleValue`: every framed tangle is the value of a diagram.
-/

open BraidRep (tensorPow)
open CategoryTheory MonoidalCategory TangleB TubaWenzl

noncomputable section

namespace TubaWenzl

universe v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] {V : D}
  {p : ExactPairing V V} {a a' b b' : ℕ}

/-- Values of tangle diagrams side by side are values of tangle diagrams. -/
theorem IsTangleValue.beside {f : tensorPow V a ⟶ tensorPow V a'}
    {g : tensorPow V b ⟶ tensorPow V b'} (hf : IsTangleValue p a a' f)
    (hg : IsTangleValue p b b' g) : IsTangleValue p (b + a) (b' + a') (beside f g) := by
  obtain ⟨w, h, rfl⟩ := hf.exists_tangleValue_eq
  obtain ⟨w', h', rfl⟩ := hg.exists_tangleValue_eq
  obtain ⟨H, e⟩ := ((IsWordValue.self (p := p) h').left a').append ((IsWordValue.self h).right b)
  rw [← beside_comp, Category.comp_id, Category.id_comp] at e
  exact e ▸ .tangleValue _ _ _ H

/-- The numbers of ends of a tangle diagram may be written in another way. -/
theorem isTangleValue_cast_iff (ha : a = a') (hb : b' = b) (f : tensorPow V a' ⟶ tensorPow V b') :
    IsTangleValue p a b (eqToHom (congrArg (tensorPow V) ha) ≫ f ≫
      eqToHom (congrArg (tensorPow V) hb)) ↔ IsTangleValue p a' b' f := by
  subst ha hb
  simp

end TubaWenzl

namespace FurtherNotions.UndirectedTangleCat

variable {X Y Z X' Y' : UndirectedTangleCat} {m n : ℕ}

/-! ### Powers of the point -/

/-- The `n`th power of the point has `n` points. -/
theorem card_tensorPow_point : ∀ n : ℕ, (tensorPow point n).card = n
  | 0 => rfl
  | n + 1 => (Nat.add_comm 1 _).trans (congrArg (· + 1) (card_tensorPow_point n))

/-- Every object is a power of the point. -/
theorem tensorPow_point_card (X : UndirectedTangleCat) : tensorPow point X.card = X :=
  UndirectedTangleCat.ext (card_tensorPow_point _)

/-- A product of powers of the point is a power of the point. -/
theorem powAppend_eq : ∀ a b : ℕ, ∃ h, powAppend point a b = eqToIso h
  | 0, _ => ⟨UndirectedTangleCat.ext (Nat.zero_add _), rfl⟩
  | a + 1, b => by
    obtain ⟨h, e⟩ := powAppend_eq a b
    have hα : tensorPow point (a + 1) ⊗ tensorPow point b =
        point ⊗ tensorPow point a ⊗ tensorPow point b :=
      UndirectedTangleCat.ext (Nat.add_assoc _ _ _)
    have hw : ∀ {Y Z : UndirectedTangleCat} (h : Y = Z),
        point ◁ eqToHom h = eqToHom (congrArg (point ⊗ ·) h) := fun h => by
      subst h
      simp
    exact ⟨hα.trans (congrArg (point ⊗ ·) h), Iso.ext <| (congrArg (eqToHom hα ≫ ·)
      ((congrArg (fun i : _ ≅ _ => point ◁ i.hom) e).trans (hw h))).trans (eqToHom_trans _ _)⟩

/-! ### Values of diagrams -/

/-- The framed tangle `f` is the value of a tangle diagram, when its ends are read as powers of the
point. -/
def IsValue (f : X ⟶ Y) : Prop :=
  IsTangleValue exactPairing X.card Y.card
    (eqToHom X.tensorPow_point_card ≫ f ≫ eqToHom Y.tensorPow_point_card.symm)

theorem isValue_iff (f : tensorPow point m ⟶ tensorPow point n) :
    IsValue f ↔ IsTangleValue exactPairing m n f :=
  isTangleValue_cast_iff (card_tensorPow_point m) (card_tensorPow_point n).symm f

theorem isValue_cast_iff (h : X = X') (h' : Y' = Y) (f : X' ⟶ Y') :
    IsValue (eqToHom h ≫ f ≫ eqToHom h') ↔ IsValue f := by
  subst h h'
  simp

theorem isValue_eqToHom (h : X = Y) : IsValue (eqToHom h) := by
  subst h
  simpa [IsValue] using IsTangleValue.id (p := exactPairing) X.card

/-- Composites of values are values. -/
theorem IsValue.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsValue f) (hg : IsValue g) :
    IsValue (f ≫ g) := by
  have h := IsTangleValue.comp hf hg
  unfold IsValue
  simpa using h

/-- Values next to each other are values. -/
theorem IsValue.tensor {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : IsValue f) (hg : IsValue g) :
    IsValue (f ⊗ₘ g) := by
  obtain ⟨a, rfl⟩ : ∃ a, X = tensorPow point a := ⟨_, X.tensorPow_point_card.symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, Y = tensorPow point b := ⟨_, Y.tensorPow_point_card.symm⟩
  obtain ⟨a', rfl⟩ : ∃ a, X' = tensorPow point a := ⟨_, X'.tensorPow_point_card.symm⟩
  obtain ⟨b', rfl⟩ : ∃ b, Y' = tensorPow point b := ⟨_, Y'.tensorPow_point_card.symm⟩
  obtain ⟨h, e⟩ := powAppend_eq a a'
  obtain ⟨h', e'⟩ := powAppend_eq b b'
  have H := (isValue_iff _).2 (((isValue_iff f).1 hf).beside ((isValue_iff g).1 hg))
  rw [beside, e, e'] at H
  exact (isValue_cast_iff h.symm h' _).1 H

/-- No further strands on the right. -/
theorem isValue_of_whiskerRight {f : X ⟶ Y} (h : IsValue (f ▷ 𝟙_ _)) : IsValue f := by
  have e : f = eqToHom (UndirectedTangleCat.ext (Nat.add_zero _).symm) ≫ f ▷ 𝟙_ _ ≫
      eqToHom (UndirectedTangleCat.ext (Nat.add_zero _)) :=
    (Iso.eq_inv_comp (ρ_ X)).2 (rightUnitor_naturality f).symm
  rw [e]
  exact (isValue_cast_iff _ _ _).2 h

theorem isValue_braiding_hom : IsValue (β_ point point).hom := by
  have H := (isValue_iff _).2 (IsTangleValue.crossing (p := exactPairing) 0)
  rw [BraidRep.braidFirst_hom] at H
  exact isValue_of_whiskerRight ((isValue_cast_iff rfl rfl _).1 H)

theorem isValue_braiding_inv : IsValue (β_ point point).inv := by
  have H := (isValue_iff _).2 (IsTangleValue.crossingInv (p := exactPairing) 0)
  have e : (BraidRep.braidFirst point (tensorPow point 0)).inv = (α_ _ _ _).inv ≫
    (β_ point point).inv ▷ _ ≫ (α_ _ _ _).hom := by simp [BraidRep.braidFirst]
  rw [e] at H
  exact isValue_of_whiskerRight ((isValue_cast_iff rfl rfl _).1 H)

theorem isValue_cup : IsValue (X := 𝟙_ _) (Y := point ⊗ point) UndirectedTangle.cup :=
  isValue_of_whiskerRight ((isValue_cast_iff rfl rfl _).1
    ((isValue_iff _).2 (IsTangleValue.cup (p := exactPairing) 0)))

theorem isValue_cap : IsValue (X := point ⊗ point) (Y := 𝟙_ _) UndirectedTangle.cap :=
  isValue_of_whiskerRight ((isValue_cast_iff rfl rfl _).1
    ((isValue_iff _).2 (IsTangleValue.cap (p := exactPairing) 0)))

/-- A directed framed tangle that is made of crossings, minima and maxima is a value. -/
theorem isValue_forget {v w : List Bool} {F : FramedHom v w} (hF : F.IsGenerated) :
    ∀ {X Y : UndirectedTangleCat} (hX : List.length v = X.card) (hY : List.length w = Y.card),
      IsValue (forget (u := FT.of v) (v := FT.of w) F hX hY : X ⟶ Y) := by
  induction hF with
  | strands v =>
    intro X Y hX hY
    exact (forget_eqToHom (u := FT.of v) rfl hX hY).symm ▸ isValue_eqToHom _
  | crossing p s t =>
    intro X Y hX hY
    obtain rfl : X = point ⊗ point := UndirectedTangleCat.ext hX.symm
    obtain rfl : Y = point ⊗ point := UndirectedTangleCat.ext hY.symm
    cases p
    · exact (congrArg (forget (u := FT.of [s, t]) (v := FT.of [t, s]) · hX hY)
        (Homfly.crossing_false_eq_braiding s t)).trans (crossIso_inv rfl rfl).symm ▸
          isValue_braiding_inv
    · exact (congrArg (forget (u := FT.of [s, t]) (v := FT.of [t, s]) · hX hY)
        (Homfly.crossing_true_eq_braiding s t)).trans (crossIso_hom rfl rfl).symm ▸
          isValue_braiding_hom
  | cup s =>
    intro X Y hX hY
    obtain rfl : X = 𝟙_ _ := UndirectedTangleCat.ext hX.symm
    obtain rfl : Y = point ⊗ point := UndirectedTangleCat.ext hY.symm
    exact (forget_coevaluation s).symm ▸ isValue_cup
  | cap s =>
    intro X Y hX hY
    obtain rfl : X = point ⊗ point := UndirectedTangleCat.ext hX.symm
    obtain rfl : Y = 𝟙_ _ := UndirectedTangleCat.ext hY.symm
    exact (forget_evaluation s).symm ▸ isValue_cap
  | @comp u v w F G _ _ hF hG =>
    intro X Y hX hY
    exact forget_comp (u := FT.of u) (v := FT.of v) (w := FT.of w) F G hX rfl hY ▸
      (hF (Y := ⟨v.length⟩) hX rfl).comp (hG (X := ⟨v.length⟩) rfl hY)
  | @tensor u v w z F G _ _ hF hG =>
    intro X Y hX hY
    obtain rfl : X = ⟨u.length⟩ ⊗ ⟨w.length⟩ :=
      UndirectedTangleCat.ext (hX.symm.trans List.length_append)
    obtain rfl : Y = ⟨v.length⟩ ⊗ ⟨z.length⟩ :=
      UndirectedTangleCat.ext (hY.symm.trans List.length_append)
    exact forget_tensorHom (u := FT.of u) (v := FT.of v) (u' := FT.of w) (v' := FT.of z) F G
      rfl rfl rfl rfl ▸ (hF rfl rfl).tensor (hG rfl rfl)

/-- **Every framed tangle without directions is the value of a tangle diagram.** -/
theorem isTangleValue (f : tensorPow point m ⟶ tensorPow point n) :
    IsTangleValue exactPairing m n f := by
  obtain ⟨u, v, F, hu, hv, rfl⟩ := exists_forget f
  exact (isValue_iff _).1 (isValue_forget (FramedHom.isGenerated F) hu hv)

end FurtherNotions.UndirectedTangleCat
