/-
Shifts of complexes over smoothings commute with stacking and add up.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedClasses
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedEquiv
import Canon.Lemmas.FoamCategories.Kirby.StackUnitNaturality

/-!
# Shifted stacks

A stack of shifted complexes is the stack shifted by the sums, so shifts add up.  Complexes that
are homotopy equivalent up to a common shift of both degrees form an equivalence that passes to
stacks.

## Main definitions

* `FoamCat.IsShiftEquiv d X Y`: `X` is homotopy equivalent to `Y` moved by `d` in both degrees.

## Main results

* `FoamCat.nonempty_stack_shift`, `FoamCat.nonempty_shift_shift`: the laws of shifts.
* `FoamCat.IsShiftEquiv.stack`: stacks respect the equivalence.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {a b c n : ℕ}

/-- **Shifted factors give the shifted stack.** -/
theorem nonempty_stack_shift (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) (h q h' q' : ℤ) :
    Nonempty (((X.shift h q).stack (Y.shift h' q')).1 ≅
      ((X.stack Y).shift (h + h') (q + q')).1) := by
  let s : Fin 2 → ℤ := fun i => match i with
    | ⟨0, _⟩ => q
    | ⟨1, _⟩ => q'
  let t : Fin 2 → ℤ := fun i => match i with
    | ⟨0, _⟩ => h
    | ⟨1, _⟩ => h'
  obtain ⟨e₁⟩ := nonempty_boundedAboveOperation_shift
    (fun i => ShiftedDotted.shiftBy k (stackSizes a b c i) (s i))
    (ShiftedDotted.shiftBy k (a + c) (∑ i, s i))
    ((stackArcs a b c).shiftedDotOpShiftIso (isDrawable_stackArcs a b c) s)
    (isSlotAdditive_stackOp (R := k) (a := a) (b := b) (c := c))
    (isSlotAdditive_stackOp (R := k) (a := a) (b := b) (c := c)) (Or.inl rfl) t
    (stackFamily X.1 Y.1) (boundedAbove_stackFamily X.2 Y.2)
  have hs : ∑ i, s i = q + q' := Fin.sum_univ_two s
  have ht : ∑ i, t i = h + h' := Fin.sum_univ_two t
  rw [hs, ht] at e₁
  refine ⟨boundedAboveMapIso (hF := isSlotAdditive_stackOp) (hc := Or.inl rfl) _ _ ?_ ≪≫ e₁⟩
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact Iso.refl _
  | 1, _ => exact Iso.refl _

/-- A shift by `0` changes nothing. -/
theorem nonempty_shift_zero (X : TangleKom k n) : Nonempty ((X.shift 0 0).1 ≅ X.1) :=
  nonempty_shiftedComplex_zero n (Or.inl rfl) X.1

/-- Isomorphic complexes have isomorphic shifts. -/
def shiftMapIso {X Y : TangleKom k n} (e : X.1 ≅ Y.1) (h q : ℤ) :
    (X.shift h q).1 ≅ (Y.shift h q).1 :=
  shiftedComplexMapIso (ShiftedDotted.shiftBy k n q) h (Or.inl rfl) e

/-- Isomorphic factors give isomorphic stacks. -/
def stackMapIso {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)} (e : X.1 ≅ X'.1)
    (f : Y.1 ≅ Y'.1) : (X.stack Y).1 ≅ (X'.stack Y').1 :=
  stackComplexMapIso (Or.inl rfl) X.2 Y.2 X'.2 Y'.2 e f

/-- A shift is the stack with shifted straight strands on top. -/
theorem nonempty_shift_eq_stack (X : TangleKom k (a + b)) (h q : ℤ) :
    Nonempty ((X.shift h q).1 ≅ (((straightKom k b).shift h q).stack X).1) := by
  obtain ⟨e⟩ := nonempty_stack_shift (straightKom k b) X h q 0 0
  obtain ⟨z⟩ := nonempty_shift_zero X
  rw [add_zero, add_zero] at e
  exact ⟨(shiftMapIso (stackUnitAboveIso X) h q).symm ≪≫ e.symm ≪≫
    stackMapIso (Iso.refl _) z⟩

/-- **Shifts add up.** -/
theorem nonempty_shift_shift (X : TangleKom k (a + b)) (h q h' q' : ℤ) :
    Nonempty (((X.shift h' q').shift h q).1 ≅ (X.shift (h + h') (q + q')).1) := by
  obtain ⟨e⟩ := nonempty_shift_eq_stack (X.shift h' q') h q
  obtain ⟨f⟩ := nonempty_stack_shift (straightKom k b) X h q h' q'
  exact ⟨e ≪≫ f ≪≫ shiftMapIso (stackUnitAboveIso X) _ _⟩

/-- One smoothing shifted is that smoothing with the shifts. -/
def shiftSingleIso (O : Smoothing n) (h q h' q' : ℤ) :
    ((TangleKom.single (k := k) O h' q').shift h q).1 ≅
      (TangleKom.single (k := k) O (h + h') (q + q')).1 :=
  HomologicalComplex.isoOfSummandEquiv
    (fun p =>
      { toFun := fun x => ⟨by have : p - h = h' := x.down; omega⟩
        invFun := fun x => ⟨by have : p = h + h' := x.down; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    (fun _ _ => eqToIso (ShiftedDotted.eq_of_obj_eq rfl (add_comm q' q)))
    fun i j _ x y =>
      ((congrArg (· ≫ _) (show (((TangleKom.single (k := k) O h' q').shift h q).1.d i j x y) = 0
        from (ShiftedDotted.shiftBy k n q).map_zero _ _)).trans Limits.zero_comp).trans
          Limits.comp_zero.symm

variable (k) in
/-- Homotopy equivalence up to moving both degrees by `d`, for complexes with any numbers of
points on top. -/
def IsShiftEquiv (d : ℤ) {n b b' : ℕ} (X : TangleKom k (n + b)) (Y : TangleKom k (n + b')) :
    Prop :=
  ∃ h : b' = b, Nonempty (HomotopyEquiv X.1 (castTop h (Y.shift d d)).1)

namespace IsShiftEquiv

variable {b' b'' : ℕ} {X : TangleKom k (n + b)} {Y : TangleKom k (n + b')}
  {Z : TangleKom k (n + b'')} {d d' : ℤ}

/-- Isomorphic complexes are equivalent. -/
theorem of_iso {X Y : TangleKom k (n + b)} (e : X.1 ≅ Y.1) : IsShiftEquiv k 0 X Y :=
  let ⟨z⟩ := nonempty_shift_zero Y
  ⟨rfl, ⟨HomotopyEquiv.ofIso (e ≪≫ z.symm)⟩⟩

/-- The equivalence is symmetric. -/
theorem symm (h : IsShiftEquiv k d X Y) : IsShiftEquiv k (-d) Y X := by
  obtain ⟨rfl, ⟨e⟩⟩ := h
  obtain ⟨f⟩ := nonempty_homotopyEquiv_shiftedComplex (ShiftedDotted.shiftBy k (n + b') (-d))
    (-d) (Or.inl rfl) ⟨e⟩
  obtain ⟨g⟩ := nonempty_shift_shift Y (-d) (-d) d d
  obtain ⟨z⟩ := nonempty_shift_zero Y
  rw [neg_add_cancel] at g
  exact ⟨rfl, ⟨((f.trans (HomotopyEquiv.ofIso (g ≪≫ z)))).symm⟩⟩

/-- The equivalence is transitive, the moves adding up. -/
theorem trans (h : IsShiftEquiv k d X Y) (h' : IsShiftEquiv k d' Y Z) :
    IsShiftEquiv k (d + d') X Z := by
  obtain ⟨rfl, ⟨e⟩⟩ := h
  obtain ⟨rfl, ⟨f⟩⟩ := h'
  obtain ⟨f'⟩ := nonempty_homotopyEquiv_shiftedComplex (ShiftedDotted.shiftBy k (n + b'') d) d
    (Or.inl rfl) ⟨f⟩
  obtain ⟨g⟩ := nonempty_shift_shift Z d d d' d'
  exact ⟨rfl, ⟨(e.trans f').trans (HomotopyEquiv.ofIso g)⟩⟩

/-- **Stacks respect the equivalence.** -/
theorem stack {c' : ℕ} {X : TangleKom k (b + c)} {X' : TangleKom k (b' + c')}
    {Y : TangleKom k (a + b)} {Y' : TangleKom k (a + b')} (hb : b' = b)
    (hX : IsShiftEquiv k d X (hb ▸ X')) (hY : IsShiftEquiv k d' Y Y') :
    IsShiftEquiv k (d + d') (X.stack Y) (X'.stack Y') := by
  subst hb
  obtain ⟨rfl, hX⟩ := hX
  obtain ⟨_, hY⟩ := hY
  obtain ⟨e⟩ := nonempty_stack_shift X' Y' d d d' d'
  obtain ⟨f⟩ := nonempty_homotopyEquiv_stackComplex (hc := Or.inl rfl) X.2 Y.2 (X'.shift d d).2
    (Y'.shift d' d').2 hX hY
  exact ⟨rfl, ⟨f.trans (HomotopyEquiv.ofIso e)⟩⟩

end IsShiftEquiv

end FoamCat

end
