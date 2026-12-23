/-
The quandle of the elements of order three of `PSL(2, 7)` and searches for colourings by it.
-/
import Canon.Lemmas.Diagram.QuandleColouring
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

/-!
# Colourings by the elements of order three of `PSL(2, 7)`

An element of order three of `PSL(2, 7)` has one lift to `SL(2, 7)` of trace `-1`, which is given
by three of its entries.  These 56 matrices are a quandle under conjugation, with the inverse as
its good involution.  The colourings of a diagram with eleven arcs are found from the colours of
a few arcs by stepping through its crossings.

## Main results

* `Knot.OrderThree.card_colouringsBy`: the colourings are counted at one colour of one dart.
* `Knot.OrderThree.length_le_card_colouringsAt`: seeds that fill in to different colourings bound
  the number of colourings from below.
-/

open Diagram Quandles Matrix

namespace Knot.OrderThree

/-- The entries `(a, b, c)` of a matrix `(a b; c -1-a)` over `ℤ/7`. -/
abbrev Entries : Type := ZMod 7 × ZMod 7 × ZMod 7

/-- The entries of the conjugate of the matrix of `q` by that of `p`, if the latter has
determinant `1`; it is computed in the natural numbers, with `6` for `-1`. -/
def conjEntries (p q : Entries) : Entries :=
  let a := p.1.val
  let b := p.2.1.val
  let c := p.2.2.val
  let d := 6 + 6 * a
  let e := q.1.val
  let f := q.2.1.val
  let g := q.2.2.val
  let h := 6 + 6 * e
  (Fin.ofNat 7 ((a * e + b * g) * d + 6 * ((a * f + b * h) * c)),
    Fin.ofNat 7 ((a * f + b * h) * a + 6 * ((a * e + b * g) * b)),
    Fin.ofNat 7 ((c * e + d * g) * d + 6 * ((c * f + d * h) * c)))

theorem conjEntries_eq (a b c e f g : ZMod 7) :
    conjEntries (a, b, c) (e, f, g) =
      ((a * e + b * g) * (-1 - a) - (a * f + b * (-1 - e)) * c,
        (a * f + b * (-1 - e)) * a - (a * e + b * g) * b,
        (c * e + (-1 - a) * g) * (-1 - a) - (c * f + (-1 - a) * (-1 - e)) * c) := by
  have h6 : (6 : ZMod 7) = -1 := by decide
  have hof : ∀ n : ℕ, (Fin.ofNat 7 n : ZMod 7) = (n : ZMod 7) := fun n => rfl
  simp only [conjEntries, hof, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h6]
  simp only [show ∀ x : ZMod 7, ((x.val : ℕ) : ZMod 7) = x from fun x => ZMod.natCast_zmod_val x]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- The entries of the adjugate. -/
def adjEntries (p : Entries) : Entries :=
  (Fin.ofNat 7 (6 + 6 * p.1.val), Fin.ofNat 7 (6 * p.2.1.val), Fin.ofNat 7 (6 * p.2.2.val))

theorem adjEntries_eq (a b c : ZMod 7) : adjEntries (a, b, c) = (-1 - a, -b, -c) := by
  revert a b c
  decide +kernel

/-- The matrices of determinant `1` and trace `-1` over `ℤ/7`, by their entries. -/
def Colour : Type := {p : Entries // p.1 * (-1 - p.1) - p.2.1 * p.2.2 = 1}

instance : DecidableEq Colour :=
  inferInstanceAs (DecidableEq {p : Entries // p.1 * (-1 - p.1) - p.2.1 * p.2.2 = 1})

instance : Fintype Colour :=
  inferInstanceAs (Fintype {p : Entries // p.1 * (-1 - p.1) - p.2.1 * p.2.2 = 1})

/-- The conjugate of one such matrix by another. -/
def conjColour (x y : Colour) : Colour :=
  ⟨conjEntries x.1 y.1, by
    obtain ⟨⟨a, b, c⟩, hp⟩ := x
    obtain ⟨⟨e, f, g⟩, hq⟩ := y
    rw [conjEntries_eq]
    simp only at hp hq ⊢
    linear_combination ((a * (-1 - a) - b * c + 1) * (e * (-1 - e) - f * g) +
      ((a * e + b * g) * (-1 - a) - (a * f + b * (-1 - e)) * c)) * hp + hq⟩

/-- The adjugate of such a matrix. -/
def adjColour (x : Colour) : Colour :=
  ⟨adjEntries x.1, by
    obtain ⟨⟨a, b, c⟩, hp⟩ := x
    rw [adjEntries_eq]
    simp only at hp ⊢
    linear_combination hp⟩

/-- The matrix of a colour. -/
def toSL (x : Colour) : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) :=
  ⟨!![x.1.1, x.1.2.1; x.1.2.2, -1 - x.1.1], by rw [det_fin_two_of]; exact x.2⟩

theorem toSL_injective : Function.Injective toSL := by
  intro x y h
  have h' := fun i j => congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 7) => A.1 i j) h
  exact Subtype.ext (Prod.ext (h' 0 0) (Prod.ext (h' 0 1) (h' 1 0)))

theorem toSL_adjColour (x : Colour) : toSL (adjColour x) = (toSL x)⁻¹ := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_inv]
  show !![_, _; _, _] = adjugate !![_, _; _, _]
  rw [adjugate_fin_two_of]
  obtain ⟨⟨a, b, c⟩, hp⟩ := x
  simp [adjColour, adjEntries_eq]

theorem toSL_conjColour (x y : Colour) :
    toSL (conjColour x y) = toSL x * toSL y * (toSL x)⁻¹ := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
  show !![_, _; _, _] = !![_, _; _, _] * !![_, _; _, _] * adjugate !![_, _; _, _]
  rw [adjugate_fin_two_of, mul_fin_two, mul_fin_two]
  obtain ⟨⟨a, b, c⟩, hp⟩ := x
  obtain ⟨⟨e, f, g⟩, hq⟩ := y
  simp only [conjColour, conjEntries_eq] at hp hq ⊢
  ext i j
  fin_cases i <;> fin_cases j
  · simp; ring
  · simp; ring
  · simp; ring
  · simp; linear_combination hp

instance : Shelf Colour where
  act := conjColour
  self_distrib {x y z} := toSL_injective (by simp only [toSL_conjColour]; group)

instance : Rack Colour where
  invAct x := conjColour (adjColour x)
  left_inv x y := toSL_injective (by
    show toSL (conjColour (adjColour x) (conjColour x y)) = _
    simp only [toSL_conjColour, toSL_adjColour]; group)
  right_inv x y := toSL_injective (by
    show toSL (conjColour x (conjColour (adjColour x) y)) = _
    simp only [toSL_conjColour, toSL_adjColour]; group)

instance : Quandle Colour where
  fix {x} := toSL_injective (by
    show toSL (conjColour x x) = _
    rw [toSL_conjColour]; group)

/-- The inverse is a good involution. -/
def inversion : Quandle.GoodInvolution Colour where
  inv := adjColour
  inv_inv x := toSL_injective (by simp only [toSL_adjColour, inv_inv])
  act_inv h x := toSL_injective (by
    show toSL (conjColour h (adjColour x)) = toSL (adjColour (conjColour h x))
    simp only [toSL_conjColour, toSL_adjColour]; group)
  inv_act _ _ := rfl

/-! ### Changing the colour of one dart -/

/-- The colourings of a diagram by the colours. -/
abbrev ColouringsBy (D : PD) : Type :=
  {κ : D.Dart → Colour //
    (∀ d, κ (D.edge d) = inversion.inv (κ d)) ∧ ∀ d, D.QuandleRule inversion κ d}

/-- The colourings with the colour `r` at the dart `d`. -/
abbrev ColouringsAt (D : PD) (d : D.Dart) (r : Colour) : Type :=
  {κ : ColouringsBy D // κ.1 d = r}

/-- Acting by a colour on a colouring gives a colouring. -/
def actColouring (D : PD) (u : Colour) (κ : ColouringsBy D) : ColouringsBy D :=
  ⟨fun d => u ◃ κ.1 d,
    fun d => by
      show u ◃ κ.1 (D.edge d) = inversion.inv (u ◃ κ.1 d)
      rw [κ.2.1, inversion.act_inv],
    fun d => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · show u ◃ κ.1 (D.opp d) = inversion.inv (u ◃ κ.1 d)
        rw [(κ.2.2 d).1 h, inversion.act_inv]
      · show u ◃ κ.1 (D.opp d) = inversion.inv ((u ◃ κ.1 (D.rot d)) ◃ (u ◃ κ.1 d))
        rw [(κ.2.2 d).2 h, inversion.act_inv, ← Shelf.self_distrib]⟩

/-- The number of colourings with a given colour at a dart is the same for conjugate colours. -/
theorem card_colouringsAt_act (D : PD) (d : D.Dart) (u r : Colour) :
    Nat.card (ColouringsAt D d (u ◃ r)) = Nat.card (ColouringsAt D d r) :=
  Nat.card_congr
    { toFun := fun κ => ⟨actColouring D (inversion.inv u) κ.1, by
        show inversion.inv u ◃ κ.1.1 d = r
        rw [κ.2, inversion.act_inv_act]⟩
      invFun := fun κ => ⟨actColouring D u κ.1, by
        show u ◃ κ.1.1 d = u ◃ r
        rw [κ.2]⟩
      left_inv := fun κ => Subtype.ext (Subtype.ext (funext fun e => by
        show u ◃ (inversion.inv u ◃ κ.1.1 e) = κ.1.1 e
        rw [inversion.inv_act, Rack.act_invAct_eq]))
      right_inv := fun κ => Subtype.ext (Subtype.ext (funext fun e =>
        inversion.act_inv_act u (κ.1.1 e))) }

/-! ### Evaluation -/

/-- A function applied to a value that is first computed. -/
def force {α : Type} (p : Entries) (f : Entries → α) : α :=
  match 49 * p.1.val + 7 * p.2.1.val + p.2.2.val with
  | 0 => f (0, 0, 0)
  | n + 1 => f (Fin.ofNat 7 ((n + 1) / 49), Fin.ofNat 7 ((n + 1) / 7), Fin.ofNat 7 (n + 1))

theorem decode_encode : ∀ p : Entries,
    ((Fin.ofNat 7 ((49 * p.1.val + 7 * p.2.1.val + p.2.2.val) / 49),
      Fin.ofNat 7 ((49 * p.1.val + 7 * p.2.1.val + p.2.2.val) / 7),
      Fin.ofNat 7 (49 * p.1.val + 7 * p.2.1.val + p.2.2.val)) : Entries) = p := by
  decide +kernel

theorem force_eq {α : Type} (p : Entries) (f : Entries → α) : force p f = f p := by
  have h := decode_encode p
  unfold force
  generalize 49 * p.1.val + 7 * p.2.1.val + p.2.2.val = m at h ⊢
  cases m with
  | zero => exact congrArg f h
  | succ n => exact congrArg f h

/-- The list of the entries of all colours. -/
def colours : List Entries :=
  ((List.finRange 343).map fun n =>
    ((Fin.ofNat 7 (n.val / 49), Fin.ofNat 7 (n.val / 7), Fin.ofNat 7 n.val) : Entries)).filter
    fun p => decide (p.1 * (-1 - p.1) - p.2.1 * p.2.2 = 1)

theorem val_mem_colours : ∀ x : Colour, x.1 ∈ colours := by
  decide +kernel

/-- The colour given at one dart. -/
def base : Colour :=
  ⟨(0, 1, 6), by decide⟩

/-- Every colour is got from `base` by acting twice. -/
theorem exists_act_base (r : Colour) : ∃ u v : Colour, u ◃ (v ◃ base) = r := by
  have key : colours.all (fun r => colours.any fun u => force (conjEntries (adjEntries u) r)
      fun w => colours.any fun v => conjEntries v base.1 == w) = true := by
    decide +kernel
  have hr := List.all_eq_true.1 key r.1 (val_mem_colours r)
  simp only [List.any_eq_true, force_eq, beq_iff_eq] at hr
  obtain ⟨u, hu, v, hv, h⟩ := hr
  have hu' := of_decide_eq_true (List.mem_filter.1 hu).2
  have hv' := of_decide_eq_true (List.mem_filter.1 hv).2
  let u' : Colour := ⟨u, hu'⟩
  let v' : Colour := ⟨v, hv'⟩
  refine ⟨u', v', ?_⟩
  have : v' ◃ base = inversion.inv u' ◃ r := Subtype.ext h
  rw [this, inversion.inv_act, Rack.act_invAct_eq]

/-- The colourings are counted at one colour of one dart. -/
theorem card_colouringsBy (D : PD) (d : D.Dart) :
    Nat.card (ColouringsBy D) = Nat.card Colour * Nat.card (ColouringsAt D d base) := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fun κ : ColouringsBy D => κ.1 d), Nat.card_sigma,
    Finset.sum_congr rfl fun r _ => show Nat.card (ColouringsAt D d r) =
      Nat.card (ColouringsAt D d base) by
      obtain ⟨u, v, rfl⟩ := exists_act_base r
      rw [card_colouringsAt_act, card_colouringsAt_act],
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card (α := Colour), smul_eq_mul]

/-- The colour of a dart from the colour of its arc. -/
def dartEntries (b : Bool) (p : Entries) : Entries :=
  if b then p else adjEntries p

theorem val_twist (b : Bool) (x : Colour) : (PD.twist inversion b x).1 = dartEntries b x.1 := by
  cases b <;> rfl

variable {D : PD} (arc : D.Dart → Fin 11) (flip : D.Dart → Bool)

/-- The colour of a dart read from a list of colours of arcs. -/
def readDart (L : List Entries) (d : D.Dart) : Entries :=
  dartEntries (flip d) (L.getD (arc d).val (0, 0, 0))

/-- The new colour in a step: that of the arc opposite to an undercrossing dart. -/
def stepColour (L : List Entries) (s : D.Dart × Fin 11) : Entries :=
  dartEntries (flip (D.opp s.1))
    (adjEntries (conjEntries (readDart arc flip L (D.rot s.1)) (readDart arc flip L s.1)))

/-- One step. -/
def step (L : List Entries) (s : D.Dart × Fin 11) : List Entries :=
  L.set s.2.val (stepColour arc flip L s)

/-- A function of the list after all the steps, with each new colour computed before the next
step. -/
def runSteps {α : Type} :
    List (D.Dart × Fin 11) → List Entries → (List Entries → α) → α
  | [], L, f => f L
  | s :: rest, L, f => force (stepColour arc flip L s) fun v => runSteps rest (L.set s.2.val v) f

theorem runSteps_eq {α : Type} (f : List Entries → α) :
    ∀ (steps : List (D.Dart × Fin 11)) (L : List Entries),
      runSteps arc flip steps L f = f (steps.foldl (step arc flip) L)
  | [], _ => rfl
  | s :: rest, L => by
    rw [runSteps, force_eq, runSteps_eq f rest, List.foldl_cons, step]

/-- The steps start from known arcs. -/
def stepsValid : List (D.Dart × Fin 11) → List (Fin 11) → Bool
  | [], _ => true
  | (d, k) :: rest, known => (D.isOver d == false) && known.contains (arc d) &&
      known.contains (arc (D.rot d)) && (arc (D.opp d) == k) && stepsValid rest (k :: known)

theorem getD_foldl_step {κ : ColouringsBy D} {C : Fin 11 → Colour}
    (hC : ∀ d, κ.1 d = PD.twist inversion (flip d) (C (arc d))) :
    ∀ (steps : List (D.Dart × Fin 11)) (known : List (Fin 11)) (L : List Entries),
      stepsValid arc steps known = true → L.length = 11 →
      (∀ k ∈ known, L.getD k.val (0, 0, 0) = (C k).1) →
      ∀ k ∈ steps.map Prod.snd ++ known,
        (steps.foldl (step arc flip) L).getD k.val (0, 0, 0) = (C k).1
  | [], known, L, _, _, hk => by simpa using hk
  | (d, k) :: rest, known, L, hv, hl, hk => by
    simp only [stepsValid, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hv
    obtain ⟨⟨⟨⟨hov, hd⟩, hr⟩, hkk⟩, hrest⟩ := hv
    have hcol : ∀ e, arc e ∈ known → readDart arc flip L e = (κ.1 e).1 := fun e he => by
      rw [readDart, hk _ he, hC, val_twist]
    have hnew : dartEntries (flip (D.opp d))
        (adjEntries (conjEntries (readDart arc flip L (D.rot d)) (readDart arc flip L d))) =
          (C k).1 := by
      rw [hcol _ hr, hcol _ hd]
      show dartEntries _ (inversion.inv (κ.1 (D.rot d) ◃ κ.1 d)).1 = _
      rw [← (κ.2.2 d).2 hov, hC (D.opp d), ← val_twist, PD.twist_twist, hkk]
    intro i hi
    refine getD_foldl_step hC rest (k :: known) (step arc flip L (d, k)) hrest
      (by rw [step, List.length_set, hl]) ?_ i ?_
    · intro j hj
      rw [step, stepColour, hnew]
      by_cases hjk : j = k
      · subst hjk
        simp [List.getD_eq_getElem?_getD, hl]
      · have hj' : j ∈ known := (List.mem_cons.1 hj).resolve_left hjk
        have hne : (k : ℕ) ≠ j := fun h => hjk (Fin.ext h.symm)
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD,
          hk _ hj']
    · simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hi ⊢
      tauto

/-- The colours along an arc follow from the colour at its first dart. -/
theorem eq_twist_of_walk {κ : D.Dart → Colour} (he : ∀ d, κ (D.edge d) = inversion.inv (κ d))
    (hr : ∀ d, D.QuandleRule inversion κ d) (rep : Fin 11 → D.Dart) (pred : D.Dart → D.Dart)
    (rank : D.Dart → ℕ)
    (hw : ∀ d, (d = rep (arc d) ∧ flip d = true) ∨
      ((d = D.edge (pred d) ∨ (d = D.opp (pred d) ∧ D.isOver (pred d) = true)) ∧
        arc d = arc (pred d) ∧ flip d = !flip (pred d) ∧ rank (pred d) < rank d))
    (d : D.Dart) : κ d = PD.twist inversion (flip d) (κ (rep (arc d))) := by
  rcases hw d with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h2, ← h1]; rfl
  · have ih := eq_twist_of_walk he hr rep pred rank hw (pred d)
    have hκ : κ d = inversion.inv (κ (pred d)) := by
      rcases h1 with h | ⟨h, ho⟩
      · exact (congrArg κ h).trans (he _)
      · exact (congrArg κ h).trans ((hr _).1 ho)
    rw [hκ, ih, h2, h3, PD.twist_not]
termination_by rank d

/-- Seeds that fill in to colourings with `base` at one dart and that differ at another dart
bound the number of colourings from below. -/
theorem length_le_card_colouringsAt (steps : List (D.Dart × Fin 11)) (start second : D.Dart)
    (seeds : List (List Entries))
    (hvalid : (seeds.all fun L₀ => runSteps arc flip steps L₀ fun L =>
      decide (readDart arc flip L start = base.1 ∧
        ∀ d, ((readDart arc flip L d).1 * (-1 - (readDart arc flip L d).1) -
            (readDart arc flip L d).2.1 * (readDart arc flip L d).2.2 = 1) ∧
          readDart arc flip L (D.edge d) = adjEntries (readDart arc flip L d) ∧
          (D.isOver d = true →
            readDart arc flip L (D.opp d) = adjEntries (readDart arc flip L d)) ∧
          (D.isOver d = false → readDart arc flip L (D.opp d) =
            adjEntries (conjEntries (readDart arc flip L (D.rot d))
              (readDart arc flip L d))))) = true)
    (hdiff : (seeds.map fun L₀ =>
      runSteps arc flip steps L₀ fun L => readDart arc flip L second).Nodup) :
    seeds.length ≤ Nat.card (ColouringsAt D start base) := by
  have h : ∀ i : Fin seeds.length, _ := fun i =>
    List.all_eq_true.1 hvalid seeds[i] (List.getElem_mem i.isLt)
  simp only [runSteps_eq, decide_eq_true_eq] at h
  let κ : Fin seeds.length → ColouringsBy D := fun i =>
    ⟨fun d => ⟨readDart arc flip (steps.foldl (step arc flip) seeds[i]) d, ((h i).2 d).1⟩,
      fun d => Subtype.ext ((h i).2 d).2.1,
      fun d => ⟨fun ho => Subtype.ext (((h i).2 d).2.2.1 ho),
        fun ho => Subtype.ext (((h i).2 d).2.2.2 ho)⟩⟩
  let f : Fin seeds.length → ColouringsAt D start base :=
    fun i => ⟨κ i, Subtype.ext (h i).1⟩
  refine (Nat.card_fin seeds.length).symm.trans_le
    (Nat.card_le_card_of_injective f fun i j hij => ?_)
  refine Fin.ext ((hdiff.getElem_inj_iff (hi := by simp) (hj := by simp)).1 ?_)
  simp only [List.getElem_map, runSteps_eq]
  exact congrArg (fun x => (x.1.1 second).1) hij

/-- There are 56 colours. -/
theorem card_colour : Nat.card Colour = 56 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The number of colourings of a diagram without loose circles, from the colourings with `base`
at one dart. -/
theorem numQuandleColourings_eq_mul (D : PD) (hD : D.loops = 0) (d : D.Dart) :
    D.numQuandleColourings inversion = 56 * Nat.card (ColouringsAt D d base) := by
  show Nat.card (ColouringsBy D) * Nat.card Colour ^ D.loops = _
  rw [hD, pow_zero, mul_one, card_colouringsBy D d, card_colour]

end Knot.OrderThree
