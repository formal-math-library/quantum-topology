import Canon.Lemmas.StableHomotopy.BasedSetActions
import Canon.Lemmas.StableHomotopy.BasedSetRightModule
import Mathlib.Data.ZMod.Basic

/-!
# A relative smash product that is not a split coequalizer

In the model of based sets let `M` be the based set `{0, 1, 2, 3}` on which an odd integer acts as
the identity, an integer twice an odd one by `1 ↦ 3`, `2 ↦ 3`, `3 ↦ 0`, and a multiple of four by
zero; it is a right and a left module over the integers. The quotient map of `M ∧_ℤ M` identifies
`(1, 3)`, `(2, 3)`, `(3, 1)` and `(3, 2)`, and no section of either of the two maps
`M ∧ ℤ ∧ M ⇉ M ∧ M` has a composite with the other that factors through the quotient map: the
coequalizer defining the relative smash product need not be split.

## Main results

* `FoundationalLemmas.RelativeSmash.not_split`: no coequalizing map out of `M ∧ M` has a splitting.

The statements are about the two maps themselves and do not mention relative smash products.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree
  CoordinateFree.LSmashStructure.SAlgebra BasedSetModel

noncomputable section

namespace FoundationalLemmas.RelativeSmash

/-- The action of a residue modulo four on `{0, 1, 2, 3}`. -/
def residueAct (a : ZMod 4) (x : Fin 4) : Fin 4 :=
  if a = 0 ∨ x = 0 then 0 else if a = 2 then (if x = 3 then 0 else 3) else x

/-- The action is multiplicative and unital. -/
theorem residueAct_laws :
    (∀ a b x, residueAct a (residueAct b x) = residueAct (a * b) x) ∧
      ∀ x, residueAct 1 x = x := by
  decide

/-- Zero acts by zero and every residue fixes the base point. -/
theorem residueAct_zero : (∀ x, residueAct 0 x = 0) ∧ ∀ a, residueAct a 0 = 0 := by
  decide

/-- The based set `({0, 1, 2, 3}, 0)`. -/
abbrev fourAlg : Alg := mkAlg (Fin 4) 0

/-- The right action `M ∧ ℤ → M`. -/
def fourRact : smObj fourAlg intAlg ⟶ fourAlg :=
  toMk _ (fun x => x.elim 0 fun p => residueAct ((p.2.1 : ℤ) : ZMod 4) p.1.1) rfl

/-- The left action `ℤ ∧ M → M`. -/
def fourAct : smObj intAlg fourAlg ⟶ fourAlg :=
  toMk _ (fun x => x.elim 0 fun p => residueAct ((p.1.1 : ℤ) : ZMod 4) p.2.1) rfl

/-- The right action on a pair, whether or not an entry is the base point. -/
theorem fn_fourRact_pair (x : Fin 4) (a : ℤ) :
    fn fourRact (pair (ofCar (M := fourAlg) x) (ofCar (M := intAlg) a)) = residueAct a x := by
  by_cases hx : x = 0
  · subst hx
    rw [show ofCar (M := fourAlg) (0 : Fin 4) = none from ofCar_pt _, residueAct_zero.2]
    rfl
  by_cases ha : a = 0
  · subst ha
    rw [show ofCar (M := intAlg) (0 : ℤ) = none from ofCar_pt _, pair_none_right, Int.cast_zero,
      residueAct_zero.1]
    rfl
  rw [show ofCar (M := fourAlg) x = some ⟨x, hx⟩ from dif_neg hx, ofCar_int a ha, pair_some]
  rfl

/-- The left action on a pair, whether or not an entry is the base point. -/
theorem fn_fourAct_pair (a : ℤ) (x : Fin 4) :
    fn fourAct (pair (ofCar (M := intAlg) a) (ofCar (M := fourAlg) x)) = residueAct a x := by
  by_cases ha : a = 0
  · subst ha
    rw [show ofCar (M := intAlg) (0 : ℤ) = none from ofCar_pt _, Int.cast_zero, residueAct_zero.1]
    rfl
  by_cases hx : x = 0
  · subst hx
    rw [show ofCar (M := fourAlg) (0 : Fin 4) = none from ofCar_pt _, pair_none_right,
      residueAct_zero.2]
    rfl
  rw [show ofCar (M := fourAlg) x = some ⟨x, hx⟩ from dif_neg hx, ofCar_int a ha, pair_some]
  rfl

/-- `{0, 1, 2, 3}` as a right module over the integers. -/
def fourRight : intSAlgebra.RightMod where
  carrier := fourAlg
  ract := fourRact
  ract_assoc := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · change Pt intAlg at b c
      change fn fourRact (pair (ofCar (M := fourAlg) (residueAct ((b.1 : ℤ) : ZMod 4) a.1))
          (ofCar (M := intAlg) c.1)) =
        fn fourRact (pair (ofCar (M := fourAlg) a.1) (ofCar (M := intAlg) (b.1 * c.1)))
      rw [fn_fourRact_pair, fn_fourRact_pair, residueAct_laws.1, Int.cast_mul, mul_comm]
  ract_unit := hom_ext' fun x => by
    rcases x with _ | ⟨m, ⟨_ | ⟨⟩, h⟩⟩
    · rfl
    · exact absurd rfl h
    · change fn fourRact (pair (ofCar (M := fourAlg) m.1) (ofCar (M := intAlg) 1)) = m.1
      rw [fn_fourRact_pair, Int.cast_one, residueAct_laws.2]
  isSModule := isSModule _

/-- `{0, 1, 2, 3}` as a left module over the integers. -/
def fourLeft : intSAlgebra.Mod where
  obj :=
    { carrier := fourAlg
      act := fourAct
      act_assoc := hom_ext' fun x => by
        rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
        · rfl
        · exact absurd rfl h
        · change Pt intAlg at a b
          change fn fourAct (pair (ofCar (M := intAlg) (a.1 * b.1))
              (ofCar (M := fourAlg) c.1)) =
            fn fourAct (pair (ofCar (M := intAlg) a.1)
              (ofCar (M := fourAlg) (residueAct ((b.1 : ℤ) : ZMod 4) c.1)))
          rw [fn_fourAct_pair, fn_fourAct_pair, Int.cast_mul, residueAct_laws.1]
      act_unit := hom_ext' fun x => by
        rcases x with _ | ⟨⟨_ | ⟨⟩, h⟩, m⟩
        · rfl
        · exact absurd rfl h
        · change fn fourAct (pair (ofCar (M := intAlg) 1) (ofCar (M := fourAlg) m.1)) = m.1
          rw [fn_fourAct_pair, Int.cast_one, residueAct_laws.2] }
  property := isSModule _

/-- The map `M ∧ ℤ ∧ M → M ∧ M` by the action on the first factor. -/
def fourActLeft : smObj (smObj fourAlg intAlg) fourAlg ⟶ smObj fourAlg fourAlg :=
  (pointedSmash.smash.map fourRight.ract).app fourAlg

/-- The map `M ∧ ℤ ∧ M → M ∧ M` by the action on the last factor. -/
def fourActRight : smObj (smObj fourAlg intAlg) fourAlg ⟶ smObj fourAlg fourAlg :=
  (pointedSmash.assoc fourAlg intAlg fourAlg).hom ≫
    (pointedSmash.smash.obj fourAlg).map fourLeft.obj.act

/-- The nonzero point of `M`. -/
def fourPt (x : Fin 4) (h : x ≠ 0 := by decide) : Pt fourAlg := ⟨x, h⟩

/-- The triple `(m, a, n)` in `M ∧ ℤ ∧ M`. -/
def triple (m : Pt fourAlg) (a : Pt intAlg) (n : Pt fourAlg) :
    car (smObj (smObj fourAlg intAlg) fourAlg) :=
  some (⟨some (m, a), Option.some_ne_none _⟩, n)

/-- The two maps on a triple. -/
theorem fn_act_triple (m : Pt fourAlg) (a : Pt intAlg) (n : Pt fourAlg) :
    fn fourActLeft (triple m a n) =
        pair (ofCar (M := fourAlg) (residueAct ((a.1 : ℤ) : ZMod 4) m.1))
          (ofCar (M := fourAlg) n.1) ∧
      fn fourActRight (triple m a n) =
        pair (ofCar (M := fourAlg) m.1)
          (ofCar (M := fourAlg) (residueAct ((a.1 : ℤ) : ZMod 4) n.1)) :=
  ⟨rfl, rfl⟩

/-- A map that coequalizes the two actions identifies the four points of the class of `(1, 3)`. -/
theorem π_class {W : Alg} (k : smObj fourAlg fourAlg ⟶ W)
    (hk : fourActLeft ≫ k = fourActRight ≫ k) :
    fn k (some (fourPt 1, fourPt 3)) = fn k (some (fourPt 2, fourPt 3)) ∧
      fn k (some (fourPt 3, fourPt 1)) = fn k (some (fourPt 3, fourPt 2)) := by
  have key : ∀ (m n : Pt fourAlg),
      fn k (pair (ofCar (M := fourAlg) (residueAct ((2 : ℤ) : ZMod 4) m.1))
          (ofCar (M := fourAlg) n.1)) =
        fn k (pair (ofCar (M := fourAlg) m.1)
          (ofCar (M := fourAlg) (residueAct ((2 : ℤ) : ZMod 4) n.1))) := fun m n =>
    congrArg (fun φ => fn φ (triple m ⟨(2 : ℤ), by decide⟩ n)) hk
  have e : ∀ x : Fin 4, x = 1 ∨ x = 2 → residueAct ((2 : ℤ) : ZMod 4) x = 3 := by decide
  have key' : ∀ m n : Pt fourAlg, (m.1 = 1 ∨ m.1 = 2) → (n.1 = 1 ∨ n.1 = 2) →
      fn k (some (fourPt 3, n)) = fn k (some (m, fourPt 3)) := fun m n hm hn => by
    have h := key m n
    rw [e m.1 hm, e n.1 hn, ofCar_val, ofCar_val,
      show ofCar (M := fourAlg) (3 : Fin 4) = some (fourPt 3) from dif_neg (by decide)] at h
    exact h
  constructor
  · exact (key' (fourPt 1) (fourPt 1) (Or.inl rfl) (Or.inl rfl)).symm.trans
      (key' (fourPt 2) (fourPt 1) (Or.inr rfl) (Or.inl rfl))
  · exact (key' (fourPt 1) (fourPt 1) (Or.inl rfl) (Or.inl rfl)).trans
      (key' (fourPt 1) (fourPt 2) (Or.inl rfl) (Or.inr rfl)).symm

/-- A point `(1, 3)` or `(2, 3)` has no other preimage under the action on `M` than those that the
action on the second factor fixes, and symmetrically for `(3, 1)` and `(3, 2)`. -/
theorem residueAct_fixes : ∀ (a : ZMod 4) (m n : Fin 4),
    (residueAct a m = 1 ∨ residueAct a m = 2 → n = 3 →
      m = residueAct a m ∧ residueAct a n = 3) ∧
    (residueAct a n = 1 ∨ residueAct a n = 2 → m = 3 →
      n = residueAct a n ∧ residueAct a m = 3) := by
  decide

/-- A point of a smash product of based sets given by a pair with entries `x` and `y`. -/
theorem eq_of_pair_eq {x y : Fin 4} {p : Pt fourAlg × Pt fourAlg}
    (h : pair (ofCar (M := fourAlg) x) (ofCar (M := fourAlg) y) = some p) :
    x = p.1.1 ∧ y = p.2.1 := by
  by_cases hx : x = 0
  · subst hx
    rw [show ofCar (M := fourAlg) (0 : Fin 4) = none from ofCar_pt _] at h
    exact absurd h.symm (Option.some_ne_none _)
  by_cases hy : y = 0
  · subst hy
    rw [show ofCar (M := fourAlg) (0 : Fin 4) = none from ofCar_pt _, pair_none_right] at h
    exact absurd h.symm (Option.some_ne_none _)
  rw [show ofCar (M := fourAlg) x = some ⟨x, hx⟩ from dif_neg hx,
    show ofCar (M := fourAlg) y = some ⟨y, hy⟩ from dif_neg hy, pair_some] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- Every point of `M ∧ ℤ ∧ M` is the base point or a triple. -/
theorem eq_base_or_triple (z : car (smObj (smObj fourAlg intAlg) fourAlg)) :
    z = none ∨ ∃ m a n, z = triple m a n := by
  rcases z with _ | ⟨⟨_ | ⟨m, a⟩, h⟩, n⟩
  · exact Or.inl rfl
  · exact absurd rfl h
  · exact Or.inr ⟨m, a, n, rfl⟩

/-- **Not split.** For a map `k` that coequalizes the two actions, no section of one of them has
a composite with the other that factors through `k`. -/
theorem not_split {W : Alg} (k : smObj fourAlg fourAlg ⟶ W)
    (hk : fourActLeft ≫ k = fourActRight ≫ k)
    (t : smObj fourAlg fourAlg ⟶ smObj (smObj fourAlg intAlg) fourAlg)
    (s : W ⟶ smObj fourAlg fourAlg) :
    ¬ (t ≫ fourActLeft = 𝟙 _ ∧ t ≫ fourActRight = k ≫ s) ∧
      ¬ (t ≫ fourActRight = 𝟙 _ ∧ t ≫ fourActLeft = k ≫ s) := by
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · have key : ∀ m : Pt fourAlg, m.1 = 1 ∨ m.1 = 2 →
        fn s (fn k (some (m, fourPt 3))) = some (m, fourPt 3) := fun m hm => by
      have e₁ : fn fourActLeft (fn t (some (m, fourPt 3))) =
          some (m, fourPt 3) :=
            congrArg (fun φ : smObj fourAlg fourAlg ⟶ smObj fourAlg fourAlg =>
              fn φ (some (m, fourPt 3))) h₁
      have e₂ : fn fourActRight (fn t (some (m, fourPt 3))) =
          fn s (fn k (some (m, fourPt 3))) :=
        congrArg (fun φ : smObj fourAlg fourAlg ⟶ smObj fourAlg fourAlg =>
          fn φ (some (m, fourPt 3))) h₂
      rcases eq_base_or_triple (fn t (some (m, fourPt 3))) with hz | ⟨m', a, n', hz⟩
      · rw [hz] at e₁
        exact absurd ((fn_base fourActLeft).symm.trans e₁).symm
          (Option.some_ne_none _)
      · rw [hz, (fn_act_triple m' a n').1] at e₁
        rw [hz, (fn_act_triple m' a n').2] at e₂
        obtain ⟨hm', hn'⟩ := eq_of_pair_eq e₁
        obtain ⟨hfix, hn⟩ := (residueAct_fixes _ m'.1 n'.1).1 (hm' ▸ hm) hn'
        rw [hn, hfix, hm', ofCar_val,
          show ofCar (M := fourAlg) (3 : Fin 4) = some (fourPt 3) from dif_neg (by decide)] at e₂
        exact e₂.symm
    have h := (key (fourPt 1) (Or.inl rfl)).symm.trans
      ((congrArg (fn s) (π_class k hk).1).trans (key (fourPt 2) (Or.inr rfl)))
    exact absurd (congrArg (fun p : Pt fourAlg × Pt fourAlg => p.1.1) (Option.some.inj h))
      (show (1 : Fin 4) ≠ 2 by decide)
  · have key : ∀ n : Pt fourAlg, n.1 = 1 ∨ n.1 = 2 →
        fn s (fn k (some (fourPt 3, n))) = some (fourPt 3, n) := fun n hn => by
      have e₁ : fn fourActRight (fn t (some (fourPt 3, n))) =
          some (fourPt 3, n) :=
            congrArg (fun φ : smObj fourAlg fourAlg ⟶ smObj fourAlg fourAlg =>
              fn φ (some (fourPt 3, n))) h₁
      have e₂ : fn fourActLeft (fn t (some (fourPt 3, n))) =
          fn s (fn k (some (fourPt 3, n))) :=
        congrArg (fun φ : smObj fourAlg fourAlg ⟶ smObj fourAlg fourAlg =>
          fn φ (some (fourPt 3, n))) h₂
      rcases eq_base_or_triple (fn t (some (fourPt 3, n))) with hz | ⟨m', a, n', hz⟩
      · rw [hz] at e₁
        exact absurd ((fn_base fourActRight).symm.trans e₁).symm
          (Option.some_ne_none _)
      · rw [hz, (fn_act_triple m' a n').2] at e₁
        rw [hz, (fn_act_triple m' a n').1] at e₂
        obtain ⟨hm', hn'⟩ := eq_of_pair_eq e₁
        obtain ⟨hfix, hm⟩ := (residueAct_fixes _ m'.1 n'.1).2 (hn' ▸ hn) hm'
        rw [hm, hfix, hn', ofCar_val,
          show ofCar (M := fourAlg) (3 : Fin 4) = some (fourPt 3) from dif_neg (by decide)] at e₂
        exact e₂.symm
    have h := (key (fourPt 1) (Or.inl rfl)).symm.trans
      ((congrArg (fn s) (π_class k hk).2).trans (key (fourPt 2) (Or.inr rfl)))
    exact absurd (congrArg (fun p : Pt fourAlg × Pt fourAlg => p.2.1) (Option.some.inj h))
      (show (1 : Fin 4) ≠ 2 by decide)

end FoundationalLemmas.RelativeSmash
