import Canon.AlgebraicTopology.Spectrum.SModule.RelativeSmash
import Canon.Lemmas.StableHomotopy.BasedSetRightModule
import Mathlib.Data.ZMod.Basic

/-!
# `ℤ/2 ∧_ℤ ℤ/3` is a point

In the model of based sets, `ℤ/n`, based at `0`, is a right and a left module over the integers.
The relative smash product of `ℤ/2` and `ℤ/3` over `ℤ` is a point, although `ℤ/2 ∧_S ℤ/3` is not:
neither module is the algebra itself.

## Main results

* `FoundationalLemmas.RelativeSmash.exists_relativeSmash_point`: the one-point S-module is a
  relative smash product.
* `FoundationalLemmas.RelativeSmash.smash_zmod_nontrivial`: `ℤ/2 ∧_S ℤ/3` has a point besides the
  base point.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree
  CoordinateFree.LSmashStructure.SAlgebra BasedSetModel

noncomputable section

namespace FoundationalLemmas.RelativeSmash

variable {n : ℕ}

/-- The based set `(ℤ/n, 0)`. -/
abbrev zmodAlg (n : ℕ) : Alg := mkAlg (ZMod n) 0

/-- The right action `ℤ/n ∧ ℤ → ℤ/n`, `(x, a) ↦ xa`. -/
def zmodRact (n : ℕ) : smObj (zmodAlg n) intAlg ⟶ zmodAlg n :=
  toMk _ (fun x => x.elim 0 fun p => p.1.1 * ((p.2.1 : ℤ) : ZMod n)) rfl

/-- The left action `ℤ ∧ ℤ/n → ℤ/n`, `(a, x) ↦ ax`. -/
def zmodAct (n : ℕ) : smObj intAlg (zmodAlg n) ⟶ zmodAlg n :=
  toMk _ (fun x => x.elim 0 fun p => ((p.1.1 : ℤ) : ZMod n) * p.2.1) rfl

/-- The right action on a pair, whether or not an entry is the base point. -/
theorem fn_zmodRact_pair (x : ZMod n) (a : ℤ) :
    fn (zmodRact n) (pair (ofCar (M := zmodAlg n) x) (ofCar (M := intAlg) a)) =
      x * (a : ZMod n) := by
  by_cases hx : x = 0
  · subst hx
    rw [show ofCar (M := zmodAlg n) (0 : ZMod n) = none from ofCar_pt _, zero_mul]
    rfl
  by_cases ha : a = 0
  · subst ha
    rw [show ofCar (M := intAlg) (0 : ℤ) = none from ofCar_pt _, pair_none_right, Int.cast_zero,
      mul_zero]
    rfl
  rw [show ofCar (M := zmodAlg n) x = some ⟨x, hx⟩ from dif_neg hx, ofCar_int a ha, pair_some]
  rfl

/-- The left action on a pair, whether or not an entry is the base point. -/
theorem fn_zmodAct_pair (a : ℤ) (x : ZMod n) :
    fn (zmodAct n) (pair (ofCar (M := intAlg) a) (ofCar (M := zmodAlg n) x)) =
      (a : ZMod n) * x := by
  by_cases ha : a = 0
  · subst ha
    rw [show ofCar (M := intAlg) (0 : ℤ) = none from ofCar_pt _, Int.cast_zero, zero_mul]
    rfl
  by_cases hx : x = 0
  · subst hx
    rw [show ofCar (M := zmodAlg n) (0 : ZMod n) = none from ofCar_pt _, pair_none_right,
      mul_zero]
    rfl
  rw [show ofCar (M := zmodAlg n) x = some ⟨x, hx⟩ from dif_neg hx, ofCar_int a ha, pair_some]
  rfl

/-- `ℤ/n` as a right module over the integers, in the model of based sets. -/
def zmodRight (n : ℕ) : intSAlgebra.RightMod where
  carrier := zmodAlg n
  ract := zmodRact n
  ract_assoc := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · change Pt intAlg at b c
      change fn (zmodRact n) (pair (ofCar (M := zmodAlg n) (a.1 * ((b.1 : ℤ) : ZMod n)))
          (ofCar (M := intAlg) c.1)) =
        fn (zmodRact n) (pair (ofCar (M := zmodAlg n) a.1) (ofCar (M := intAlg) (b.1 * c.1)))
      rw [fn_zmodRact_pair, fn_zmodRact_pair, _root_.mul_assoc, ← Int.cast_mul]
  ract_unit := hom_ext' fun x => by
    rcases x with _ | ⟨m, ⟨_ | ⟨⟩, h⟩⟩
    · rfl
    · exact absurd rfl h
    · change fn (zmodRact n) (pair (ofCar (M := zmodAlg n) m.1) (ofCar (M := intAlg) 1)) = m.1
      rw [fn_zmodRact_pair, Int.cast_one, mul_one]
  isSModule := isSModule _

/-- `ℤ/n` as a left module over the integers, in the model of based sets. -/
def zmodLeft (n : ℕ) : intSAlgebra.Mod where
  obj :=
    { carrier := zmodAlg n
      act := zmodAct n
      act_assoc := hom_ext' fun x => by
        rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
        · rfl
        · exact absurd rfl h
        · change Pt intAlg at a b
          change fn (zmodAct n) (pair (ofCar (M := intAlg) (a.1 * b.1))
              (ofCar (M := zmodAlg n) c.1)) =
            fn (zmodAct n) (pair (ofCar (M := intAlg) a.1)
              (ofCar (M := zmodAlg n) (((b.1 : ℤ) : ZMod n) * c.1)))
          rw [fn_zmodAct_pair, fn_zmodAct_pair, Int.cast_mul, _root_.mul_assoc]
      act_unit := hom_ext' fun x => by
        rcases x with _ | ⟨⟨_ | ⟨⟩, h⟩, m⟩
        · rfl
        · exact absurd rfl h
        · change fn (zmodAct n) (pair (ofCar (M := intAlg) 1) (ofCar (M := zmodAlg n) m.1)) = m.1
          rw [fn_zmodAct_pair, Int.cast_one, one_mul] }
  property := isSModule _

/-- A map out of `ℤ/2 ∧ ℤ/3` that has equal composites with the two actions is constant: for
`a, b` it takes `(a, b) = (3a, b)` to its value at `(a, 3b) = (a, 0)`. -/
theorem fn_eq_pt {W : Alg} (k : smObj (zmodAlg 2) (zmodAlg 3) ⟶ W)
    (hk : (pointedSmash.smash.map (zmodRact 2)).app (zmodAlg 3) ≫ k =
      ((pointedSmash.assoc (zmodAlg 2) intAlg (zmodAlg 3)).hom ≫
        (pointedSmash.smash.obj (zmodAlg 2)).map (zmodAct 3)) ≫ k)
    (x : car (smObj (zmodAlg 2) (zmodAlg 3))) : fn k x = pt W := by
  rcases x with _ | ⟨a, b⟩
  · exact fn_base k
  have h := congrArg (fun φ =>
    fn φ (some (⟨some (a, ⟨(3 : ℤ), by decide⟩), Option.some_ne_none _⟩, b))) hk
  change fn k (pair (ofCar (M := zmodAlg 2) (a.1 * ((3 : ℤ) : ZMod 2)))
      (ofCar (M := zmodAlg 3) b.1)) =
    fn k (pair (ofCar (M := zmodAlg 2) a.1)
      (ofCar (M := zmodAlg 3) (((3 : ℤ) : ZMod 3) * b.1))) at h
  rw [show ((3 : ℤ) : ZMod 2) = 1 from by decide, show ((3 : ℤ) : ZMod 3) = 0 from by decide,
    mul_one, zero_mul, show ofCar (M := zmodAlg 3) (0 : ZMod 3) = none from ofCar_pt _,
    pair_none_right, ofCar_val, ofCar_val, pair_some] at h
  exact h.trans (fn_base k)

/-- `ℤ/2 ∧_S ℤ/3` is not a point. -/
theorem smash_zmod_nontrivial : ∃ x : car (smObj (zmodAlg 2) (zmodAlg 3)), x ≠ pt _ :=
  ⟨some (⟨(1 : ZMod 2), by decide⟩, ⟨(1 : ZMod 3), by decide⟩), Option.some_ne_none _⟩

/-- **`ℤ/2 ∧_ℤ ℤ/3` is a point.** The one-point S-module is a relative smash product of `ℤ/2` and
`ℤ/3` over `ℤ`. -/
theorem exists_relativeSmash_point :
    ∃ P : RelativeSmash (zmodRight 2) (zmodLeft 3), Subsingleton (car P.obj.obj) := by
  let p : smObj (zmodAlg 2) (zmodAlg 3) ⟶ mkAlg PUnit PUnit.unit :=
    toMk _ (fun _ => PUnit.unit) rfl
  refine ⟨{
    obj := ⟨mkAlg PUnit PUnit.unit, isSModule _⟩
    π := ObjectProperty.homMk p
    condition := ObjectProperty.hom_ext _ (hom_ext' fun _ => rfl)
    isColimit := Cofork.IsColimit.mk' _ fun s =>
      ⟨ObjectProperty.homMk (ofMk s.pt.obj (fun _ => pt s.pt.obj) rfl),
        ObjectProperty.hom_ext _ (hom_ext' fun x =>
          (fn_eq_pt s.π.hom (congrArg (fun φ => φ.hom) s.condition) x).symm),
        fun {m} _ => ObjectProperty.hom_ext _ (hom_ext' fun _ => fn_base m.hom)⟩ },
    inferInstanceAs (Subsingleton PUnit)⟩

end FoundationalLemmas.RelativeSmash
