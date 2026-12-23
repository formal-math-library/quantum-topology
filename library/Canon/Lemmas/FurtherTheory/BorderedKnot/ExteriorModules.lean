/-
Type DA bimodules from the exterior algebra in one generator to the field with two elements.
-/
import Canon.Lemmas.FurtherTheory.BorderedKnot.EmptyLine
import Canon.Lemmas.BorderedKnot.Cancellation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Modules over an exterior algebra

The algebra of a line with one upward point and no occupied interval is the exterior algebra in one
generator `C`, with differential zero.  Its lists of basis elements are words in two letters.  So a
type DA bimodule from this algebra to the line without points, with finitely many generators, is a
family of matrices over the field with two elements, one for each word, and so are the maps of a
morphism.

## Main definitions

* `FurtherTheory.ExteriorModules.module`: the bimodule of a family of matrices.
* `FurtherTheory.ExteriorModules.conv`, `FurtherTheory.ExteriorModules.contract`: the matrices of
  composites, and those after the multiplication of two neighbouring inputs.
* `FurtherTheory.ExteriorModules.ops`: operations with at most two inputs.

## Main results

* `FurtherTheory.ExteriorModules.sum_conv`, `FurtherTheory.ExteriorModules.sum_contract`: the terms
  of the structure equation as matrices.
* `FurtherTheory.ExteriorModules.isDABimodule_ops`: when the laws of a type DA bimodule hold.
-/

namespace FurtherTheory.ExteriorModules

open BorderedKnot SliceAlgebra DAOperations SliceState

/-! ### Words -/

/-- The state of one point with no interval occupied. -/
def state : IdemState 1 0 := ⟨∅, by decide⟩

/-- There is no other state. -/
theorem eq_state (x : IdemState 1 0) : x = state := Subtype.ext (Finset.card_eq_zero.1 x.card)

/-- The exterior generator, and the unit. -/
def letter (b : Bool) : PureElement 1 0 {1} where
  left := state
  right := state
  weight _ := 0
  gens := if b then {1} else ∅
  min_le t := by simp
  parity t := by simp
  support _ _ := rfl
  gens_subset := by cases b <;> decide
  not_vanishes := not_vanishes_zero 1 ∅

/-- The unit is the idempotent of the only state. -/
theorem letter_false (x : IdemState 1 0) : letter false = PureElement.idem x := by
  rw [eq_state x]; rfl

/-- No pure element has a monomial part, since both intervals are free. -/
theorem weight_eq (p : PureElement 1 0 {1}) : p.weight = fun _ => 0 := by
  have hl := eq_state p.left
  have hr := eq_state p.right
  funext t
  by_cases ht : t = 1
  · subst ht
    have h2 : ¬ 2 ≤ p.weight 1 := fun h => p.not_vanishes (Or.inr ⟨0, 1, by omega, le_rfl, by
      rw [hl]; simp [state], by rw [hl]; simp [state], fun t h0 h1 => by
        obtain rfl : t = 1 := by omega
        exact ⟨by rw [hl, hr], h⟩⟩)
    have h := p.parity 1
    rw [hl, hr, sub_self, sub_zero, Int.even_iff] at h
    omega
  · exact p.support t (by omega)

/-- The unit and the generator are all pure elements. -/
theorem exists_letter (p : PureElement 1 0 {1}) : ∃ b, letter b = p := by
  have hs : p.gens ⊆ {1} := p.gens_subset.trans (by decide)
  rcases Finset.subset_singleton_iff.1 hs with h | h
  · exact ⟨false, (PureElement.ext (eq_state _) (eq_state _) (weight_eq p) h).symm⟩
  · exact ⟨true, (PureElement.ext (eq_state _) (eq_state _) (weight_eq p) h).symm⟩

/-- Every list of inputs is spelled by a word. -/
theorem exists_word (as : List (PureElement 1 0 {1})) : ∃ w : List Bool, w.map letter = as := by
  induction as with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    obtain ⟨w, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := exists_letter a
    exact ⟨b :: w, rfl⟩

/-- The word of a list of inputs. -/
def word (as : List (PureElement 1 0 {1})) : List Bool := as.map fun a => decide (1 ∈ a.gens)

/-- The word of the inputs that a word spells. -/
theorem word_map (w : List Bool) : word (w.map letter) = w := by
  rw [word, List.map_map]
  refine (List.map_congr_left fun b _ => ?_).trans (List.map_id w)
  cases b <;> decide

/-- The differential of the algebra is zero. -/
theorem differential_letter (b : Bool) : SliceAlgebra.differential (basisElem (letter b)) = 0 := by
  cases b with
  | false => rw [letter_false state]; exact differential_idem _
  | true =>
    rw [differential_basisElem]
    refine Finset.sum_eq_zero fun j hj => ?_
    cases h : PureElement.deriv j (letter true) with
    | none => rfl
    | some q =>
      exfalso
      have hd : j ∈ (letter true).gens := hj
      rw [PureElement.deriv, if_pos hd, PureElement.ofData] at h
      split_ifs at h with ha
      have hw := congrFun (weight_eq q) 1
      rw [← Option.some.inj h] at hw
      obtain rfl : j = 1 := Finset.mem_singleton.1 hj
      simp [SlicePure.raise] at hw

/-- The generator has square zero. -/
theorem letter_mul (b b' : Bool) : basisElem (letter b) * basisElem (letter b') =
    if b && b' then 0 else basisElem (letter (b || b')) := by
  cases b with
  | false =>
    rw [letter_false state, mul_def, mulHom_basisElem, idem_mul, if_pos (eq_state _).symm]; rfl
  | true =>
    cases b' with
    | false =>
      rw [letter_false state, mul_def, mulHom_basisElem, mul_idem, if_pos (eq_state _)]; rfl
    | true =>
      rw [mul_def, mulHom_basisElem, PureElement.mul, if_neg]
      · rfl
      · rintro ⟨-, h⟩
        exact absurd h (by decide)

/-- The gradings of the generator and of the unit. -/
theorem letter_gradings (b : Bool) : (letter b).maslov = (if b then -1 else 0) ∧
    (letter b).alexander = (if b then -1 else 0) := by
  constructor
  · cases b <;> decide
  · cases b <;> simp +decide [PureElement.alexander, PureElement.totalWeight, letter]

/-- The gradings of the inputs count the generators among them. -/
theorem sum_gradings (w : List Bool) :
    ((w.map letter).map PureElement.maslov).sum = -(w.count true : ℤ) ∧
      ((w.map letter).map PureElement.alexander).sum = -(w.count true : ℚ) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    simp only [List.map_cons, List.sum_cons, ih.1, ih.2, (letter_gradings b).1,
      (letter_gradings b).2]
    cases b <;> simp [add_comm]

/-- All inputs can be fed to all generators. -/
theorem composable (as : List (PureElement 1 0 {1})) : ∀ x y, Composable x as y := by
  induction as with
  | nil => exact fun x y => (eq_state x).trans (eq_state y).symm
  | cons a as ih => exact fun x y => ⟨(eq_state _).trans (eq_state _).symm, ih _ _⟩

/-! ### Matrices for words -/

/-- A matrix over the field with two elements for every word of inputs. -/
abbrev Words (n n' : ℕ) : Type := List Bool → Matrix (Fin n) (Fin n') (ZMod 2)

variable {n n' n'' : ℕ}

/-- The matrices of a composite. -/
def conv (F : Words n n') (G : Words n' n'') : Words n n'' := fun w =>
  ∑ j ∈ Finset.range (w.length + 1), F (w.take j) * G (w.drop j)

/-- The matrices after two neighbouring inputs have been multiplied. -/
def contract (F : Words n n') : Words n n' := fun w =>
  ∑ j : Fin (w.length - 1), if (w[(j : ℕ)]'(by omega) && w[(j : ℕ) + 1]'(by omega)) then 0 else
    F (w.take (j : ℕ) ++ (w[(j : ℕ)]'(by omega) || w[(j : ℕ) + 1]'(by omega)) ::
      w.drop ((j : ℕ) + 2))

/-- The coefficient of a multiple of the unit. -/
theorem coeff_smul_one (c : ZMod 2) (b : PureElement 0 0 ∅) :
    coeff (c • (1 : SliceAlgebra 0 0 ∅)) b = c := by
  rw [EmptyLine.one_eq ⟨∅, by decide⟩, EmptyLine.eq_idem b ⟨∅, by decide⟩, coeff_eq, map_smul,
    toFinsupp_basisElem, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Without points every element is a multiple of the unit. -/
theorem coeff_smul_one_eq (a : SliceAlgebra 0 0 ∅) (b : PureElement 0 0 ∅) :
    coeff a b • (1 : SliceAlgebra 0 0 ∅) = a :=
  Finsupp.ext fun p => by
    have h := coeff_smul_one (coeff a b) p
    rw [EmptyLine.eq_idem p b.left, ← EmptyLine.eq_idem b b.left] at h ⊢
    exact h

/-- The terms of a composite. -/
theorem sum_conv (P : Words n n') (Q : Words n' n'') (w : List Bool) (x : Fin n) (y : Fin n'') :
    ∑ j ∈ Finset.range ((w.map letter).length + 1), ∑ z : Fin n',
      (P (word ((w.map letter).take j)) x z • (1 : SliceAlgebra 0 0 ∅)) *
        (Q (word ((w.map letter).drop j)) z y • 1) = conv P Q w x y • 1 := by
  rw [conv, Matrix.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr (by rw [List.length_map]) fun j _ => ?_
  rw [Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← List.map_take, ← List.map_drop, word_map, word_map, EmptyLine.smul_one_mul_smul_one]

/-- The terms with a product of neighbouring inputs. -/
theorem sum_contract (P : Words n n') (w : List Bool) (x : Fin n) (y : Fin n') :
    (∑ j : Fin ((w.map letter).length - 1), extend (fun b => (P (word
      ((w.map letter).take (j : ℕ) ++ b :: (w.map letter).drop ((j : ℕ) + 2))) x y •
        (1 : SliceAlgebra 0 0 ∅)))
        (basisElem ((w.map letter)[(j : ℕ)]'(by omega)) *
          basisElem ((w.map letter)[(j : ℕ) + 1]'(by omega)))) = contract P w x y • 1 := by
  rw [contract, Matrix.sum_apply, Finset.sum_smul]
  refine Fintype.sum_equiv (finCongr (by rw [List.length_map])) _ _ fun j => ?_
  simp only [List.getElem_map, letter_mul, finCongr_apply, Fin.val_cast]
  split_ifs with h
  · simp
  · rw [extend_basisElem, ← List.map_take, ← List.map_drop, ← List.map_cons, ← List.map_append,
      word_map]

/-- A composite of maps with few inputs vanishes on many. -/
theorem conv_eq_zero {P : Words n n'} {Q : Words n' n''} {a b : ℕ}
    (hP : ∀ w, a ≤ w.length → P w = 0) (hQ : ∀ w, b ≤ w.length → Q w = 0) (w : List Bool)
    (h : a + b ≤ w.length + 1) : conv P Q w = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  by_cases ha : a ≤ j
  · rw [hP _ (by rw [List.length_take]; omega), Matrix.zero_mul]
  · rw [hQ _ (by rw [List.length_drop]; omega), Matrix.mul_zero]

/-- The products of neighbours of maps with few inputs vanish on many. -/
theorem contract_eq_zero {P : Words n n'} {a : ℕ} (hP : ∀ w, a ≤ w.length → P w = 0)
    (w : List Bool) (h : a + 1 ≤ w.length) : contract P w = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · rfl
  · refine hP _ ?_
    have := j.isLt
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega

/-- Every matrix over the field with two elements is its own negative. -/
theorem add_self (a : Matrix (Fin n) (Fin n') (ZMod 2)) : a + a = 0 :=
  Matrix.ext fun _ _ => ZModModule.add_self _

/-! ### The bimodule of a family of matrices -/

/-- The bimodule with the given operations. -/
noncomputable def module (M : Fin n → ℤ) (A : Fin n → ℚ) (F : Words n n) :
    DAOperations 0 0 ∅ 1 0 {1} where
  Gen := Fin n
  fintype := inferInstance
  left _ := ⟨∅, by decide⟩
  right _ := ⟨∅, by decide⟩
  maslov := M
  alexander := A
  op x as y := F (word as) x y • 1

variable {M : Fin n → ℤ} {A : Fin n → ℚ} {M' : Fin n' → ℤ} {A' : Fin n' → ℚ}
  {M'' : Fin n'' → ℤ} {A'' : Fin n'' → ℚ} {F : Words n n} {F' : Words n' n'} {F'' : Words n'' n''}

/-- The left side of the structure equation as a matrix. -/
theorem relation_eq (w : List Bool) (x y : Fin n) :
    (module M A F).relation x (w.map letter) y = (contract F w + conv F F w) x y • 1 := by
  have h1 : ∀ p : PureElement 1 0 {1}, SliceAlgebra.differential (basisElem p) = 0 := fun p => by
    obtain ⟨b, rfl⟩ := exists_letter p
    exact differential_letter b
  have h2 : (module M A F).relation x (w.map letter) y =
      0 + 0 + contract F w x y • 1 + conv F F w x y • 1 := by
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (EmptyLine.differential_smul_one _) (Finset.sum_eq_zero fun j _ => ?_))
      (sum_contract F w x y)) (sum_conv F F w x y)
    rw [h1, map_zero]
  rw [h2, zero_add, zero_add, ← add_smul]
  rfl

/-- A family of matrices gives a type DA bimodule if it is strictly unital, graded and satisfies the
structure equation. -/
theorem isDABimodule_module (unit : F [false] = 1)
    (among : ∀ w, 2 ≤ w.length → false ∈ w → F w = 0)
    (graded : ∀ w x y, F w x y ≠ 0 → M y = M x - w.count true + w.length - 1 ∧
      A y = A x - w.count true)
    (structure_eq : ∀ w, contract F w + conv F F w = 0) : (module M A F).IsDABimodule := by
  have hF : ∀ w (x y : Fin n), (module M A F).op x (w.map letter) y = F w x y • 1 :=
    fun w x y => congrArg (F · x y • (1 : SliceAlgebra 0 0 ∅)) (word_map w)
  have hg : ∀ (x : Fin n) as (y : Fin n) b, coeff ((module M A F).op x as y) b ≠ 0 →
      M y = M x + (as.map PureElement.maslov).sum + as.length - 1 ∧
        A y = A x + (as.map PureElement.alexander).sum := fun x as y b hb => by
    obtain ⟨w, rfl⟩ := exists_word as
    rw [hF, coeff_smul_one] at hb
    rw [(sum_gradings w).1, (sum_gradings w).2, List.length_map, ← sub_eq_add_neg,
      ← sub_eq_add_neg]
    exact graded w x y hb
  have hw : ∀ s, (PureElement.idem s : PureElement 1 0 {1}) = letter false := fun s =>
    (letter_false s).symm
  refine ⟨fun _ _ _ _ _ => ⟨EmptyLine.state_eq _ _, EmptyLine.state_eq _ _⟩,
    fun _ as _ _ => composable as _ _, fun (x : Fin n) => ?_, fun (x : Fin n) (y : Fin n) h => ?_,
    fun x as y h hs => ?_, fun x as y b hb => ?_, fun x as y b hb => ?_,
    fun (x : Fin n) as (y : Fin n) => ?_⟩
  · rw [hw]
    refine (hF [false] x x).trans ?_
    rw [unit, Matrix.one_apply_eq, one_smul, EmptyLine.one_eq]
  · rw [hw]
    refine (hF [false] x y).trans ?_
    rw [unit, Matrix.one_apply_ne (show (x : Fin n) ≠ y from h), zero_smul]
  · obtain ⟨w, rfl⟩ := exists_word as
    obtain ⟨s, hs⟩ := hs
    rw [hw] at hs
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hs
    have hb' : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd (congrArg PureElement.gens e) (by decide)
    rw [List.length_map] at h
    refine (hF w x y).trans ?_
    rw [among w h (hb' ▸ hb)]
    exact zero_smul _ _
  · rw [EmptyLine.eq_idem b ⟨∅, by decide⟩, (PureElement.idem_gradings _).1, zero_add]
    exact (hg x as y b hb).1
  · rw [EmptyLine.eq_idem b ⟨∅, by decide⟩, (PureElement.idem_gradings _).2.1, zero_add]
    exact (hg x as y b hb).2
  · obtain ⟨w, rfl⟩ := exists_word as
    rw [relation_eq, structure_eq]
    exact zero_smul _ _

/-! ### At most two inputs -/

/-- Operations with at most two inputs: the differential `d`, the action `c` of the generator, and
the operation `t` that reads it twice. -/
def ops (d c t : Matrix (Fin n) (Fin n) (ZMod 2)) : Words n n
  | [] => d
  | [false] => 1
  | [true] => c
  | [true, true] => t
  | _ => 0

/-- There are no operations with three inputs. -/
theorem ops_eq_zero (d c t : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∀ w : List Bool, 3 ≤ w.length → ops d c t w = 0
  | _ :: _ :: _ :: _, _ => by simp [ops]

/-- The structure equation on all words follows from five of them. -/
theorem ops_structure {d c t : Matrix (Fin n) (Fin n) (ZMod 2)} (h0 : d * d = 0)
    (h1 : d * c + c * d = 0) (h2 : d * t + c * c + t * d = 0) (h3 : c * t + t * c = 0)
    (h4 : t * t = 0) : ∀ w, contract (ops d c t) w + conv (ops d c t) (ops d c t) w = 0
  | [] => by simp [contract, conv, ops, h0]
  | [a] => by
    cases a <;> simp [contract, conv, ops, Finset.sum_range_succ, h1, add_self]
  | [a, b] => by
    cases a <;> cases b <;> simp [contract, conv, ops, Finset.sum_range_succ, add_self, h2]
  | [a, b, e] => by
    cases a <;> cases b <;> cases e <;>
      simp [contract, conv, ops, Finset.sum_range_succ, Fin.sum_univ_succ, add_self, h3]
  | [a, b, e, f] => by
    cases a <;> cases b <;> cases e <;> cases f <;>
      simp [contract, conv, ops, Finset.sum_range_succ, Fin.sum_univ_succ, h4]
  | a :: b :: e :: f :: g :: r => by
    rw [contract_eq_zero (ops_eq_zero d c t) _ (by simp),
      conv_eq_zero (ops_eq_zero d c t) (ops_eq_zero d c t) _ (by simp), add_zero]

/-- The laws of a type DA bimodule with at most two inputs. -/
theorem isDABimodule_ops {d c t : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hd : ∀ x y, d x y ≠ 0 → M y = M x - 1 ∧ A y = A x)
    (hc : ∀ x y, c x y ≠ 0 → M y = M x - 1 ∧ A y = A x - 1)
    (ht : ∀ x y, t x y ≠ 0 → M y = M x - 1 ∧ A y = A x - 2) (h0 : d * d = 0)
    (h1 : d * c + c * d = 0) (h2 : d * t + c * c + t * d = 0) (h3 : c * t + t * c = 0)
    (h4 : t * t = 0) : (module M A (ops d c t)).IsDABimodule := by
  refine isDABimodule_module rfl (fun w hw h => ?_) (fun w x y h => ?_)
    (ops_structure h0 h1 h2 h3 h4)
  · match w, hw with
    | [a, b], _ => cases a <;> cases b <;> simp_all [ops]
    | _ :: _ :: _ :: _, _ => exact ops_eq_zero d c t _ (by simp)
  · match w with
    | [] => simpa using hd x y h
    | [false] =>
      obtain rfl : x = y := by_contra fun e => h (Matrix.one_apply_ne e)
      simp
    | [true] => simpa using hc x y h
    | [true, true] => simpa using ht x y h
    | [false, _] => exact absurd rfl h
    | [true, false] => exact absurd rfl h
    | _ :: _ :: _ :: _ => exact absurd (congrFun (congrFun (ops_eq_zero d c t _ (by simp)) x) y) h

/-- Matrices on the powers of the generator: `p` without input, `q` on the generator and `r` on the
generator twice. -/
def powers (p q r : Matrix (Fin n) (Fin n') (ZMod 2)) : Words n n'
  | [] => p
  | [true] => q
  | [true, true] => r
  | _ => 0

/-- Without the last matrix there are no two inputs. -/
theorem powers_eq_zero (p q : Matrix (Fin n) (Fin n') (ZMod 2)) :
    ∀ w : List Bool, 2 ≤ w.length → powers p q 0 w = 0
  | [a, b], _ => by cases a <;> cases b <;> simp [powers]
  | _ :: _ :: _ :: _, _ => by simp [powers]

/-- Without higher operations there are no two inputs. -/
theorem ops_zero_eq_zero (d c : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∀ w : List Bool, 2 ≤ w.length → ops d c 0 w = 0
  | [a, b], _ => by cases a <;> cases b <;> simp [ops]
  | _ :: _ :: _ :: _, _ => by simp [ops]

/-- A composite of maps with at most one input. -/
theorem conv_powers (p q : Matrix (Fin n) (Fin n') (ZMod 2))
    (p' q' : Matrix (Fin n') (Fin n'') (ZMod 2)) :
    conv (powers p q 0) (powers p' q' 0) = powers (p * p') (p * q' + q * p') (q * q') := by
  refine funext fun w => ?_
  match w with
  | [] => simp [conv, powers]
  | [a] => cases a <;> simp [conv, powers, Finset.sum_range_succ]
  | [a, b] => cases a <;> cases b <;> simp [conv, powers, Finset.sum_range_succ]
  | a :: b :: e :: r =>
    rw [conv_eq_zero (powers_eq_zero p q) (powers_eq_zero p' q') _ (by simp)]
    simp [powers]

end FurtherTheory.ExteriorModules
