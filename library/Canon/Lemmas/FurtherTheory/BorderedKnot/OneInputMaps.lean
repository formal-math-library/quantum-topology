/-
Maps that read one element of a slice algebra and return another.
-/
import Canon.Lemmas.BorderedKnot.MaximumBimodule
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws

/-!
# Maps with one input

The operations of the identity bimodule read one input and return it.  Other linear maps of a slice
algebra that keep the two states have the same form.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `FurtherTheory.returning`: the maps that read one input and return a value of it.
* `FurtherTheory.identityBimodule`: the bimodule that returns its one input.
* `FurtherTheory.counted`: the multiple of a pure element by the number of its exterior generators.

## Main results

* `FurtherTheory.extend_counted`: the value of the second on combinations.
-/

namespace FurtherTheory

open BorderedKnot SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

/-- The maps that read one input `a` between its two states and return `g a`. -/
noncomputable def returning (g : PureElement m k S → SliceAlgebra m k S) (x : IdemState m k)
    (as : List (PureElement m k S)) (y : IdemState m k) : SliceAlgebra m k S :=
  match as with
  | [a] => if a.left = x ∧ a.right = y then g a else 0
  | _ => 0

/-- The bimodule with one generator for each state that returns its one input. -/
noncomputable abbrev identityBimodule (m k : ℕ) (S : Finset ℕ) : DAOperations m k S m k S where
  Gen := IdemState m k
  fintype := inferInstance
  left x := x
  right x := x
  maslov _ := 0
  alexander _ := 0
  op := returning basisElem

/-- Only lists of one input have a value. -/
theorem returning_of_length (g : PureElement m k S → SliceAlgebra m k S)
    {as : List (PureElement m k S)} (h : as.length ≠ 1) (x y : IdemState m k) :
    returning g x as y = 0 := by
  rcases as with _ | ⟨a, _ | ⟨b, r⟩⟩
  · rfl
  · simp at h
  · rfl

/-- So have the operations of the identity bimodule. -/
theorem identityBimodule_op {as : List (PureElement m k S)} (h : as.length ≠ 1)
    (x y : IdemState m k) : (identityBimodule m k S).op x as y = 0 :=
  returning_of_length basisElem h x y

/-- The value between the states of the input. -/
theorem returning_self (g : PureElement m k S → SliceAlgebra m k S) (a : PureElement m k S) :
    returning g a.left [a] a.right = g a := by
  rw [returning]
  exact if_pos ⟨rfl, rfl⟩

/-- The linear extension of zero. -/
theorem extend_zero {m' k' : ℕ} {S' : Finset ℕ} (v : SliceAlgebra m k S) :
    extend (fun _ => (0 : SliceAlgebra m' k' S')) v = 0 := by
  induction v using SliceAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, hu, hv, add_zero]
  | single p r => simp

/-- The linear extension depends on the terms of the element only. -/
theorem extend_congr {m' k' : ℕ} {S' : Finset ℕ} {f g : PureElement m k S → SliceAlgebra m' k' S'}
    {v : SliceAlgebra m k S} (h : ∀ p, coeff v p ≠ 0 → f p = g p) : extend f v = extend g v :=
  (Finsupp.linearCombination_apply _ _).trans ((Finsupp.sum_congr fun p hp => by
    rw [h p (Finsupp.mem_support_iff.1 hp)]).trans (Finsupp.linearCombination_apply _ _).symm)

/-- The derivative of a pure element keeps its states. -/
theorem states_of_differential {a p : PureElement m k S}
    (h : coeff (SliceAlgebra.differential (basisElem a)) p ≠ 0) :
    p.left = a.left ∧ p.right = a.right := by
  rw [coeff_eq, differential_basisElem, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have := eq_some_of_coeff_ne_zero (o := PureElement.deriv j a) (b := p) hj
  unfold PureElement.deriv at this
  split_ifs at this
  obtain ⟨e1, e2, -⟩ := PureElement.eq_of_ofData this
  exact ⟨e1, e2⟩

/-- The value on a combination of inputs with given states. -/
theorem extend_returning (g : PureElement m k S → SliceAlgebra m k S) (x y : IdemState m k)
    (v : SliceAlgebra m k S) {s t : IdemState m k}
    (hv : ∀ p, coeff v p ≠ 0 → p.left = s ∧ p.right = t) :
    extend (fun b => returning g x [b] y) v = if s = x ∧ t = y then extend g v else 0 := by
  split_ifs with h
  · refine extend_congr fun p hp => ?_
    obtain ⟨e1, e2⟩ := hv p hp
    exact if_pos ⟨e1.trans h.1, e2.trans h.2⟩
  · refine (extend_congr (g := fun _ => 0) fun p hp => ?_).trans (extend_zero v)
    obtain ⟨e1, e2⟩ := hv p hp
    exact if_neg fun e => h ⟨e1.symm.trans e.1, e2.symm.trans e.2⟩

/-- The terms of a product of two inputs have the outer states. -/
theorem states_of_mul {a b p : PureElement m k S} (h : coeff (basisElem a * basisElem b) p ≠ 0) :
    p.left = a.left ∧ p.right = b.right ∧ p.gens.card = a.gens.card + b.gens.card := by
  rw [mul_def, mulHom_basisElem] at h
  obtain ⟨-, hd, h3, h4, -, h6⟩ := PureElement.of_mul_eq_some (eq_some_of_coeff_ne_zero h)
  exact ⟨h3, h4, by rw [h6, Finset.card_union_of_disjoint hd]⟩

/-- A product of an operation and a map on two inputs. -/
theorem sum_returning (g h : PureElement m k S → SliceAlgebra m k S) (x y : IdemState m k)
    (a b : PureElement m k S) :
    ∑ z : IdemState m k, returning g x [a] z * returning h z [b] y =
      if a.left = x ∧ b.right = y ∧ a.right = b.left then g a * h b else 0 := by
  rw [Finset.sum_eq_single a.right
    (fun z _ hz => mul_eq_zero_of_left (if_neg fun e => hz e.2.symm) _) (by simp)]
  show (if _ then _ else _) * (if _ then _ else _) = _
  by_cases h1 : a.left = x
  · by_cases h2 : b.left = a.right ∧ b.right = y
    · rw [if_pos ⟨h1, rfl⟩, if_pos h2, if_pos ⟨h1, h2.2, h2.1.symm⟩]
    · rw [if_neg h2, mul_zero, if_neg fun e => h2 ⟨e.2.2.symm, e.2.1⟩]
  · rw [if_neg fun e => h1 e.1, zero_mul, if_neg fun e => h1 e.1]

/-- A pure element, times the number of its exterior generators. -/
noncomputable def counted (a : PureElement m k S) : SliceAlgebra m k S :=
  a.gens.card • basisElem a

/-- The combination of elements with equally many generators, times this number. -/
theorem extend_counted {v : SliceAlgebra m k S} {n : ℕ}
    (h : ∀ p, coeff v p ≠ 0 → p.gens.card = n) : extend counted v = n • v := by
  have h1 : ∀ w : SliceAlgebra m k S,
      extend (fun p => n • (basisElem p : SliceAlgebra m k S)) w = n • w := fun w => by
    induction w using SliceAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, hu, hv, smul_add]
    | single p r => rw [map_smul, extend_basisElem, smul_comm]
  rw [← h1 v]
  exact extend_congr fun p hp => by rw [counted, h p hp]

/-- The derivative of a pure element has one generator less. -/
theorem card_of_differential {a p : PureElement m k S}
    (h : coeff (SliceAlgebra.differential (basisElem a)) p ≠ 0) :
    p.gens.card = a.gens.card - 1 ∧ a.gens.card ≠ 0 := by
  rw [coeff_eq, differential_basisElem, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨j, hj, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have := eq_some_of_coeff_ne_zero (o := PureElement.deriv j a) (b := p) h
  unfold PureElement.deriv at this
  rw [if_pos hj] at this
  obtain ⟨-, -, -, e⟩ := PureElement.eq_of_ofData this
  exact ⟨by rw [e, Finset.card_erase_of_mem hj], Finset.card_ne_zero_of_mem hj⟩

end FurtherTheory
