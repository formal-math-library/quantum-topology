/-
Partial fractions of the generating functions at a balanced set of nodes.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.ParamScale
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Partial fractions of the generating functions

At a vertex of a walk rule the eigenvalues of the steps are the nodes of the generating
function; they form a family indexed by the steps. When such a family is balanced, that is has
an odd number `2 m + 1` of members and the product of the numbers `1 + η x` is `r ^ (-2 m)`, the
rational function

`(r / (1 + η u) + 1 / (2 u + η u ^ 2 + r⁻¹ (d - 1))) * ∏ x, (u - conj x) / (u - x)`

is the shift plus the sum of the gains over `u - x`, and the gains add up to `d`. The nodes
may be different, or two of them may be equal at a twin point: a zero of the first factor where
`conj` is one step to the right, as for the two associate neighbours of a self-associate diagram
of an even orthogonal group, or one step below, as for their transposes in the fusion categories.
The pole there is simple, and its residue is shared by halves.
This is the identity behind the quantum dimensions; it is proved over any field in which `2` is
invertible, with no assumption on `q`.

## Main definitions

* `TubaWenzl.Param.IsRightTwin`, `TubaWenzl.Param.IsTwin`: the twin points.
* `TubaWenzl.Param.gain`: the share of a node in the residue.
* `TubaWenzl.Param.IsBalanced`, `TubaWenzl.Param.IsSeparated`: the conditions on the nodes.

## Main results

* `TubaWenzl.Param.IsBalanced.gen_eq`, `TubaWenzl.Param.IsBalanced.sum_gain`.
* `TubaWenzl.Param.gain_mul_gain`, `TubaWenzl.Param.gain_mul_gain_twin`: the gains at the two
  ends of a step are inverse to each other.
-/

namespace TubaWenzl

namespace Param

open Polynomial Finset

universe u

variable {k : Type u} [Field k] (P : Param k) {ι κ : Type*}

/-- A point where the first factor of the product form vanishes and that `conj` moves one step
to the right. -/
structure IsRightTwin (x : k) : Prop where
  /-- The conjugate is the neighbour on the right. -/
  conj_eq : P.conj x = P.right x
  /-- The value of `scale`. -/
  scale_eq : P.scale x = ((P.q : k) * P.r)⁻¹
  /-- The second neighbour on the right is another point. -/
  right_right_ne : P.right (P.right x) ≠ x

/-- A twin point: a right twin point of the parameters or of their transposes, so that `conj`
moves it one step to the right or one step below. -/
def IsTwin (x : k) : Prop := P.IsRightTwin x ∨ P.transpose.IsRightTwin x

/-- The step to the right is `q` times the scale. -/
theorem right_sub (a : k) : P.right a - a = P.q * P.scale a := by
  have := mul_inv_cancel₀ P.q.ne_zero
  simp only [right, scale, eta]
  linear_combination a * this

/-- No other node of a family has the value of the node `i`. -/
def IsSimple (s : Finset ι) (v : ι → k) (i : ι) : Prop := ∀ j ∈ s, v j = v i → j = i

/-- The share of the node `i` of a family in the residue at its value. -/
noncomputable def gain (s : Finset ι) (v : ι → k) (i : ι) : k := by
  classical exact
    (if IsSimple s v i then ((P.r : k) * P.loopDen (v i) + P.scale (v i)) / P.scale (v i) ^ 2
      else -((P.r : k) * P.scale (v i) + ((P.r : k) * P.scale (v i))⁻¹) /
        (2 * P.r * P.scale (v i) ^ 2)) *
      ∏ j ∈ s with v j ≠ v i, (v i - P.conj (v j)) / (v i - v j)

omit [Field k] in
/-- For a simple node, the nodes of other values are all the other nodes. -/
theorem IsSimple.filter_eq [DecidableEq ι] [DecidableEq k] {s : Finset ι} {v : ι → k} {i : ι}
    (h : IsSimple s v i) : s.filter (fun j => v j ≠ v i) = s.erase i := by
  ext j
  simp only [mem_filter, mem_erase]
  exact ⟨fun hj => ⟨fun e => hj.2 (by rw [e]), hj.1⟩,
    fun hj => ⟨hj.2, fun e => hj.1 (h j hj.2 e)⟩⟩

/-- The gain of a simple node, with the product over the other nodes. -/
theorem gain_of_simple [DecidableEq ι] {s : Finset ι} {v : ι → k} {i : ι}
    (h : IsSimple s v i) :
    P.gain s v i = ((P.r : k) * P.loopDen (v i) + P.scale (v i)) / P.scale (v i) ^ 2 *
      ∏ j ∈ s.erase i, (v i - P.conj (v j)) / (v i - v j) := by
  classical
  rw [gain, if_pos h, h.filter_eq]

/-- The gain of a repeated node, with the product over the nodes of other values. -/
theorem gain_of_not_simple [DecidableEq k] {s : Finset ι} {v : ι → k} {i : ι}
    (h : ¬IsSimple s v i) :
    P.gain s v i = -((P.r : k) * P.scale (v i) + ((P.r : k) * P.scale (v i))⁻¹) /
        (2 * P.r * P.scale (v i) ^ 2) *
      ∏ j ∈ s with v j ≠ v i, (v i - P.conj (v j)) / (v i - v j) := by
  rw [gain, if_neg h]
  congr 2
  exact Finset.filter_congr_decidable _ _ _

/-- A simple node differs from every other node, so the product of the differences is nonzero. -/
theorem IsSimple.sub_ne_zero [DecidableEq ι] {s : Finset ι} {v : ι → k} {i : ι}
    (h : IsSimple s v i) : ∏ j ∈ s.erase i, (v i - v j) ≠ 0 :=
  prod_ne_zero_iff.2 fun j hj =>
    _root_.sub_ne_zero.2 fun e => ne_of_mem_erase hj (h j (mem_of_mem_erase hj) e.symm)

/-- The product of `(u - conj x) / (u - x)` over the nodes. -/
def ratio (s : Finset ι) (v : ι → k) (u : k) : k := ∏ i ∈ s, (u - P.conj (v i)) / (u - v i)

/-- A family of `2 m + 1` nodes with the product of the `1 + η x` equal to `r ^ (-2 m)`; for
`η = 0`, where this says nothing, the nodes add up to `-m r⁻¹ (d - 1)`. -/
structure IsBalanced (s : Finset ι) (v : ι → k) (m : ℕ) : Prop where
  scale_ne : ∀ i ∈ s, P.scale (v i) ≠ 0
  card : s.card = 2 * m + 1
  prod_scale : ∏ i ∈ s, P.scale (v i) = (((P.r : k)⁻¹) ^ 2) ^ m
  sum : P.eta = 0 → ∑ i ∈ s, v i = -((m : k) * ((P.r : k)⁻¹ * (P.d - 1)))

/-- The nodes are different, except that two of them may share a twin point. -/
def IsSeparated (s : Finset ι) (v : ι → k) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, v j = v i → j = i ∨
    P.IsTwin (v i) ∧ ∀ l ∈ s, v l = v i → l = i ∨ l = j

/-- In a separated family a repeated node is a twin point shared by exactly one other node. -/
theorem IsSeparated.eq_twin {s : Finset ι} {v : ι → k} (h : P.IsSeparated s v) {i : ι}
    (hi : i ∈ s) (hs : ¬IsSimple s v i) :
    P.IsTwin (v i) ∧ ∃ j ∈ s, j ≠ i ∧ v j = v i ∧ ∀ l ∈ s, v l = v i → l = i ∨ l = j := by
  simp only [IsSimple, not_forall, exists_prop] at hs
  obtain ⟨j, hj, e, hne⟩ := hs
  obtain ⟨ht, hl⟩ := (h i hi j hj e).resolve_left hne
  exact ⟨ht, j, hj, hne, e, hl⟩

/-- The product of the differences from a conjugate point. -/
theorem prod_conj_sub {s : Finset ι} {v : ι → k} (hv : ∀ i ∈ s, P.scale (v i) ≠ 0) {u : k}
    (hu : P.scale u ≠ 0) :
    (∏ i ∈ s, (P.conj u - v i)) * P.scale u ^ s.card =
      (-1) ^ s.card * ((∏ i ∈ s, (u - P.conj (v i))) * ∏ i ∈ s, P.scale (v i)) := by
  rw [← prod_const, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_const,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [P.conj_sub hu (hv i hi), neg_one_mul]

/-- A polynomial with a root is the product of the linear factor with one of lower degree and
the same leading coefficient. -/
theorem exists_eq_linear_mul {f : k[X]} {a : k} (ha : f.IsRoot a) {n : ℕ}
    (hn : f.natDegree ≤ n + 1) :
    ∃ g : k[X], f = (Polynomial.X - C a) * g ∧ g.natDegree ≤ n ∧ g.coeff n = f.coeff (n + 1) := by
  refine ⟨f /ₘ (Polynomial.X - C a), (mul_divByMonic_eq_iff_isRoot.2 ha).symm, ?_, ?_⟩
  · rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]
    omega
  · have hg : (f /ₘ (Polynomial.X - C a)).natDegree ≤ n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]
      omega
    have := coeff_mul_add_eq_of_natDegree_le (natDegree_X_sub_C_le a) hg
    rw [mul_divByMonic_eq_iff_isRoot.2 ha, add_comm 1 n] at this
    rw [this, coeff_sub, coeff_X_one, coeff_C, if_neg one_ne_zero, sub_zero, one_mul]

namespace IsRightTwin

variable {P} {x : k} (hx : P.IsRightTwin x)
include hx

/-- The scale of a right twin point is nonzero. -/
theorem scale_ne_zero : P.scale x ≠ 0 := by
  rw [hx.scale_eq]
  exact inv_ne_zero (mul_ne_zero P.q.ne_zero P.r.ne_zero)

/-- A right twin point exceeds its conjugate by `-r⁻¹`. -/
theorem sub_conj_eq : x - P.conj x = -(P.r : k)⁻¹ := by
  have := mul_inv_cancel₀ P.q.ne_zero
  rw [hx.conj_eq, ← neg_sub, P.right_sub, hx.scale_eq, mul_inv, ← mul_assoc, this, one_mul]

/-- At a right twin point `r` times the scale less its inverse is `-η`. -/
theorem scale_sub_inv : (P.r : k) * P.scale x - ((P.r : k) * P.scale x)⁻¹ = -P.eta := by
  have := P.q.ne_zero
  have := P.r.ne_zero
  rw [hx.scale_eq, eta]
  field_simp
  ring

end IsRightTwin

namespace IsTwin

variable {P} {x : k} (hx : P.IsTwin x)
include hx

/-- The conjugate of a twin point is its neighbour to the right or below. -/
theorem conj_eq : P.conj x = P.right x ∨ P.conj x = P.below x :=
  hx.imp (·.conj_eq) fun h => by simpa [transpose_conj, transpose_right] using h.conj_eq

/-- The scale of a twin point is nonzero. -/
theorem scale_ne_zero : P.scale x ≠ 0 :=
  hx.elim (·.scale_ne_zero) fun h => by simpa using h.scale_ne_zero

/-- A twin point exceeds its conjugate by `-r⁻¹`. -/
theorem sub_conj_eq : x - P.conj x = -(P.r : k)⁻¹ :=
  hx.elim (·.sub_conj_eq) fun h => by simpa [transpose_conj] using h.sub_conj_eq

/-- At a twin point `r` times the scale less its inverse is `-η`. -/
theorem scale_sub_inv : (P.r : k) * P.scale x - ((P.r : k) * P.scale x)⁻¹ = -P.eta :=
  hx.elim (·.scale_sub_inv) fun h => by simpa using h.scale_sub_inv

/-- At a twin point the loop denominator is `-r⁻¹` times the scale. -/
theorem loopDen_eq : P.loopDen x = -(P.r : k)⁻¹ * P.scale x := by
  rw [← hx.sub_conj_eq, P.sub_conj hx.scale_ne_zero, div_mul_cancel₀ _ hx.scale_ne_zero]

/-- The loop denominator of a twin point is nonzero. -/
theorem loopDen_ne_zero : P.loopDen x ≠ 0 := by
  rw [hx.loopDen_eq]
  exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero P.r.ne_zero)) hx.scale_ne_zero

/-- The numerator `r * loopDen + scale` vanishes at a twin point. -/
theorem num_eq_zero : (P.r : k) * P.loopDen x + P.scale x = 0 := by
  have := mul_inv_cancel₀ P.r.ne_zero
  rw [hx.loopDen_eq]
  linear_combination (-P.scale x) * this

/-- A twin point is not fixed by `conj`. -/
theorem conj_ne : P.conj x ≠ x := fun e =>
  hx.loopDen_ne_zero ((P.conj_eq_self_iff hx.scale_ne_zero).1 e)

/-- The conjugate of a twin point is none. -/
theorem not_conj (h2 : (2 : k) ≠ 0) : ¬P.IsTwin (P.conj x) := fun h => by
  have e := h.sub_conj_eq
  rw [P.conj_conj hx.scale_ne_zero, ← neg_sub, hx.sub_conj_eq, neg_neg] at e
  have : (2 : k) * (P.r : k)⁻¹ = 0 := by linear_combination e
  simp [h2, P.r.ne_zero] at this

end IsTwin

namespace IsBalanced

variable {P} {s : Finset ι} {v : ι → k} {m : ℕ} (hX : P.IsBalanced s v m)
include hX

/-- At a fixed point of `conj` the numerator is minus `scale` times the denominator. -/
theorem prod_eq_of_loopDen {u : k} (hs : P.loopDen u = 0) :
    ∏ i ∈ s, (u - P.conj (v i)) = -(P.scale u * ∏ i ∈ s, (u - v i)) := by
  have hu := P.scale_ne_zero_of_loopDen hs
  have h := P.prod_conj_sub hX.scale_ne hu
  rw [(P.conj_eq_self_iff hu).2 hs, hX.prod_scale, hX.card, pow_succ, pow_succ, pow_mul,
    pow_mul, neg_one_sq, one_pow, P.scale_sq u, hs, mul_zero, add_zero] at h
  have hr : (((P.r : k)⁻¹) ^ 2) ^ m ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero 2 (inv_ne_zero P.r.ne_zero))
  refine mul_left_cancel₀ hr ?_
  linear_combination h

/-- At a node fixed by `conj` the other factors of numerator and denominator differ by `scale`. -/
theorem prod_erase_eq_of_loopDen [DecidableEq ι] {i : ι} (hi : i ∈ s)
    (hs : P.loopDen (v i) = 0) :
    ∏ j ∈ s.erase i, (v i - P.conj (v j)) = P.scale (v i) * ∏ j ∈ s.erase i, (v i - v j) := by
  have hu := P.scale_ne_zero_of_loopDen hs
  have h := P.prod_conj_sub (s := s.erase i) (fun j hj => hX.scale_ne j (mem_of_mem_erase hj)) hu
  have hc : (s.erase i).card = 2 * m := by rw [card_erase_of_mem hi, hX.card]; omega
  have hp := mul_prod_erase s (fun j => P.scale (v j)) hi
  rw [hX.prod_scale] at hp
  rw [(P.conj_eq_self_iff hu).2 hs, hc, pow_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    P.scale_sq (v i), hs, mul_zero, add_zero] at h
  refine mul_left_cancel₀ (pow_ne_zero m (pow_ne_zero 2 (inv_ne_zero P.r.ne_zero))) ?_
  linear_combination (-P.scale (v i)) * h - (∏ j ∈ s.erase i, (v i - P.conj (v j))) * hp

/-- A simple node of a balanced family at which the loop denominator vanishes has gain one. -/
theorem gain_eq_one {i : ι} (hi : i ∈ s) (hsi : IsSimple s v i) (hs : P.loopDen (v i) = 0) :
    P.gain s v i = 1 := by
  classical
  have hu := P.scale_ne_zero_of_loopDen hs
  have hden := hsi.sub_ne_zero
  rw [P.gain_of_simple hsi, prod_div_distrib, hX.prod_erase_eq_of_loopDen hi hs, hs]
  field_simp
  ring

/-- The generating function of the gains is the product form, and the gains add up to `d`. -/
theorem exists_poly (h2 : (2 : k) ≠ 0) :
    ∃ W : k[X], W.natDegree ≤ 2 * m ∧ W.coeff (2 * m) = P.d ∧
      (∀ u, P.scale u * P.loopDen u * W.eval u =
        ((P.r : k) * P.loopDen u + P.scale u) * ∏ i ∈ s, (u - P.conj (v i)) -
          ((P.r : k)⁻¹ * P.loopDen u - P.scale u ^ 2) * ∏ i ∈ s, (u - v i)) ∧
      (∀ i ∈ s, IsSimple s v i →
        W.eval (v i) = P.gain s v i * ∏ j ∈ (by classical exact s.erase i), (v i - v j)) ∧
      ∀ i ∈ s, ∀ j ∈ s, j ≠ i → v j = v i → P.IsTwin (v i) →
        (∀ l ∈ s, v l = v i → l = i ∨ l = j) →
        ∃ g : k[X], W = (Polynomial.X - C (v i)) * g ∧ g.natDegree ≤ 2 * m - 1 ∧
          g.eval (v i) = 2 * P.gain s v i *
            ∏ l ∈ (by classical exact s.filter fun l => v l ≠ v i), (v i - v l) := by
  classical
  let Num : k[X] := ∏ i ∈ s, (Polynomial.X - C (P.conj (v i)))
  let Den : k[X] := ∏ i ∈ s, (Polynomial.X - C (v i))
  let U : k[X] := C P.eta * Polynomial.X + C 1
  let S : k[X] := C P.eta * Polynomial.X ^ 2 + C 2 * Polynomial.X +
    C ((P.r : k)⁻¹ * (P.d - 1))
  have hUe : ∀ u, U.eval u = P.scale u := fun u => by simp [U, scale]; ring
  have hSe : ∀ u, S.eval u = P.loopDen u := fun u => by simp [S, loopDen]; ring
  have hNe : ∀ u, Num.eval u = ∏ i ∈ s, (u - P.conj (v i)) := fun u => by simp [Num, eval_prod]
  have hDe : ∀ u, Den.eval u = ∏ i ∈ s, (u - v i) := fun u => by simp [Den, eval_prod]
  have hNm : Num.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _
  have hDm : Den.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _
  have hNd : Num.natDegree = 2 * m + 1 := by simp [Num, hX.card]
  have hDd : Den.natDegree = 2 * m + 1 := by simp [Den, hX.card]
  have hNc : Num.coeff (2 * m + 1) = 1 := hNd ▸ hNm.coeff_natDegree
  have hDc : Den.coeff (2 * m + 1) = 1 := hDd ▸ hDm.coeff_natDegree
  have hU1 : U.natDegree ≤ 1 := natDegree_linear_le
  have hUc : U.coeff 1 = P.eta := by simp [U, coeff_one]
  -- the part with the denominator `scale`
  let f₁ : k[X] := C (P.r : k) * Num - C (P.r : k)⁻¹ * Den
  have hf₁ : f₁.natDegree ≤ 2 * m + 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans hNd.le
    · exact (natDegree_C_mul_le _ _).trans hDd.le
  have hf₁c : f₁.coeff (2 * m + 1) = (P.r : k) - (P.r : k)⁻¹ := by
    simp [f₁, hNc, hDc]
  obtain ⟨P₁, hP₁, hP₁d, hP₁c⟩ : ∃ g, f₁ = U * g ∧ g.natDegree ≤ 2 * m ∧
      g.coeff (2 * m) = P.d - 1 := by
    by_cases hη : P.eta = 0
    · refine ⟨f₁, by simp [U, hη], ?_, ?_⟩
      · refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
        rcases (Nat.succ_le_of_lt hj).eq_or_lt with e | e
        · rw [← e, hf₁c, P.skein, show (P.q : k) - (P.q : k)⁻¹ = P.eta from rfl, hη, zero_mul]
        · exact coeff_eq_zero_of_natDegree_lt (hf₁.trans_lt e)
      · have hr : (P.r : k)⁻¹ = P.r := by
          have := P.skein
          rw [show (P.q : k) - (P.q : k)⁻¹ = P.eta from rfl, hη, zero_mul, sub_eq_zero] at this
          exact this.symm
        have hN : Num.coeff (2 * m) = -∑ i ∈ s, P.conj (v i) := by
          have := prod_X_sub_C_coeff_card_pred s (fun i => P.conj (v i)) (by rw [hX.card]; omega)
          rwa [hX.card, Nat.add_sub_cancel] at this
        have hD : Den.coeff (2 * m) = -∑ i ∈ s, v i := by
          have := prod_X_sub_C_coeff_card_pred s v (by rw [hX.card]; omega)
          rwa [hX.card, Nat.add_sub_cancel] at this
        have hc : ∀ x, P.conj x = -x - (P.r : k)⁻¹ * (P.d - 1) := fun x => by
          simp [conj, hη]; ring
        have hrr : (P.r : k) * (P.r : k)⁻¹ = 1 := mul_inv_cancel₀ P.r.ne_zero
        simp only [f₁, coeff_sub, coeff_C_mul, hN, hD]
        rw [sum_congr rfl fun i _ => hc (v i), sum_sub_distrib, sum_neg_distrib, sum_const, hX.card,
          nsmul_eq_mul, hX.sum hη]
        push_cast
        simp only [hr] at hrr ⊢
        linear_combination (P.d - 1) * hrr
    · have hroot : f₁.IsRoot (-P.eta⁻¹) := by
        have e : ∀ z, -P.eta⁻¹ - z = -P.eta⁻¹ * P.scale z := fun z => by
          rw [scale]; field_simp; ring
        have hsc : ∏ i ∈ s, P.scale (P.conj (v i)) =
            (((P.r : k)⁻¹) ^ 2) ^ (m + 1) := by
          rw [prod_congr rfl fun i hi => P.scale_conj (hX.scale_ne i hi), prod_div_distrib,
            prod_const, hX.card, hX.prod_scale, show 2 * m + 1 = m + 1 + m by omega, pow_add,
            mul_div_cancel_right₀ _
              (pow_ne_zero m (pow_ne_zero 2 (inv_ne_zero P.r.ne_zero)))]
        simp only [IsRoot, f₁, eval_sub, eval_mul, eval_C, hNe, hDe, e, prod_mul_distrib,
          prod_const, hX.card, hX.prod_scale, hsc]
        linear_combination ((-P.eta⁻¹) ^ (2 * m + 1) * (((P.r : k)⁻¹) ^ 2) ^ m * (P.r : k)⁻¹) *
          mul_inv_cancel₀ P.r.ne_zero
      obtain ⟨g, hg, hgd, hgc⟩ := exists_eq_linear_mul hroot hf₁
      refine ⟨C P.eta⁻¹ * g, ?_, (natDegree_C_mul_le _ _).trans hgd, ?_⟩
      · rw [hg, ← mul_assoc]
        congr 1
        simp only [U, map_neg, sub_neg_eq_add, add_mul, ← map_mul, mul_comm (C P.eta * _),
          ← mul_assoc (C P.eta⁻¹), inv_mul_cancel₀ hη, map_one, one_mul]
      · rw [coeff_C_mul, hgc, hf₁c, P.skein]
        exact inv_mul_cancel_left₀ hη _
  -- the part with the denominator `loopDen`
  let f₂ : k[X] := Num + U * Den
  have hroot₂ : ∀ u, P.loopDen u = 0 → f₂.IsRoot u := fun u hu => by
    simp [IsRoot, f₂, hNe, hDe, hUe, hX.prod_eq_of_loopDen hu]
  obtain ⟨P₂, hP₂, hP₂d, hP₂c⟩ : ∃ g, f₂ = S * g ∧ g.natDegree ≤ 2 * m ∧
      g.coeff (2 * m) = 1 := by
    by_cases hη : P.eta = 0
    · have hρ : f₂.IsRoot (-((P.r : k)⁻¹ * (P.d - 1)) / 2) := hroot₂ _ (by
        rw [loopDen, hη]; field_simp; ring)
      have hd : f₂.natDegree ≤ 2 * m + 1 := natDegree_add_le_of_degree_le hNd.le
        (by simp [U, hη, hDd])
      obtain ⟨g, hg, hgd, hgc⟩ := exists_eq_linear_mul hρ hd
      refine ⟨C (2 : k)⁻¹ * g, ?_, (natDegree_C_mul_le _ _).trans hgd, ?_⟩
      · have e2 : S = C 2 *
            (Polynomial.X - C (-((P.r : k)⁻¹ * (P.d - 1)) / 2)) := by
          simp only [S, hη, map_zero, zero_mul, zero_add]
          conv_rhs => rw [mul_sub, ← map_mul, mul_div_cancel₀ _ h2, map_neg, sub_neg_eq_add]
        rw [hg, e2, mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ h2, map_one, one_mul]
      · rw [coeff_C_mul, hgc]
        simp [f₂, U, hη, hNc, hDc, inv_mul_cancel₀ h2, one_add_one_eq_two]
    · have hd : f₂.natDegree ≤ 2 * m + 1 + 1 := natDegree_add_le_of_degree_le
        (hNd.le.trans (Nat.le_succ _))
        (natDegree_mul_le.trans (by omega))
      have hf₂c : f₂.coeff (2 * m + 1 + 1) = P.eta := by
        rw [coeff_add, coeff_eq_zero_of_natDegree_lt (hNd.trans_lt (Nat.lt_succ_self _)),
          zero_add, add_comm _ 1, coeff_mul_add_eq_of_natDegree_le hU1 hDd.le, hUc, hDc,
          mul_one]
      have hz : ∀ ε : k, ε ^ 2 = ((P.r : k)⁻¹) ^ 2 → P.loopDen ((ε - 1) / P.eta) = 0 :=
        fun ε hε => by
          have h := P.scale_sq ((ε - 1) / P.eta)
          rw [show P.scale ((ε - 1) / P.eta) = ε by rw [scale]; field_simp; ring, hε,
            left_eq_add, mul_eq_zero] at h
          exact h.resolve_left hη
      have hp := hroot₂ _ (hz _ rfl)
      have hn := hroot₂ _ (hz _ (neg_sq (P.r : k)⁻¹))
      obtain ⟨g, hg, hgd, hgc⟩ := exists_eq_linear_mul hp hd
      have hn' : g.IsRoot ((-(P.r : k)⁻¹ - 1) / P.eta) := by
        have := hn
        rw [IsRoot, hg, eval_mul, mul_eq_zero] at this
        refine this.resolve_left ?_
        rw [eval_sub, eval_X, eval_C, div_sub_div_same, div_eq_zero_iff]
        refine not_or.2 ⟨fun e => ?_, hη⟩
        have : (2 : k) * (P.r : k)⁻¹ = 0 := by linear_combination -e
        simp [h2, P.r.ne_zero] at this
      obtain ⟨g', hg', hgd', hgc'⟩ := exists_eq_linear_mul hn' hgd
      refine ⟨C P.eta⁻¹ * g', ?_, (natDegree_C_mul_le _ _).trans hgd', ?_⟩
      · rw [hg, hg', ← mul_assoc, ← mul_assoc]
        congr 1
        have e1 : (P.eta * ((P.r : k)⁻¹ * (P.d - 1))) = 1 - ((P.r : k)⁻¹) ^ 2 := P.eta_mul
        have e2 : S = C P.eta *
            ((Polynomial.X - C (((P.r : k)⁻¹ - 1) / P.eta)) *
              (Polynomial.X - C ((-(P.r : k)⁻¹ - 1) / P.eta))) := by
          have hsum : (2 : k) = -P.eta *
              (((P.r : k)⁻¹ - 1) / P.eta + (-(P.r : k)⁻¹ - 1) / P.eta) := by field_simp; ring
          have hprod : (P.r : k)⁻¹ * (P.d - 1) = P.eta *
              (((P.r : k)⁻¹ - 1) / P.eta * ((-(P.r : k)⁻¹ - 1) / P.eta)) := by
            refine mul_left_cancel₀ hη ?_
            rw [e1]; field_simp; ring
          simp only [S]
          rw [hsum, hprod]
          simp only [map_mul, map_neg, map_add]
          ring
        rw [e2, mul_comm (C P.eta) _, mul_assoc, ← map_mul, mul_inv_cancel₀ hη, map_one,
          mul_one]
      · rw [coeff_C_mul, hgc', hgc, hf₂c, inv_mul_cancel₀ hη]
  have hev : ∀ u, P.scale u * P.loopDen u * (P₁ + P₂).eval u =
      ((P.r : k) * P.loopDen u + P.scale u) * ∏ i ∈ s, (u - P.conj (v i)) -
        ((P.r : k)⁻¹ * P.loopDen u - P.scale u ^ 2) * ∏ i ∈ s, (u - v i) := fun u => by
    have e1 : ((P.r : k) * ∏ i ∈ s, (u - P.conj (v i))) - (P.r : k)⁻¹ * ∏ i ∈ s, (u - v i) =
        P.scale u * P₁.eval u := by
      rw [← hNe, ← hDe, ← hUe, ← eval_mul, ← hP₁]; simp [f₁]
    have e2 : (∏ i ∈ s, (u - P.conj (v i))) + P.scale u * ∏ i ∈ s, (u - v i) =
        P.loopDen u * P₂.eval u := by
      rw [← hNe, ← hDe, ← hUe, ← hSe, ← eval_mul, ← eval_mul, ← hP₂]; simp [f₂]
    rw [eval_add]
    linear_combination -(P.loopDen u) * e1 - P.scale u * e2
  refine ⟨P₁ + P₂, natDegree_add_le_of_degree_le hP₁d hP₂d,
    by rw [coeff_add, hP₁c, hP₂c, sub_add_cancel], hev, fun i hi hsi => ?_,
    fun i hi j hj hji hvj ht hl => ?_⟩
  · have hu := hX.scale_ne i hi
    have hden := hsi.sub_ne_zero
    have hN : Num.eval (v i) =
        (v i - P.conj (v i)) * ∏ j ∈ s.erase i, (v i - P.conj (v j)) := by
      rw [hNe, ← mul_prod_erase s _ hi]
    have hD : Den.eval (v i) = 0 := by rw [hDe]; exact prod_eq_zero hi (sub_self _)
    have e1 : P.scale (v i) * P₁.eval (v i) = (P.r : k) * Num.eval (v i) := by
      rw [← hUe, ← eval_mul, ← hP₁]; simp [f₁, hD]
    by_cases hs : P.loopDen (v i) = 0
    · rw [P.sub_conj hu, hs, zero_div, zero_mul] at hN
      rw [hN, mul_zero, mul_eq_zero] at e1
      rw [hX.gain_eq_one hi hsi hs, one_mul, eval_add, e1.resolve_left hu, zero_add]
      let T : k[X] := C P.eta * (Polynomial.X + C (v i)) + C 2
      let N' : k[X] := ∏ j ∈ s.erase i, (Polynomial.X - C (P.conj (v j)))
      let D' : k[X] := ∏ j ∈ s.erase i, (Polynomial.X - C (v j))
      have hS : S = (Polynomial.X - C (v i)) * T := by
        have hc : (P.r : k)⁻¹ * (P.d - 1) = -(2 * v i + P.eta * v i ^ 2) := by
          rw [loopDen] at hs; linear_combination hs
        simp only [S, T]
        rw [hc]
        simp only [map_neg, map_add, map_mul, map_pow]
        ring
      have hf : f₂ = (Polynomial.X - C (v i)) * (N' + U * D') := by
        simp only [f₂, Num, Den, N', D']
        rw [← mul_prod_erase s _ hi, ← mul_prod_erase s _ hi, (P.conj_eq_self_iff hu).2 hs]
        ring
      rw [hS, mul_assoc, hf] at hP₂
      have h3 := congrArg (eval (v i)) (mul_left_cancel₀ (X_sub_C_ne_zero (v i)) hP₂)
      simp only [T, N', D', eval_add, eval_mul, eval_prod, eval_sub, eval_X, eval_C,
        hUe, hX.prod_erase_eq_of_loopDen hi hs] at h3
      have h4 : (2 : k) * P.scale (v i) ≠ 0 := mul_ne_zero h2 hu
      refine mul_left_cancel₀ h4 ?_
      simp only [scale] at h3 ⊢
      linear_combination -h3
    · have e2 : P.loopDen (v i) * P₂.eval (v i) = Num.eval (v i) := by
        rw [← hSe, ← eval_mul, ← hP₂]; simp [f₂, hD]
      rw [P.sub_conj hu] at hN
      rw [P.gain_of_simple hsi, prod_div_distrib, mul_assoc, div_mul_cancel₀ _ hden, eval_add]
      refine mul_left_cancel₀ (mul_ne_zero hu hs) ?_
      rw [hN] at e1 e2
      field_simp at e1 e2 ⊢
      linear_combination e1 + P.scale (v i) * e2
  · -- at a twin point the common factor leaves a simple pole
    have hns : ¬IsSimple s v i := fun h => hji (h j hj hvj)
    have hu := ht.scale_ne_zero
    set x := v i with hx
    let F := s.filter fun l => v l ≠ x
    have hcompl : s.filter (fun l => ¬v l ≠ x) = {i, j} := by
      ext l
      simp only [mem_filter, not_not, mem_insert, mem_singleton]
      refine ⟨fun h => hl l h.1 h.2, ?_⟩
      rintro (rfl | rfl)
      exacts [⟨hi, rfl⟩, ⟨hj, hvj⟩]
    have split : ∀ {M : Type u} [CommMonoid M] (f : k → M),
        ∏ l ∈ s, f (v l) = f x * f x * ∏ l ∈ F, f (v l) := fun f => by
      rw [← prod_filter_mul_prod_filter_not s (fun l => v l ≠ x), hcompl, prod_pair hji.symm,
        hvj, mul_comm]
    let N' : k[X] := ∏ l ∈ F, (Polynomial.X - C (P.conj (v l)))
    let D' : k[X] := ∏ l ∈ F, (Polynomial.X - C (v l))
    let L : k[X] := C ((P.r : k) * P.eta) * (Polynomial.X + C x) + C (2 * (P.r : k) + P.eta)
    have hnum : C (P.r : k) * S + U = (Polynomial.X - C x) * L := by
      have hc : (P.r : k)⁻¹ * (P.d - 1) =
          -(P.eta * x ^ 2 + 2 * x) - (P.r : k)⁻¹ * (1 + P.eta * x) := by
        have := ht.loopDen_eq
        simp only [loopDen, scale] at this
        linear_combination this
      have hr : C (P.r : k) * C (P.r : k)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ P.r.ne_zero, map_one]
      simp only [S, U, L]
      rw [hc]
      simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_one]
      linear_combination (-(1 + C P.eta * C x)) * hr
    have hW : U * S * (P₁ + P₂) = (C (P.r : k) * S + U) *
        ((Polynomial.X - C (P.conj x)) ^ 2 * N') -
        (C (P.r : k)⁻¹ * S - U * U) * ((Polynomial.X - C x) ^ 2 * D') := by
      have eN : Num = (Polynomial.X - C (P.conj x)) ^ 2 * N' := by
        simp only [Num, N', sq]
        exact split fun y => Polynomial.X - C (P.conj y)
      have eD : Den = (Polynomial.X - C x) ^ 2 * D' := by
        simp only [Den, D', sq]
        exact split fun y => Polynomial.X - C y
      rw [mul_add, mul_right_comm U S P₁, mul_assoc U S P₂, ← hP₁, ← hP₂]
      simp only [f₁, f₂, eN, eD]
      ring
    rw [hnum] at hW
    have hroot : (P₁ + P₂).IsRoot x := by
      have := congrArg (eval x) hW
      simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, hUe, hSe, sub_self, zero_mul,
        zero_pow two_ne_zero, mul_zero, mul_eq_zero] at this
      exact this.resolve_left (by simp [hu, ht.loopDen_ne_zero])
    have hd : (P₁ + P₂).natDegree ≤ 2 * m - 1 + 1 :=
      (natDegree_add_le_of_degree_le hP₁d hP₂d).trans (by omega)
    obtain ⟨g, hg, hgd, -⟩ := exists_eq_linear_mul hroot hd
    refine ⟨g, hg, hgd, ?_⟩
    have h3 : U * S * g = L * ((Polynomial.X - C (P.conj x)) ^ 2 * N') -
        (C (P.r : k)⁻¹ * S - U * U) * ((Polynomial.X - C x) * D') := by
      refine mul_left_cancel₀ (X_sub_C_ne_zero x) ?_
      rw [hg] at hW
      linear_combination hW
    have h4 := congrArg (eval x) h3
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, hUe, hSe, sub_self,
      zero_mul, mul_zero, sub_zero, L, N', eval_prod, ht.sub_conj_eq, ht.loopDen_eq] at h4
    have hden : ∏ l ∈ F, (x - v l) ≠ 0 :=
      prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 (mem_filter.1 hl).2.symm
    rw [P.gain_of_not_simple hns, prod_div_distrib, ← hx, mul_assoc, mul_assoc,
      div_mul_cancel₀ _ hden]
    have hlin : (P.r : k) * P.eta * (x + x) + (2 * P.r + P.eta) =
        (P.r : k) * P.scale x + ((P.r : k) * P.scale x)⁻¹ := by
      have e := ht.scale_sub_inv
      generalize ((P.r : k) * P.scale x)⁻¹ = z at e ⊢
      simp only [scale] at e ⊢
      linear_combination e
    rw [hlin] at h4
    generalize ((P.r : k) * P.scale x + ((P.r : k) * P.scale x)⁻¹) = L₀ at h4 ⊢
    have := P.r.ne_zero
    field_simp at h4 ⊢
    linear_combination -h4

/-- The gains as an interpolation. -/
theorem eq_sum (h2 : (2 : k) ≠ 0) (hsep : P.IsSeparated s v) :
    ∃ W : k[X], W.natDegree ≤ 2 * m ∧ W.coeff (2 * m) = P.d ∧
      (∀ u, P.scale u * P.loopDen u * W.eval u =
        ((P.r : k) * P.loopDen u + P.scale u) * ∏ i ∈ s, (u - P.conj (v i)) -
          ((P.r : k)⁻¹ * P.loopDen u - P.scale u ^ 2) * ∏ i ∈ s, (u - v i)) ∧
      W = ∑ i ∈ s, C (P.gain s v i) *
        ∏ j ∈ (by classical exact s.erase i), (Polynomial.X - C (v j)) := by
  classical
  obtain ⟨W, hd, hc, hev, hW, hT⟩ := hX.exists_poly h2
  refine ⟨W, hd, hc, hev, ?_⟩
  set Z := W - ∑ i ∈ s, C (P.gain s v i) * ∏ j ∈ s.erase i, (Polynomial.X - C (v j)) with hZ
  have hZd : Z.natDegree ≤ 2 * m := by
    refine (natDegree_sub_le _ _).trans (max_le hd (natDegree_sum_le_of_forall_le _ _ ?_))
    intro i hi
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem hi, hX.card]
    omega
  suffices hdiv : (∏ j ∈ s, (Polynomial.X - C (v j))) ∣ Z by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_natDegree_lt hdiv ?_)
    rw [natDegree_finsetProd_X_sub_C_eq_card, hX.card]
    exact Nat.lt_succ_of_le hZd
  rw [← prod_fiberwise_of_maps_to fun i hi => mem_image_of_mem v hi]
  refine Finset.prod_dvd_of_coprime (fun x hx y hy hxy => ?_) fun x hx => ?_
  · refine IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j hj => ?_
    rw [(mem_filter.1 hi).2, (mem_filter.1 hj).2]
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hxy).isUnit
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  have he : ∀ l ∈ s, l ≠ i → (∏ j ∈ s.erase l, (v i - v j)) = 0 := fun l _ hli =>
    prod_eq_zero (mem_erase.2 ⟨hli.symm, hi⟩) (sub_self _)
  by_cases hsi : IsSimple s v i
  · rw [show s.filter (fun l => v l = v i) = {i} by
      ext l
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => hsi l h.1 h.2, by rintro rfl; exact ⟨hi, rfl⟩⟩, prod_singleton,
      dvd_iff_isRoot, IsRoot, hZ, eval_sub, eval_finsetSum, sub_eq_zero, hW i hi hsi,
      sum_eq_single_of_mem i hi fun l hl hli => by simp [eval_prod, he l hl hli]]
    simp [eval_prod]
  obtain ⟨ht, j, hj, hji, hvj, hl⟩ := IsSeparated.eq_twin P hsep hi hsi
  obtain ⟨g, hg, -, hge⟩ := hT i hi j hj hji hvj ht hl
  rw [show s.filter (fun l => v l = v i) = {i, j} by
    ext l
    simp only [mem_filter, mem_insert, mem_singleton]
    refine ⟨fun h => hl l h.1 h.2, ?_⟩
    rintro (rfl | rfl)
    exacts [⟨hi, rfl⟩, ⟨hj, hvj⟩], prod_pair hji.symm, hvj]
  have hsum : ∀ l ∈ s, ∃ G : k[X],
      C (P.gain s v l) * ∏ n ∈ s.erase l, (Polynomial.X - C (v n)) = (Polynomial.X - C (v i)) * G ∧
        G.eval (v i) = if v l = v i then
          P.gain s v i * ∏ n ∈ s with v n ≠ v i, (v i - v n) else 0 := fun l hls => by
    -- the other member of the pair
    obtain ⟨n, hn, hvn, hnl⟩ : ∃ n ∈ s, v n = v i ∧ n ≠ l := by
      rcases eq_or_ne l i with rfl | h
      exacts [⟨j, hj, hvj, hji⟩, ⟨i, hi, rfl, h.symm⟩]
    refine ⟨C (P.gain s v l) * ∏ a ∈ (s.erase l).erase n, (Polynomial.X - C (v a)), ?_, ?_⟩
    · rw [← mul_prod_erase _ _ (mem_erase.2 ⟨hnl, hn⟩), hvn]; ring
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    split_ifs with h
    · have hgl : P.gain s v l = P.gain s v i := by
        have hsl : ¬IsSimple s v l := fun e => hsi fun a ha ea =>
          (e a ha (ea.trans h.symm)).trans (e i hi h.symm).symm
        rw [P.gain_of_not_simple hsl, P.gain_of_not_simple hsi, h]
      rw [hgl]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext a
      simp only [mem_erase, mem_filter]
      constructor
      · rintro ⟨h1, h2, ha⟩
        refine ⟨ha, fun e => ?_⟩
        rcases hl a ha e with rfl | rfl <;> rcases hl l hls h with rfl | rfl <;>
          rcases hl n hn hvn with rfl | rfl <;> simp_all
      · rintro ⟨ha, hne⟩
        exact ⟨fun e => hne (e ▸ hvn), fun e => hne (e ▸ h), ha⟩
    · rw [prod_eq_zero (i := if n = i then j else i) ?_ ?_, mul_zero]
      · split_ifs with e
        · exact mem_erase.2 ⟨e ▸ hji, mem_erase.2 ⟨fun e' => h (e' ▸ hvj), hj⟩⟩
        · exact mem_erase.2 ⟨Ne.symm e, mem_erase.2 ⟨fun e' => h (e' ▸ rfl), hi⟩⟩
      · split_ifs <;> simp [hvj]
  choose! G hG hGe using hsum
  have hd' : Z = (Polynomial.X - C (v i)) * (g - ∑ l ∈ s, G l) := by
    rw [hZ, hg, sum_congr rfl hG, ← mul_sum, mul_sub]
  rw [hd']
  refine mul_dvd_mul_left _ (dvd_iff_isRoot.2 ?_)
  rw [IsRoot, eval_sub, eval_finsetSum, sum_congr rfl hGe, ← sum_filter, hge, sum_const,
    show (s.filter fun l => v l = v i) = {i, j} by
      ext l
      simp only [mem_filter, mem_insert, mem_singleton]
      refine ⟨fun h => hl l h.1 h.2, ?_⟩
      rintro (rfl | rfl)
      exacts [⟨hi, rfl⟩, ⟨hj, hvj⟩], card_pair hji.symm, two_nsmul]
  ring

/-- **The partial fraction decomposition.** -/
theorem gen_eq (h2 : (2 : k) ≠ 0) (hsep : P.IsSeparated s v) {u : k}
    (hu : ∀ i ∈ s, u ≠ v i) (hU : P.scale u ≠ 0) (hS : P.loopDen u ≠ 0) :
    (∑ i ∈ s, P.gain s v i / (u - v i)) + P.shift u =
      ((P.r : k) / P.scale u + 1 / P.loopDen u) * P.ratio s v u := by
  classical
  obtain ⟨W, -, -, hev, hW⟩ := hX.eq_sum h2 hsep
  have hne : ∀ i ∈ s, u - v i ≠ 0 := fun i hi => sub_ne_zero.2 (hu i hi)
  have hden : ∏ i ∈ s, (u - v i) ≠ 0 := prod_ne_zero_iff.2 hne
  have hsum : (∑ i ∈ s, P.gain s v i / (u - v i)) = W.eval u / ∏ i ∈ s, (u - v i) := by
    rw [hW, eval_finsetSum, div_eq_mul_inv _ (∏ i ∈ s, (u - v i)), Finset.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← div_eq_mul_inv, eval_mul, eval_C, eval_prod, ← mul_prod_erase s _ hi]
    simp only [eval_sub, eval_X, eval_C]
    rw [mul_comm (u - v i), div_eq_div_iff (hne i hi)
      (mul_ne_zero (prod_ne_zero_iff.2 fun j hj => hne j (mem_of_mem_erase hj)) (hne i hi))]
    ring
  rw [hsum, ratio, prod_div_distrib, P.shift_eq]
  have := hev u
  generalize (P.r : k)⁻¹ = ri at this ⊢
  field_simp
  linear_combination this

/-- **The gains add up to the loop value.** -/
theorem sum_gain (h2 : (2 : k) ≠ 0) (hsep : P.IsSeparated s v) :
    ∑ i ∈ s, P.gain s v i = P.d := by
  classical
  obtain ⟨W, -, hc, -, hW⟩ := hX.eq_sum h2 hsep
  rw [← hc, hW, finsetSum_coeff]
  refine (sum_congr rfl fun i hi => ?_).symm
  have hdeg : (∏ j ∈ s.erase i, (Polynomial.X - C (v j))).natDegree = 2 * m := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem hi, hX.card]; omega
  rw [coeff_C_mul, ← hdeg,
    (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (v j)).coeff_natDegree, mul_one]

end IsBalanced

/-- The product over the other nodes at a simple node and at its conjugate. -/
theorem prod_erase_mul_prod_erase [DecidableEq ι] {s : Finset ι} {v : ι → k} {m : ℕ} {i : ι}
    (hX : P.IsBalanced s v m) (hi : i ∈ s) :
    (∏ l ∈ s.erase i, (v i - P.conj (v l))) *
        (∏ l ∈ s.erase i, (P.conj (v i) - P.conj (v l))) =
      P.scale (v i) ^ 2 * ((∏ l ∈ s.erase i, (v i - v l)) *
        ∏ l ∈ s.erase i, (P.conj (v i) - v l)) := by
  have hu := hX.scale_ne i hi
  have hu' := P.scale_conj_ne_zero hu
  have hXs : ∀ l ∈ s.erase i, P.scale (v l) ≠ 0 := fun l hl =>
    hX.scale_ne l (mem_of_mem_erase hl)
  have hc : (s.erase i).card = 2 * m := by rw [card_erase_of_mem hi, hX.card]; omega
  have e1 := P.prod_conj_sub hXs hu
  rw [hc, pow_mul (-1 : k), neg_one_sq, one_pow, one_mul] at e1
  have e2 := P.prod_conj_sub hXs hu'
  rw [hc, pow_mul (-1 : k), neg_one_sq, one_pow, one_mul, P.conj_conj hu] at e2
  have hp := mul_prod_erase s (fun l => P.scale (v l)) hi
  rw [hX.prod_scale] at hp
  have hr2 : ((((P.r : k)⁻¹) ^ 2) ^ m) ^ 2 ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero 2 (inv_ne_zero P.r.ne_zero)))
  refine mul_left_cancel₀ hr2 ?_
  have e3 : (P.scale (v i) * P.scale (P.conj (v i))) ^ (2 * m) =
      ((((P.r : k)⁻¹) ^ 2) ^ m) ^ 2 := by
    rw [P.scale_conj hu, mul_div_cancel₀ _ hu]; ring
  have e4 := congrArg₂ (· * ·) e1 e2
  rw [← hp]
  calc _ = P.scale (v i) ^ 2 *
        (((∏ l ∈ s.erase i, (v i - P.conj (v l))) * ∏ l ∈ s.erase i, P.scale (v l)) *
          ((∏ l ∈ s.erase i, (P.conj (v i) - P.conj (v l))) *
            ∏ l ∈ s.erase i, P.scale (v l))) := by ring
    _ = P.scale (v i) ^ 2 * ((∏ l ∈ s.erase i, (v i - v l)) *
          (∏ l ∈ s.erase i, (P.conj (v i) - v l)) *
          (P.scale (v i) * P.scale (P.conj (v i))) ^ (2 * m)) := by rw [← e4, mul_pow]; ring
    _ = _ := by rw [e3, ← hp]; ring

/-- The relation between the nodes at the two ends of a step with the eigenvalue `a`. -/
def StepRel (s : Finset ι) (v : ι → k) (t : Finset κ) (w : κ → k) (a : k) : Prop :=
  (∏ l ∈ t, (Polynomial.X - C (P.conj (w l)))) * (∏ l ∈ s, (Polynomial.X - C (v l))) *
      ((Polynomial.X - C (P.conj a)) ^ 2 * (Polynomial.X - C (P.right a)) *
        (Polynomial.X - C (P.below a))) =
    (∏ l ∈ t, (Polynomial.X - C (w l))) * (∏ l ∈ s, (Polynomial.X - C (P.conj (v l)))) *
      ((Polynomial.X - C a) ^ 2 * (Polynomial.X - C (P.right (P.conj a))) *
        (Polynomial.X - C (P.below (P.conj a))))

/-- **The gains at the two ends of a step are inverse to each other.** The nodes `w` arise from
`v` by the step with eigenvalue `v i`. -/
theorem gain_mul_gain {s : Finset ι} {v : ι → k} {t : Finset κ} {w : κ → k} {m n : ℕ}
    (hX : P.IsBalanced s v m) (hY : P.IsBalanced t w n) {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ t)
    (hsi : IsSimple s v i) (hsj : IsSimple t w j) (hw : w j = P.conj (v i))
    (hne : P.conj (v i) = v i ∨ (∀ l ∈ s, v l ≠ P.conj (v i)) ∧
      P.conj (v i) ≠ P.right (v i) ∧ P.conj (v i) ≠ P.below (v i))
    (hratio : P.StepRel s v t w (v i)) :
    P.gain s v i * P.gain t w j = 1 := by
  classical
  have hu := hX.scale_ne i hi
  set a := v i with ha
  have hu' := P.scale_conj_ne_zero hu
  by_cases hs : P.loopDen a = 0
  · have e := (P.conj_eq_self_iff hu).2 hs
    rw [hX.gain_eq_one hi hsi hs, hY.gain_eq_one hj hsj (by rw [hw, e]; exact hs), one_mul]
  have hne' : P.conj a ≠ a := fun e => hs ((P.conj_eq_self_iff hu).1 e)
  obtain ⟨hmem, hr, hb⟩ := hne.resolve_left hne'
  have hcc := P.conj_conj hu
  rw [StepRel, ← mul_prod_erase t _ hj, ← mul_prod_erase t _ hj, ← mul_prod_erase s _ hi,
    ← mul_prod_erase s _ hi, hw, hcc, ← ha] at hratio
  have hnz : (Polynomial.X - C a) ^ 2 * (Polynomial.X - C (P.conj a)) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (X_sub_C_ne_zero _)) (pow_ne_zero 2 (X_sub_C_ne_zero _))
  have h0 : ((∏ l ∈ t.erase j, (Polynomial.X - C (P.conj (w l)))) *
      ∏ l ∈ s.erase i, (Polynomial.X - C (v l))) *
        ((Polynomial.X - C (P.right a)) * (Polynomial.X - C (P.below a))) =
      ((∏ l ∈ t.erase j, (Polynomial.X - C (w l))) *
      ∏ l ∈ s.erase i, (Polynomial.X - C (P.conj (v l)))) *
        ((Polynomial.X - C (P.right (P.conj a))) * (Polynomial.X - C (P.below (P.conj a)))) := by
    refine mul_left_cancel₀ hnz ?_
    linear_combination hratio
  have h1 := congrArg (eval (P.conj a)) h0
  simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C] at h1
  -- the product over the nodes at a point and at its conjugate
  have hden : ∏ l ∈ s.erase i, (a - v l) ≠ 0 := hsi.sub_ne_zero
  have hdenX : ∏ l ∈ s.erase i, (P.conj a - v l) ≠ 0 :=
    prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 (hmem l (mem_of_mem_erase hl)).symm
  have hdenY : ∏ l ∈ t.erase j, (P.conj a - w l) ≠ 0 := hw ▸ hsj.sub_ne_zero
  have hq := P.prod_erase_mul_prod_erase hX hi
  rw [← ha] at hq
  have hrd : P.conj a - P.right a ≠ 0 := sub_ne_zero.2 hr
  have hbd : P.conj a - P.below a ≠ 0 := sub_ne_zero.2 hb
  rw [P.gain_of_simple hsi, P.gain_of_simple hsj, hw, prod_div_distrib, prod_div_distrib, ← ha]
  have h1' : (∏ l ∈ t.erase j, (P.conj a - P.conj (w l))) /
      ∏ l ∈ t.erase j, (P.conj a - w l) =
      (∏ l ∈ s.erase i, (P.conj a - P.conj (v l))) / (∏ l ∈ s.erase i, (P.conj a - v l)) *
        ((P.conj a - P.right (P.conj a)) * (P.conj a - P.below (P.conj a)) /
          ((P.conj a - P.right a) * (P.conj a - P.below a))) := by
    rw [div_mul_div_comm, div_eq_div_iff hdenY (mul_ne_zero hdenX (mul_ne_zero hrd hbd))]
    linear_combination h1
  rw [h1']
  generalize (∏ l ∈ s.erase i, (a - P.conj (v l))) = A at hq ⊢
  generalize (∏ l ∈ s.erase i, (P.conj a - P.conj (v l))) = A' at hq ⊢
  generalize (∏ l ∈ s.erase i, (a - v l)) = B at hq hden ⊢
  generalize (∏ l ∈ s.erase i, (P.conj a - v l)) = B' at hq hdenX ⊢
  have hbase : ((P.r : k) * P.loopDen a + P.scale a) *
      ((P.r : k) * P.loopDen (P.conj a) + P.scale (P.conj a)) *
      ((P.conj a - P.right (P.conj a)) * (P.conj a - P.below (P.conj a))) =
      P.scale (P.conj a) ^ 2 * ((P.conj a - P.right a) * (P.conj a - P.below a)) := by
    set a' := P.conj a with ha'def
    have c1 : (a - a') * P.scale a = P.loopDen a := by
      rw [ha'def, P.sub_conj hu, div_mul_cancel₀ _ hu]
    have c2 : (a' - a) * P.scale a' = P.loopDen a' := by
      have := P.sub_conj hu'
      rw [hcc] at this
      rw [this, div_mul_cancel₀ _ hu']
    have c3 : P.scale a * P.scale a' = ((P.r : k)⁻¹) ^ 2 := by
      rw [ha'def, P.scale_conj hu, mul_div_cancel₀ _ hu]
    have hqi := mul_inv_cancel₀ P.q.ne_zero
    have hri := mul_inv_cancel₀ P.r.ne_zero
    have c4 : (a' - P.right a') * (a' - P.below a') = -P.scale a' ^ 2 := by
      simp only [right, below, scale, eta]
      field_simp
      ring
    have c5 : (a' - P.right a) * (a' - P.below a) =
        (a' - a) ^ 2 - P.scale a * P.scale a' := by
      simp only [right, below, scale, eta]
      field_simp
      ring
    rw [c4, c5, ← c1, ← c2]
    linear_combination (-P.scale a' ^ 2) *
      ((a - a') * (a' - a) * (P.r : k) ^ 2 * c3 +
        (a - a') * (a' - a) * ((P.r : k) * (P.r : k)⁻¹ + 1) * hri)
  generalize (P.conj a - P.right (P.conj a)) * (P.conj a - P.below (P.conj a)) = G at hbase ⊢
  have hrb := mul_ne_zero hrd hbd
  generalize (P.conj a - P.right a) * (P.conj a - P.below a) = H at hbase hrb ⊢
  field_simp
  linear_combination A * A' * hbase + P.scale (P.conj a) ^ 2 * H * hq

/-- The gains at the two ends of a step at a right twin point are inverse to each other. -/
theorem gain_mul_gain_rightTwin {s : Finset ι} {v : ι → k} {t : Finset κ} {w : κ → k} {m : ℕ}
    (hY : P.IsBalanced t w m) (h2 : (2 : k) ≠ 0) {i i' : ι} {j : κ} (hi : i ∈ s) (hi' : i' ∈ s)
    (hj : j ∈ t) (hii : i' ≠ i) (hvi : v i' = v i) (hl : ∀ l ∈ s, v l = v i → l = i ∨ l = i')
    (ht : P.IsRightTwin (v i)) (hsj : IsSimple t w j) (hw : w j = P.conj (v i))
    (hmem : ∀ l ∈ t, w l ≠ v i)
    (hratio : P.StepRel s v t w (v i) ∨ P.StepRel t w s v (w j)) :
    P.gain s v i * P.gain t w j = 1 := by
  classical
  have hns : ¬IsSimple s v i := fun h => hii (h i' hi' hvi)
  set x := v i with hx
  set A := P.right x with hA
  have hAc : P.conj x = A := ht.conj_eq
  have hu := ht.scale_ne_zero
  have hcA : P.conj A = x := by rw [← hAc, P.conj_conj hu]
  have hAb : P.below A = x := P.below_right x
  set z := P.right A with hz
  set b := P.below x with hb
  let F := s.filter fun l => v l ≠ x
  have hcompl : s.filter (fun l => ¬v l ≠ x) = {i, i'} := by
    ext l
    simp only [mem_filter, not_not, mem_insert, mem_singleton]
    refine ⟨fun h => hl l h.1 h.2, ?_⟩
    rintro (rfl | rfl)
    exacts [⟨hi, rfl⟩, ⟨hi', hvi⟩]
  have split : ∀ f : k → k[X], ∏ l ∈ s, f (v l) = f x * f x * ∏ l ∈ F, f (v l) := fun f => by
    rw [← prod_filter_mul_prod_filter_not s (fun l => v l ≠ x), hcompl, prod_pair hii.symm,
      hvi, mul_comm]
  have h0 : (∏ l ∈ t.erase j, (Polynomial.X - C (P.conj (w l)))) *
      (∏ l ∈ F, (Polynomial.X - C (v l))) * (Polynomial.X - C b) =
      (∏ l ∈ t.erase j, (Polynomial.X - C (w l))) *
        (∏ l ∈ F, (Polynomial.X - C (P.conj (v l)))) * (Polynomial.X - C z) := by
    rw [hAc] at hw
    rcases hratio with h | h <;>
    · rw [StepRel, split fun y => Polynomial.X - C y, split fun y => Polynomial.X - C (P.conj y),
        ← mul_prod_erase t _ hj, ← mul_prod_erase t _ hj] at h
      simp only [hw, hcA, hAc, hAb, ← hA, ← hz, ← hb] at h
      refine mul_left_cancel₀ (a := (Polynomial.X - C x) ^ 3 * (Polynomial.X - C A) ^ 3)
        (mul_ne_zero (pow_ne_zero 3 (X_sub_C_ne_zero _)) (pow_ne_zero 3 (X_sub_C_ne_zero _))) ?_
      first
        | linear_combination h
        | linear_combination -h
  have h1 := congrArg (eval x) h0
  simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C] at h1
  have hden : ∏ l ∈ F, (x - v l) ≠ 0 :=
    prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 (mem_filter.1 hl).2.symm
  have hdenY : ∏ l ∈ t.erase j, (x - w l) ≠ 0 :=
    prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 (hmem l (mem_of_mem_erase hl)).symm
  have hdenA : ∏ l ∈ t.erase j, (A - w l) ≠ 0 := by
    have := hsj.sub_ne_zero
    rwa [hw, hAc] at this
  have hq := P.prod_erase_mul_prod_erase hY hj
  rw [hw, hAc, hcA] at hq
  have hsA : P.scale A = (P.q : k) / P.r := by
    rw [hA, P.scale_right, ht.scale_eq]
    have := P.q.ne_zero
    field_simp
  have hnum : (P.r : k) * P.loopDen A + P.scale A = 2 * P.scale A := by
    have e := P.sub_conj (a := A) (by rw [← hAc]; exact P.scale_conj_ne_zero hu)
    rw [hcA, ← hAc, ← neg_sub, ht.sub_conj_eq, neg_neg, hAc] at e
    have := mul_inv_cancel₀ P.r.ne_zero
    rw [eq_div_iff (by rw [← hAc]; exact P.scale_conj_ne_zero hu)] at e
    linear_combination (-(P.r : k)) * e + P.scale A * this
  have hxb : x - b = P.q * P.scale b := by
    have := P.right_sub b
    rwa [hb, P.right_below] at this
  have hzx : z - x = (P.r : k)⁻¹ + P.q * P.scale A := by
    rw [← P.right_sub A, ← hz]
    have := ht.sub_conj_eq
    rw [hAc] at this
    linear_combination -this
  have hzne : x - z ≠ 0 := sub_ne_zero.2 fun e => ht.right_right_ne e.symm
  have h1' : (∏ l ∈ F, (x - P.conj (v l))) / ∏ l ∈ F, (x - v l) =
      (∏ l ∈ t.erase j, (x - P.conj (w l))) / (∏ l ∈ t.erase j, (x - w l)) *
        ((x - b) / (x - z)) := by
    rw [div_mul_div_comm, div_eq_div_iff hden (mul_ne_zero hdenY hzne)]
    linear_combination -h1
  have hconst : -((P.r : k) * P.scale x + ((P.r : k) * P.scale x)⁻¹) /
      (2 * P.r * P.scale x ^ 2) = -((P.q : k) + (P.q : k)⁻¹) * P.r * (P.q : k) ^ 2 / 2 := by
    have := P.q.ne_zero
    have := P.r.ne_zero
    rw [ht.scale_eq]
    field_simp
    ring
  rw [P.gain_of_not_simple hns, P.gain_of_simple hsj, hw, hAc, hnum, prod_div_distrib,
    prod_div_distrib, ← hx, hconst, h1']
  generalize (∏ l ∈ t.erase j, (A - P.conj (w l))) = R at hq ⊢
  generalize (∏ l ∈ t.erase j, (x - P.conj (w l))) = R' at hq ⊢
  generalize (∏ l ∈ t.erase j, (A - w l)) = D at hq hdenA ⊢
  generalize (∏ l ∈ t.erase j, (x - w l)) = D' at hq hdenY ⊢
  have hsA0 : P.scale A ≠ 0 := by rw [← hAc]; exact P.scale_conj_ne_zero hu
  have hsb : P.scale b = ((P.q : k) ^ 2)⁻¹ * P.scale x := P.scale_below x
  rw [hsb, ht.scale_eq] at hxb
  rw [show x - z = -(z - x) by ring, hzx, hxb, hsA]
  rw [hsA] at hq hsA0
  have hzne' : (P.r : k)⁻¹ + P.q * (P.q / P.r) ≠ 0 := by
    rw [← hsA, ← hzx]
    exact sub_ne_zero.2 ht.right_right_ne
  have := P.q.ne_zero
  have := P.r.ne_zero
  have hc : 1 + (P.q : k) ^ 2 ≠ 0 := fun e => hzne' (by
    rw [show (P.q : k) * (P.q / P.r) = (P.q : k) ^ 2 * (P.r : k)⁻¹ by ring]
    linear_combination (P.r : k)⁻¹ * e)
  field_simp at hq ⊢
  linear_combination (1 + (P.q : k) ^ 2) * hq

/-- Transposing the parameters does not change gains. -/
theorem transpose_gain (s : Finset ι) (v : ι → k) (i : ι) :
    P.transpose.gain s v i = P.gain s v i := by
  simp [gain, transpose_conj]

/-- The step relation passes to the transposed parameters. -/
theorem StepRel.transpose {s : Finset ι} {v : ι → k} {t : Finset κ} {w : κ → k} {a : k}
    (h : P.StepRel s v t w a) : P.transpose.StepRel s v t w a := by
  simp only [StepRel, transpose_conj, transpose_right, transpose_below] at h ⊢
  linear_combination h

/-- A balanced family stays balanced for the transposed parameters. -/
theorem IsBalanced.transpose {s : Finset ι} {v : ι → k} {m : ℕ} (h : P.IsBalanced s v m) :
    P.transpose.IsBalanced s v m :=
  ⟨by simpa using h.scale_ne, h.card, by simpa using h.prod_scale, by simpa using h.sum⟩

/-- **The gains at the two ends of a step at a twin point are inverse to each other.** The step
starts at the twin point `v i`, or ends at it when the relation is read backwards. -/
theorem gain_mul_gain_twin {s : Finset ι} {v : ι → k} {t : Finset κ} {w : κ → k} {m : ℕ}
    (hY : P.IsBalanced t w m) (h2 : (2 : k) ≠ 0) {i i' : ι} {j : κ} (hi : i ∈ s) (hi' : i' ∈ s)
    (hj : j ∈ t) (hii : i' ≠ i) (hvi : v i' = v i) (hl : ∀ l ∈ s, v l = v i → l = i ∨ l = i')
    (ht : P.IsTwin (v i)) (hsj : IsSimple t w j) (hw : w j = P.conj (v i))
    (hmem : ∀ l ∈ t, w l ≠ v i)
    (hratio : P.StepRel s v t w (v i) ∨ P.StepRel t w s v (w j)) :
    P.gain s v i * P.gain t w j = 1 := by
  rcases ht with ht | ht
  · exact P.gain_mul_gain_rightTwin hY h2 hi hi' hj hii hvi hl ht hsj hw hmem hratio
  · have := P.transpose.gain_mul_gain_rightTwin (hY.transpose P) h2 hi hi' hj hii hvi hl ht hsj
      (by rwa [transpose_conj]) hmem (hratio.imp (·.transpose P) (·.transpose P))
    simpa only [transpose_gain] using this

end Param

end TubaWenzl
