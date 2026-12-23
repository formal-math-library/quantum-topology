/-
The derivative of a connected vertex as a series in the coupling.
-/
import Canon.Lemmas.GromovWitten.AnyLift.Dilaton
import Canon.Lemmas.GromovWitten.AnyLift.FlowTerms
import Canon.Lemmas.GromovWitten.AnyLift.MumfordLegs

/-!
# The flow of a connected vertex

The numbers of the vertices of all genera with given flags and marked points form a series in the
coupling.  Mumford's formula for the derivative of each number in the weights, with the dilaton
equation for the powers of the weights, is the flow of this series.  Up to a given power of the
coupling finitely many Chern characters count.

## Main results

* `GromovWitten.AnyLift.vertexFlow_eq`: the terms of the flow in each genus.
* `GromovWitten.AnyLift.coeff_coeffDerivation_markedSeries`: **the flow of a connected vertex.**
-/

noncomputable section

open Finset GraphSum SplitProduct HahnSeries TopologicalVertex.HodgeSide
  TopologicalVertex.Continuation

namespace GromovWitten.AnyLift

section Field

variable {K : Type*} [Field K]

/-- The series over the genus as a homomorphism. -/
private def genusHom : (ℕ → K) →+ LaurentSeries K :=
  .mk' genusSeries genusSeries_add

private theorem genusHom_apply (f : ℕ → K) : genusHom f = genusSeries f := rfl

/-- A coefficient of the series depends on the number of one genus. -/
theorem coeff_genusSeries_congr {f f' : ℕ → K} {j : ℤ} (h : ∀ g : ℕ, 2 * (g : ℤ) = j → f g = f' g) :
    (genusSeries f).coeff j = (genusSeries f').coeff j := by
  obtain hj | hj := lt_or_ge j 0
  · rw [genusSeries, genusSeries, coeff_toLaurent_of_neg _ hj, coeff_toLaurent_of_neg _ hj]
  · lift j to ℕ using hj
    rw [genusSeries, genusSeries, ofPowerSeries_apply_coeff, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with he
    · rw [h (j / 2) (by exact_mod_cast Nat.two_mul_div_two_of_even he)]
    · rfl

/-- The series of a sum over a multiset. -/
theorem genusSeries_multisetSum {A : Type*} (M : Multiset A) (f : A → ℕ → K) :
    genusSeries (fun g => (M.map fun y => f y g).sum) = (M.map fun y => genusSeries (f y)).sum := by
  have h : (fun g => (M.map fun y => f y g).sum) = (M.map f).sum := funext fun g => by
    rw [Pi.multiset_sum_apply, Multiset.map_map]
    rfl
  rw [h, ← genusHom_apply, map_multiset_sum, Multiset.map_map]
  rfl

/-- The series of a difference. -/
theorem genusSeries_sub (f f' : ℕ → K) :
    genusSeries (fun g => f g - f' g) = genusSeries f - genusSeries f' :=
  map_sub genusHom f f'

/-- The series of a finite sum. -/
theorem genusSeries_finsetSum {A : Type*} (s : Finset A) (f : A → ℕ → K) :
    genusSeries (fun g => ∑ y ∈ s, f y g) = ∑ y ∈ s, genusSeries (f y) :=
  genusSeries_multisetSum s.val f

end Field

variable {K : Type*} [Field K] [Algebra ℚ K] {w : Fin 3 → K} {M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)}

/-- The series of a connected vertex. -/
theorem markedSeries_eq (hM : M ≠ 0) :
    markedSeries w M = single ((M.card : ℤ) - 2) 1 * genusSeries fun g => labelNumber w g M :=
  if_neg hM

/-- One flag or marked point more, with one power of the coupling less. -/
theorem single_mul_markedSeries_cons (c : K) (x : (Fin 3 × ℕ) ⊕ ℕ) :
    single (-1) c * markedSeries w (x ::ₘ M) =
      single ((M.card : ℤ) - 2) 1 * (C c * genusSeries fun g => labelNumber w g (x ::ₘ M)) := by
  rw [markedSeries_eq Multiset.cons_ne_zero, ← mul_assoc, ← mul_assoc, single_mul_single, C_apply,
    single_mul_single, mul_one, one_mul, Multiset.card_cons,
    show -1 + (((M.card + 1 : ℕ) : ℤ) - 2) = (M.card : ℤ) - 2 + 0 by push_cast; ring]

/-- The product of two vertices. -/
theorem splitMul_markedSeries (a b : ℕ) :
    splitMul (fun S => markedSeries w (.inr a ::ₘ S)) (fun S => markedSeries w (.inr b ::ₘ S)) M =
      -(single ((M.card : ℤ) - 2) 1 * genusSeries fun g => ∑ g' ∈ range (g + 1),
        splitMul (fun S => labelNumber w g' (.inr a ::ₘ S))
          (fun S => labelNumber w (g - g') (.inr b ::ₘ S)) M) := by
  have hf (g : ℕ) : ∑ g' ∈ range (g + 1), splitMul (fun S => labelNumber w g' (.inr a ::ₘ S))
      (fun S => labelNumber w (g - g') (.inr b ::ₘ S)) M =
      (M.antidiagonal.map fun q => ∑ x ∈ antidiagonal g,
        labelNumber w x.1 (.inr a ::ₘ q.1) * labelNumber w x.2 (.inr b ::ₘ q.2)).sum :=
    (Multiset.sum_map_sum_map (range (g + 1)).val M.antidiagonal).trans
      (congrArg Multiset.sum (Multiset.map_congr rfl fun q _ =>
        (Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          labelNumber w i (.inr a ::ₘ q.1) * labelNumber w j (.inr b ::ₘ q.2)) g).symm))
  simp only [hf]
  rw [genusSeries_multisetSum M.antidiagonal fun q g => ∑ x ∈ antidiagonal g,
    labelNumber w x.1 (.inr a ::ₘ q.1) * labelNumber w x.2 (.inr b ::ₘ q.2),
    ← Multiset.sum_map_mul_left, ← Multiset.sum_map_neg, splitMul]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => ?_)
  rw [markedSeries_eq Multiset.cons_ne_zero, markedSeries_eq Multiset.cons_ne_zero,
    mul_mul_mul_comm, genusSeries_mul, single_mul_single, mul_one, mul_neg]
  have hc : (((.inr a ::ₘ q.1).card : ℕ) : ℤ) - 2 + (((.inr b ::ₘ q.2).card : ℕ) - 2) =
      (M.card : ℤ) - 2 := by
    rw [← Multiset.mem_antidiagonal.1 hq, Multiset.card_add, Multiset.card_cons,
      Multiset.card_cons]
    push_cast
    ring
  rw [hc]

/-- **One Chern character** inserted into a connected vertex. -/
theorem characterTerm_markedSeries (p : ℕ) :
    characterTerm w p (markedSeries w) (fun a b => markedSeries w (.inr a ::ₘ .inr b ::ₘ M) +
        splitMul (fun S => markedSeries w (.inr a ::ₘ S))
          (fun S => markedSeries w (.inr b ::ₘ S)) M) M =
      single ((M.card : ℤ) - 2) 1 * genusSeries fun g =>
        (∏ i, w i)⁻¹ * labelNumber w g (.inr (2 * p + 2) ::ₘ M) -
          (M.map fun y => raiseFactor w (2 * p + 1) y *
            labelNumber w g (raiseMark (2 * p + 1) y ::ₘ M.erase y)).sum +
          (2 * (∏ i, w i))⁻¹ * ∑ a ∈ range (2 * p + 1), (-1) ^ a *
            ((if 0 < g then labelNumber w (g - 1) (.inr a ::ₘ .inr (2 * p - a) ::ₘ M) else 0) +
              ∑ g' ∈ range (g + 1), splitMul (fun S => labelNumber w g' (.inr a ::ₘ S))
                (fun S => labelNumber w (g - g') (.inr (2 * p - a) ::ₘ S)) M) := by
  rw [genusSeries_add, genusSeries_sub, genusSeries_const_mul, genusSeries_const_mul,
    genusSeries_finsetSum, genusSeries_multisetSum M fun y g => raiseFactor w (2 * p + 1) y *
      labelNumber w g (raiseMark (2 * p + 1) y ::ₘ M.erase y), characterTerm]
  simp only [genusSeries_const_mul, genusSeries_add]
  have h2 : (M.map fun y => C (raiseFactor w (2 * p + 1) y) *
      markedSeries w (raiseMark (2 * p + 1) y ::ₘ M.erase y)).sum = single ((M.card : ℤ) - 2) 1 *
        (M.map fun y => C (raiseFactor w (2 * p + 1) y) *
          genusSeries fun g => labelNumber w g (raiseMark (2 * p + 1) y ::ₘ M.erase y)).sum := by
    rw [← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun y hy => ?_)
    rw [markedSeries_eq Multiset.cons_ne_zero, Multiset.card_cons, Multiset.card_erase_add_one hy,
      mul_left_comm]
  have h3 (a b : ℕ) : markedSeries w (.inr a ::ₘ .inr b ::ₘ M) +
        splitMul (fun S => markedSeries w (.inr a ::ₘ S))
          (fun S => markedSeries w (.inr b ::ₘ S)) M =
      -(single ((M.card : ℤ) - 2) 1 * (genusSeries (fun g =>
          if 0 < g then labelNumber w (g - 1) (.inr a ::ₘ .inr b ::ₘ M) else 0) +
        genusSeries fun g => ∑ g' ∈ range (g + 1),
          splitMul (fun S => labelNumber w g' (.inr a ::ₘ S))
            (fun S => labelNumber w (g - g') (.inr b ::ₘ S)) M)) := by
    rw [splitMul_markedSeries, markedSeries_eq Multiset.cons_ne_zero,
      genusSeries_succ fun g => labelNumber w g (.inr a ::ₘ .inr b ::ₘ M), mul_add, neg_add,
      neg_mul, mul_neg, neg_neg, ← mul_assoc, single_mul_single, mul_one, Multiset.card_cons,
      Multiset.card_cons]
    congr 4
    push_cast
    ring
  simp only [single_mul_markedSeries_cons, h2, h3, map_pow, map_neg, map_one, mul_neg,
    sum_neg_distrib, sub_neg_eq_add, mul_add (single _ (1 : K)), mul_sub,
    mul_left_comm (single _ (1 : K)), mul_sum]

/-- The dilaton equation for the numbers of the vertices. -/
theorem labelNumber_one_cons (hM : M ≠ 0) (g : ℕ) : labelNumber w g (.inr 1 ::ₘ M) =
    (∏ i, w i) * (2 * g - 2 + (M.card : ℕ)) * labelNumber w g M := by
  have hc := card_filterMap_getLeft?_add M
  rw [labelNumber_inr_cons, markedVertex_one_cons _ _ _ _ (hc ▸ Multiset.card_pos.2 hM), hc,
    labelNumber]

/-- **The terms of the flow of a connected vertex** in each genus. -/
theorem vertexFlow_eq (hw : ∀ i, w i ≠ 0) (D : Derivation ℚ K K) (N : ℕ) (hM : M ≠ 0) :
    vertexFlow D w N M = single ((M.card : ℤ) - 2) 1 * genusSeries fun g =>
      (g + M.card - 1) * (∑ i, D (w i) / w i) * labelNumber w g M +
        ∑ p ∈ range N, algebraMap ℚ K (bernoulli (2 * p + 2) / (2 * p + 2)) *
          (∑ i, D (w i) / w i ^ (2 * p + 2)) *
          ((∏ i, w i)⁻¹ * labelNumber w g (.inr (2 * p + 2) ::ₘ M) -
            (M.map fun y => raiseFactor w (2 * p + 1) y *
              labelNumber w g (raiseMark (2 * p + 1) y ::ₘ M.erase y)).sum +
            (2 * (∏ i, w i))⁻¹ * ∑ a ∈ range (2 * p + 1), (-1) ^ a *
              ((if 0 < g then labelNumber w (g - 1) (.inr a ::ₘ .inr (2 * p - a) ::ₘ M) else 0) +
                ∑ g' ∈ range (g + 1), splitMul (fun S => labelNumber w g' (.inr a ::ₘ S))
                  (fun S => labelNumber w (g - g') (.inr (2 * p - a) ::ₘ S)) M)) := by
  have h1 (g : ℕ) : ((g : K) + M.card - 1) * (∑ i, D (w i) / w i) * labelNumber w g M =
      (∑ i, D (w i) / w i) * ((2 * ∏ i, w i)⁻¹ * labelNumber w g (.inr 1 ::ₘ M) +
        (M.card : K) / 2 * labelNumber w g M) := by
    have hW := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => hw i
    have := charZero_of_injective_ringHom (algebraMap ℚ K).injective
    rw [labelNumber_one_cons hM, mul_inv, mul_assoc (∏ i, w i), mul_assoc 2⁻¹,
      inv_mul_cancel_left₀ hW]
    ring
  simp only [h1]
  rw [vertexFlow, flowTerms, genusSeries_add, genusSeries_finsetSum, genusSeries_const_mul,
    genusSeries_add, genusSeries_const_mul, genusSeries_const_mul, mul_add (single _ (1 : K)),
    add_comm, mul_sum]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun p _ => ?_)
  · rw [single_mul_markedSeries_cons, markedSeries_eq hM]
    ring
  · rw [characterTerm_markedSeries, genusSeries_const_mul, mul_left_comm]

/-- **The flow of a connected vertex**, up to a power of the coupling. -/
theorem coeff_coeffDerivation_markedSeries (hw : ∀ i, w i ≠ 0) (D : Derivation ℚ K K) (hM : M ≠ 0)
    (hD : ∀ y, .inl y ∈ M → D (flagParameter w y) = 0)
    (hz : ∀ y y', .inl y ∈ M → .inl y' ∈ M → flagParameter w y + flagParameter w y' ≠ 0)
    {N : ℕ} {n : ℤ} (hn : n + 2 ≤ N) :
    (coeffDerivation D (markedSeries w M)).coeff n = (vertexFlow D w N M).coeff n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + ((M.card : ℤ) - 2) := ⟨n - (M.card - 2), by ring⟩
  rw [vertexFlow_eq hw D N hM, coeff_coeffDerivation, markedSeries_eq hM, coeff_single_mul_add,
    coeff_single_mul_add, one_mul, one_mul, ← coeff_coeffDerivation, coeffDerivation_genusSeries]
  exact coeff_genusSeries_congr fun g hg => derivation_labelNumber hw D hM hD hz (by omega)

/-- The flow of a connected vertex whose flags lie on the first axis, the weight of this axis being
fixed. -/
theorem coeff_coeffDerivation_markedSeries_of_fst_eq_zero (hw : ∀ i, w i ≠ 0)
    {D : Derivation ℚ K K} (hD : D (w 0) = 0) (hM : M ≠ 0)
    (hy : ∀ y, .inl y ∈ M → y.1 = 0 ∧ 0 < y.2) {N : ℕ} {n : ℤ} (hn : n + 2 ≤ N) :
    (coeffDerivation D (markedSeries w M)).coeff n = (vertexFlow D w N M).coeff n := by
  have := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  refine coeff_coeffDerivation_markedSeries hw D hM (fun y h => ?_) (fun y y' h h' => ?_) hn
  · rw [flagParameter, (hy y h).1, div_eq_inv_mul, ← map_natCast (algebraMap ℚ K), ← map_inv₀,
      D.leibniz, D.map_algebraMap, hD, smul_zero, smul_zero, add_zero]
  · have h1 : (y.2 : K) ≠ 0 := Nat.cast_ne_zero.2 (hy y h).2.ne'
    have h2 : (y'.2 : K) ≠ 0 := Nat.cast_ne_zero.2 (hy y' h').2.ne'
    have h3 : (y'.2 : K) + y.2 ≠ 0 := by
      exact_mod_cast (Nat.add_pos_left (hy y' h').2 y.2).ne'
    rw [flagParameter, flagParameter, (hy y h).1, (hy y' h').1, div_add_div _ _ h1 h2,
      mul_comm _ (w 0), ← mul_add]
    exact div_ne_zero (mul_ne_zero (hw 0) h3) (mul_ne_zero h1 h2)

end GromovWitten.AnyLift
