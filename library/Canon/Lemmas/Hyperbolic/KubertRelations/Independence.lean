import Canon.Lemmas.Hyperbolic.KubertRelations.Generation
import Canon.Lemmas.Hyperbolic.KubertRelations.OddSeries
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Independence of the primitive symbols modulo the Kubert relations

Modulo `[q + 1] = [q]`, `[-q] = -[q]` and `[n q] = n ∑ [q + j / n]` the symbols `[j / N]` with
`0 < j < N / 2` prime to `N` are linearly independent over the rational numbers. A relation between
them is respected by the values of the series `∑ sin (2 π m x) / m ^ 2` at all multiples by units
modulo `N`, hence by their sums against the odd Dirichlet characters; as these are not zero, the
coefficients are orthogonal to all characters.

See more: Kubert, *The universal ordinary distribution*; Milnor, *On polylogarithms, Hurwitz zeta
functions, and the Kubert identities*.

## Main results

* `Hyperbolic.KubertRelations.sum_char_mul_sinZeta_ne_zero`
* `Hyperbolic.KubertRelations.linearIndependent_mkQ_single`: the primitive symbols are independent.
-/

open Finset HurwitzZeta

namespace Hyperbolic.KubertRelations

section Character

open ZMod

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- The values of the odd series against a character, at a multiple by a unit. -/
theorem sum_char_mul_sinZeta_mul_unit (w : (ZMod N)ˣ) :
    ∑ u, χ u * sinZeta (toAddCircle (u * (w : ZMod N))) 2 =
      χ⁻¹ w * ∑ u, χ u * sinZeta (toAddCircle u) 2 := by
  rw [mul_sum, ← Equiv.sum_comp (Units.mulRight w⁻¹)]
  refine sum_congr rfl fun u _ => ?_
  rw [Units.mulRight_apply, Units.inv_mul_cancel_right, map_mul, MulChar.inv_apply,
    Ring.inverse_unit]
  ring

/-- **The sum of the values of the odd series against an odd character is not zero.** -/
theorem sum_char_mul_sinZeta_ne_zero (hχ : χ (-1) = -1) :
    ∑ u, χ u * sinZeta (toAddCircle u) 2 ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := exists_sum_char_mul_sinZeta_ne_zero hχ
  refine ha ?_
  have key := eq_zero_of_coprime
    (F := fun a : ℕ => ∑ u, χ u * sinZeta (toAddCircle (u * (a : ZMod N))) 2) (NeZero.ne N)
    (fun a => by simp) (fun p hp hpN a => ?_) (fun a ha => ?_) a.val
  · simpa using key
  · have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hN₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    rw [sum_comm, smul_sum]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : IsUnit u
    · have hv : IsCoprime (u.val : ℤ) (p : ℤ) := by
        rw [Nat.isCoprime_iff_coprime]
        refine Nat.Coprime.coprime_dvd_right hpN ?_
        rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      have hcast : ∀ b : ℕ, toAddCircle (u * (b : ZMod N)) =
          (((u.val : ℤ) * (b / N) : ℝ) : UnitAddCircle) := fun b => by
        conv_lhs => rw [← ZMod.natCast_zmod_val u, ← Nat.cast_mul, toAddCircle_natCast]
        congr 1
        push_cast
        ring
      simp only [hcast]
      rw [Nat.cast_mul, mul_div_assoc, sinZeta_two_mul_natCast hp.ne_zero hv, ← mul_sum,
        Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_left_comm]
      congr 3 with i
      congr 3
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_div hpN hp₀]
      field_simp
    · simp [MulChar.map_nonunit _ hu]
  · have := sum_char_mul_sinZeta_mul_unit (χ := χ) (ZMod.unitOfCoprime a ha)
    rwa [h, mul_zero, ZMod.coe_unitOfCoprime] at this

end Character

section Independence

open Submodule
open Finsupp (single linearCombination linearCombination_single)

variable {S : Set (ℚ →₀ ℚ)}

/-- The values of the odd series at the multiples by a number prime to a suitable modulus respect a
consequence of the relations. -/
theorem exists_forall_linearCombination_eq_zero
    (hS : ∀ x ∈ S, (∃ q : ℚ, x = single (q + 1) 1 - single q 1) ∨
      (∃ q : ℚ, x = single (-q) 1 + single q 1) ∨
      ∃ (n : ℤ) (q : ℚ), n ≠ 0 ∧
        x = single (n * q) 1 - (n : ℚ) • ∑ j ∈ range n.natAbs, single (q + j / n) 1)
    {x : ℚ →₀ ℚ} (hx : x ∈ span ℚ S) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ v : ℤ, IsCoprime v M →
      linearCombination ℚ (fun q : ℚ => sinZeta ((v * q : ℝ) : UnitAddCircle) 2) x = 0 := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨n, q, hn, rfl⟩ := hS x hx
    · refine ⟨1, one_ne_zero, fun v _ => ?_⟩
      rw [map_sub, linearCombination_single, linearCombination_single, one_smul, one_smul,
        sub_eq_zero]
      congr 1
      rw [Rat.cast_add, mul_add, AddCircle.coe_add, Rat.cast_one, mul_one]
      simp
    · refine ⟨1, one_ne_zero, fun v _ => ?_⟩
      rw [map_add, linearCombination_single, linearCombination_single, one_smul, one_smul,
        Rat.cast_neg, mul_neg, AddCircle.coe_neg, sinZeta_neg, neg_add_cancel]
    · refine ⟨n.natAbs, Int.natAbs_ne_zero.2 hn, fun v hv => ?_⟩
      rw [map_sub, map_smul, map_sum, sub_eq_zero]
      simp only [linearCombination_single, one_smul]
      have h := sinZeta_two_mul hn (hv.of_isCoprime_of_dvd_right Int.dvd_natAbs_self) q
      rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      convert h using 6 <;> push_cast <;> rfl
  | zero => exact ⟨1, one_ne_zero, fun v _ => map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM, hx⟩ := hx
    obtain ⟨M', hM', hy⟩ := hy
    refine ⟨M * M', mul_ne_zero hM hM', fun v hv => ?_⟩
    rw [Nat.cast_mul] at hv
    rw [map_add, hx v hv.of_mul_right_left, hy v hv.of_mul_right_right, add_zero]
  | smul a x _ hx =>
    obtain ⟨M, hM, hx⟩ := hx
    exact ⟨M, hM, fun v hv => by rw [map_smul, hx v hv, smul_zero]⟩

/-- **The primitive symbols are independent.** Modulo relations of period one, of oddness and of
multiplication, the symbols `[j / N]` with `0 < j < N / 2` prime to `N` are linearly
independent. -/
theorem linearIndependent_mkQ_single
    (hS : ∀ x ∈ S, (∃ q : ℚ, x = single (q + 1) 1 - single q 1) ∨
      (∃ q : ℚ, x = single (-q) 1 + single q 1) ∨
      ∃ (n : ℤ) (q : ℚ), n ≠ 0 ∧
        x = single (n * q) 1 - (n : ℚ) • ∑ j ∈ range n.natAbs, single (q + j / n) 1) (N : ℕ) :
    LinearIndependent ℚ fun j : {j : ℕ // 0 < j ∧ 2 * j < N ∧ j.Coprime N} =>
      (span ℚ S).mkQ (single ((j : ℚ) / N) 1) := by
  rw [linearIndependent_iff']
  intro s g hg i₀ hi₀
  have hN : N ≠ 0 := by
    have := i₀.2.2.1
    omega
  have : NeZero N := ⟨hN⟩
  simp only [← map_smul, ← map_sum] at hg
  rw [mkQ_apply, Quotient.mk_eq_zero] at hg
  obtain ⟨M, hM, hv⟩ := exists_forall_linearCombination_eq_zero hS hg
  have : NeZero (N * M) := ⟨mul_ne_zero hN hM⟩
  simp only [map_sum, map_smul, linearCombination_single, one_smul] at hv
  -- the values at the multiples by the units
  have hu : ∀ u : (ZMod N)ˣ,
      ∑ i ∈ s, g i • sinZeta (ZMod.toAddCircle ((u : ZMod N) * ((i : ℕ) : ZMod N))) 2 = 0 := by
    intro u
    obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective (dvd_mul_right N M) u
    have hcop := ZMod.val_coe_unit_coprime v
    rw [← hv (v : ZMod (N * M)).val (Nat.isCoprime_iff_coprime.2 hcop.coprime_mul_left_right)]
    refine sum_congr rfl fun i _ => ?_
    congr 2
    rw [ZMod.unitsMap_val, ← ZMod.natCast_val, ← Nat.cast_mul, ZMod.toAddCircle_natCast]
    congr 1
    push_cast
    ring
  -- the sums against the characters
  have hχ : ∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
      ∑ i ∈ s, (g i : ℂ) * χ⁻¹ ((i : ℕ) : ZMod N) = 0 := by
    intro χ hχ
    have h₁ : ∑ u : ZMod N, χ u *
        ∑ i ∈ s, g i • sinZeta (ZMod.toAddCircle (u * ((i : ℕ) : ZMod N))) 2 = 0 :=
      sum_eq_zero fun u _ => by
        by_cases h : IsUnit u
        · obtain ⟨u, rfl⟩ := h
          rw [hu, mul_zero]
        · rw [MulChar.map_nonunit _ h, zero_mul]
    simp only [mul_sum] at h₁
    rw [sum_comm] at h₁
    refine (mul_eq_zero.1 (Eq.trans ?_ h₁)).resolve_right (sum_char_mul_sinZeta_ne_zero hχ)
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have := sum_char_mul_sinZeta_mul_unit (χ := χ) (ZMod.unitOfCoprime i i.2.2.2)
    rw [ZMod.coe_unitOfCoprime] at this
    rw [mul_assoc, ← this, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Algebra.smul_def, eq_ratCast]
    ring
  have hdiff : ∀ χ : DirichletCharacter ℂ N,
      ∑ i ∈ s, (g i : ℂ) * (χ ((i : ℕ) : ZMod N) - χ (-((i : ℕ) : ZMod N))) = 0 := by
    intro χ
    have hneg : ∀ b : ℕ, χ (-(b : ZMod N)) = χ (-1) * χ b := fun b => by
      rw [← map_mul, neg_one_mul]
    simp only [hneg]
    rcases χ.even_or_odd with h | h
    · simp [show χ (-1) = 1 from h]
    · have h' := hχ χ⁻¹ (by rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from h]; norm_num)
      rw [inv_inv] at h'
      rw [← mul_zero (2 : ℂ), ← h', mul_sum, show χ (-1) = -1 from h]
      exact sum_congr rfl fun i _ => by ring
  -- the orthogonality of the characters
  have hunit : IsUnit ((i₀ : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime _ _).2 i₀.2.2.2
  have hsum : ∑ χ : DirichletCharacter ℂ N, χ (((i₀ : ℕ) : ZMod N)⁻¹) *
      ∑ i ∈ s, (g i : ℂ) * (χ ((i : ℕ) : ZMod N) - χ (-((i : ℕ) : ZMod N))) = 0 := by
    simp [hdiff]
  simp only [mul_sum] at hsum
  rw [sum_comm] at hsum
  have hterm : ∀ i ∈ s, ∑ χ : DirichletCharacter ℂ N, χ (((i₀ : ℕ) : ZMod N)⁻¹) *
      ((g i : ℂ) * (χ ((i : ℕ) : ZMod N) - χ (-((i : ℕ) : ZMod N)))) =
      if i = i₀ then (g i : ℂ) * N.totient else 0 := by
    intro i _
    have e : ∀ χ : DirichletCharacter ℂ N, χ (((i₀ : ℕ) : ZMod N)⁻¹) *
        ((g i : ℂ) * (χ ((i : ℕ) : ZMod N) - χ (-((i : ℕ) : ZMod N)))) =
        g i * (χ (((i₀ : ℕ) : ZMod N)⁻¹) * χ ((i : ℕ) : ZMod N) -
          χ (((i₀ : ℕ) : ZMod N)⁻¹) * χ (-((i : ℕ) : ZMod N))) := fun χ => by ring
    have hne : ((i₀ : ℕ) : ZMod N) ≠ -((i : ℕ) : ZMod N) := fun h => by
      rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd (Nat.add_pos_left i₀.2.1 _) h
      have := i₀.2.2.1
      have := i.2.2.1
      omega
    have heq : ((i₀ : ℕ) : ZMod N) = ((i : ℕ) : ZMod N) ↔ i = i₀ := by
      have := i₀.2.2.1
      have := i.2.2.1
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Subtype.ext_iff, eq_comm]
    simp only [e]
    rw [← mul_sum, sum_sub_distrib, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit, if_neg hne, sub_zero]
    simp only [heq, mul_ite, mul_zero]
  rw [sum_congr rfl hterm, sum_ite_eq_of_mem' _ _ _ hi₀] at hsum
  have htot : (N.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hN)).ne'
  exact_mod_cast (mul_eq_zero.1 hsum).resolve_right htot

end Independence

end Hyperbolic.KubertRelations
