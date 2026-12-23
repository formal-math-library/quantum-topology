import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxSeries
import Canon.FoamCategories.Webster.Proofs.CrossingClasses.Series
import Canon.Lemmas.QuantumGroup.Positivity.Operators.SingleVertex

/-!
# The series of the module of the box at the triple of its letters

With `κ` the product of the balanced quantum factorials of the box the graded dimensions of `L_λ`
times `κ` are those of `e(t) T e(t₀)` at the triples `t` between the red strands.  The form of the
standard vector of `t₀` with itself is `κ ^ 2`, so the graded dimension of `e(t₀) L_λ` is `κ`.

## Main results

* `FloerLinks.Webster.boxFactorial_ne_zero`
* `FloerLinks.Webster.exists_boxTriple_series`
-/

noncomputable section

universe u v

open scoped LaurentPolynomial

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section Factor

variable {R : Type*} [CommRing R]

/-- A quantum factorial does not change when the parameter is inverted. -/
theorem qFactorial_inv_unit (u : Rˣ) (n : ℕ) : qFactorial u⁻¹ n = qFactorial u n := by
  unfold qFactorial
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl, qInt_natCast, qInt_natCast,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := Finset.mem_range.1 ht
  rw [inv_zpow', Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  congr 2
  push_cast
  ring

variable {I : Type u} (C : CartanDatum I)

/-- The factor of a divided-power sequence at a unit is a power of it times the product of the
balanced factorials. -/
theorem eval₂_dividedFactor (u : Rˣ) : ∀ L : List (I × ℕ),
    LaurentPolynomial.eval₂ (Int.castRingHom R) u (dividedFactor C.pairing L) =
      (u : R) ^ dividedShift C L * (L.map fun p => qFactorial (u ^ C.d p.1) p.2).prod
  | [] => by simp [dividedFactor, dividedShift]
  | p :: L => by
    have ih := eval₂_dividedFactor u L
    simp only [dividedFactor, dividedShift, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    rw [map_mul, ih, map_prod, pow_add]
    have h : ∀ j, LaurentPolynomial.eval₂ (Int.castRingHom R) u
        (∑ s ∈ Finset.range (j + 1), (LaurentPolynomial.T (C.pairing p.1 p.1) : ℤ[T;T⁻¹]) ^ s) =
        ∑ s ∈ Finset.range (j + 1), (((u ^ C.d p.1 : Rˣ) : R) ^ 2) ^ s := fun j => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_pow, LaurentPolynomial.eval₂_T, CartanPairing.pairing_self C p.1,
        ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
        mul_comm (2 : ℤ), zpow_mul, zpow_natCast]
      rfl
    simp only [h]
    rw [PositivityRoute.prod_geom_sum_eq_qFactorial, Units.val_pow_eq_pow_val, ← pow_mul]
    ring

end Factor

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (D : ℕ) (w : List I)
  (lam : I → ℕ)

/-- The product of the quantum factorials of the entries of the box. -/
abbrev boxFactorial (q : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹] :=
  ((boxList C w lam).map fun p => qFactorial (q ^ C.d p.1) p.2).prod

omit [Fintype I] [DecidableEq I] in
/-- The module of the box vanishes at a triple with a black strand on the left of both red
strands. -/
theorem pieceSeries_boxObj_eq_zero_of_left
    {s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)} (hs : (s.kappa 0 : ℕ) ≠ 0) :
    pieceSeries s (boxObj C D Q w lam) = 0 := by
  refine qSeries_ext fun j => ?_
  rw [coeff_pieceSeries]
  have hpos : 0 < Multiset.card (content C w lam) := by have := (s.kappa 0).isLt; omega
  have he : TensorProductAlgebra.idem Q ![lam, dualWeight C w lam] s = 0 :=
    TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ ⟨⟨0, hpos⟩, fun m =>
      lt_of_lt_of_le (Nat.pos_of_ne_zero hs) (Fin.le_def.1 (s.kappa.monotone (Fin.zero_le m)))⟩
  have h : pieceSubspace C Q D _ s j (boxObj C D Q w lam) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => hx.2.symm.trans (by rw [he]; exact zero_smul _ _)
  have h' : Module.finrank k (pieceSubspace C Q D _ s j (boxObj C D Q w lam)) = 0 := by
    rw [h, finrank_bot]
  exact congrArg Nat.cast h'

omit [Fintype I] [DecidableEq I] in
/-- The product of the quantum factorials of the box is not zero: at `1` it is that of the
factorials. -/
theorem boxFactorial_ne_zero (q : ℤ[T;T⁻¹]ˣ) : boxFactorial C w lam q ≠ 0 := by
  refine List.prod_ne_zero fun h => ?_
  obtain ⟨p, -, hp⟩ := List.mem_map.1 h
  let f := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
  have h' := congrArg f hp
  rw [map_zero, qFactorial, map_prod, Finset.prod_eq_zero_iff] at h'
  obtain ⟨m, -, hm⟩ := h'
  rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, qInt_natCast, map_sum] at hm
  have hone : ∀ u : ℤ[T;T⁻¹]ˣ, f u = 1 ∨ f u = -1 := fun u => Int.isUnit_iff.1 (u.isUnit.map f)
  have hpos : ∀ u : ℤ[T;T⁻¹]ˣ, ∀ e : ℤ, f ((u ^ (2 * e) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 := fun u e => by
    rw [mul_comm, zpow_mul]
    rcases hone (u ^ e) with h | h <;>
      rw [show ((2 : ℤ) = ((2 : ℕ) : ℤ)) from rfl, zpow_natCast, Units.val_pow_eq_pow_val, map_pow,
        h] <;> norm_num
  have hsum : ∀ u : ℤ[T;T⁻¹]ˣ, ∑ j ∈ Finset.range (m + 1),
      f ((u ^ (((m + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        (m + 1 : ℕ) * f ((u ^ (m : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := fun u => by
    rw [Finset.sum_congr rfl fun j _ => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [show ((m + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ) = (m : ℤ) + 2 * (-(j : ℤ)) by push_cast; ring,
      zpow_add, Units.val_mul, map_mul, hpos, mul_one]
  rw [hsum, mul_eq_zero] at hm
  rcases hm with hm | hm
  · exact Nat.succ_ne_zero m (Int.natCast_eq_zero.1 hm)
  · rcases hone ((q ^ C.d p.1) ^ (m : ℤ)) with h | h <;> rw [h] at hm <;> simp at hm

variable [NeZero D] {z q : ℤ[T;T⁻¹]ˣ} (hz : (z : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
  (hq : z ^ (D : ℤ) = q)
include hz hq

variable (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
include hC hw

/-- **The series of the module of the box**: times the factorials of the box they are those of
`e(s) T e(t₀)` at the triples between the red strands, and at `t₀` they are the factorials. -/
theorem exists_boxTriple_series :
    ∃ t₀ : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (t₀.kappa 0 : ℕ) = 0 ∧ (t₀.kappa 1 : ℕ) = Multiset.card (content C w lam) ∧
      List.ofFn t₀.seq.1 = letters (boxList C w lam) ∧
      pieceSeries t₀ (boxObj C D Q w lam) =
        algebraMap ℤ[T;T⁻¹] QSeries (boxFactorial C w lam q) ∧
      ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
        (s.kappa 1 : ℕ) = Multiset.card (content C w lam) →
          gram C Q D ![lam, dualWeight C w lam] s t₀ =
            algebraMap ℤ[T;T⁻¹] QSeries (boxFactorial C w lam q) *
              pieceSeries s (boxObj C D Q w lam) := by
  obtain ⟨t₀, h0, h1, hl, -⟩ := exists_boxTriple C Q w lam
  refine ⟨t₀, h0, h1, hl, ?_⟩
  set σ := dividedShift C (boxList C w lam) with hσ
  have hqT : (q : ℤ[T;T⁻¹]) = LaurentPolynomial.T (D : ℤ) := by rw [← hq, zpow_val_eq_T hz]
  have hform : dividedFactor (form C D) (boxList C w lam) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) q
        (dividedFactor C.pairing (boxList C w lam)) := by
    simp only [dividedFactor, map_list_prod, List.map_map, Function.comp_def, map_prod, map_sum,
      map_pow, LaurentPolynomial.eval₂_T, ← hq, ← zpow_mul, zpow_val_eq_T hz]
    rfl
  have hinv : LaurentPolynomial.invert (boxFactorial C w lam q) = boxFactorial C w lam q := by
    let f : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] := LaurentPolynomial.invert.toRingEquiv.toRingHom
    have hf : ∀ n : ℕ, Units.map (f : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (q ^ n) = (q ^ n)⁻¹ := fun n =>
      Units.ext <| by
        show LaurentPolynomial.invert ((q ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = _
        rw [← zpow_natCast, ← zpow_neg, ← hq, ← zpow_mul, ← zpow_mul, zpow_val_eq_T hz,
          zpow_val_eq_T hz, LaurentPolynomial.invert_T, mul_neg]
    show f _ = _
    rw [boxFactorial, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
    rw [Function.comp_apply, map_qFactorial, hf, qFactorial_inv_unit]
  have hgram : ∀ s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam),
      (s.kappa 1 : ℕ) = Multiset.card (content C w lam) →
        gram C Q D ![lam, dualWeight C w lam] s t₀ =
          algebraMap ℤ[T;T⁻¹] QSeries (boxFactorial C w lam q) *
            pieceSeries s (boxObj C D Q w lam) := fun s hs => by
    refine (gram_boxTriple C D Q w lam hC hw hs h0 h1 hl).trans (congrArg (· * _) ?_)
    refine congrArg (algebraMap ℤ[T;T⁻¹] QSeries) ?_
    show LaurentPolynomial.invert _ = _
    conv_rhs => rw [← hinv]
    refine congrArg LaurentPolynomial.invert ?_
    rw [hform, eval₂_dividedFactor, hqT, LaurentPolynomial.T_pow, ← mul_assoc,
      ← LaurentPolynomial.T_add, show boxShift C w lam = σ from rfl, ← hσ,
      show -((D : ℤ) * σ) + σ * (D : ℤ) = 0 by ring, LaurentPolynomial.T_zero, one_mul]
  refine ⟨?_, hgram⟩
  have hself : gram C Q D ![lam, dualWeight C w lam] t₀ t₀ =
      algebraMap ℤ[T;T⁻¹] QSeries (boxFactorial C w lam q * boxFactorial C w lam q) := by
    set P : ℤ[T;T⁻¹] := LaurentPolynomial.T (-(2 * σ : ℤ)) *
      (dividedFactor C.pairing (boxList C w lam) * dividedFactor C.pairing (boxList C w lam))
    refine (eq_algebraMap_of_coeff hz (F := 0) (p := P) (fun n => ?_) fun j hj =>
      coeff_gram_eq_zero t₀ t₀ (by rwa [add_zero] at hj)).trans (congrArg _ ?_)
    · rw [sub_zero, coeff_gram_mul]
      exact finrank_hom_eq_coeff C Q w lam (twistedShapovalov_boxTriple C w lam hC hw h0 h1 hl) n
    · rw [zpow_zero, Units.val_one, one_mul, map_mul, map_mul, LaurentPolynomial.eval₂_T,
        eval₂_dividedFactor, zpow_neg z, hq]
      simp only [inv_pow, qFactorial_inv_unit, ← hσ]
      set κ := boxFactorial C w lam q
      have hu : (((q⁻¹) ^ (-(2 * σ : ℤ)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          (((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ σ * ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ σ) = 1 := by
        rw [← pow_add, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
        rw [show -(2 * (σ : ℤ)) + ((σ + σ : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero,
          Units.val_one]
      linear_combination (κ * κ) * hu
  have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
  refine mul_left_cancel₀ (fun h => boxFactorial_ne_zero C w lam q (shiftHom_injective
    (a₁ := boxFactorial C w lam q) (a₂ := 0) ?_)) ((hgram t₀ h1).symm.trans (hself.trans (map_mul _ _ _)))
  show algebraMap ℤ[T;T⁻¹] QSeries (LaurentPolynomial.invert _) = _
  rw [hinv, map_zero]
  exact h

end FloerLinks.Webster

end
