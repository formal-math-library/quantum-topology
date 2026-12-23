import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.ColouredBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Evaluation
import Canon.Published3.ColouredJones.CyclotomicExpansion

/-!
# The cyclotomic expansion of the coloured Jones polynomials

A proof expands the coloured Jones function of a diagram with its blackboard framing in Habiro's
basis, for colours below a bound and with Laurent polynomials in `v = A²` as coefficients.  The
official expansion is that of the coloured Jones polynomials with framing zero, for all colours and
in the variable `A`.  The diagrams are those read from an oriented official code; by
`Published3.Links.toLinkDiagram_ofUnoriented` these are all planar diagrams.

## Main results

* `Published3.Links.CyclotomicExpansion.cyclotomicBasis_eq`: the coefficients of Habiro's elements.
* `Published3.Links.CyclotomicExpansion.twistCoefficient_eq`: those of the twist elements.
* `Published3.Links.CyclotomicExpansion.hasCyclotomicExpansion_iff`: the expansions.
-/

open LaurentPolynomial

namespace Published3.Links.CyclotomicExpansion

/-- **Habiro's elements**: their coefficients in the class of an irreducible representation. -/
theorem cyclotomicBasis_eq {R : Type*} [CommRing R] (v : Rˣ) (k n : ℕ) :
    Canon.cyclotomicBasis v k n = cyclotomicFactor v k n := by
  rw [cyclotomicFactor, Canon.cyclotomicBasis, QuantumGroup.otherQBinom_eq]
  rfl

/-- **The twist elements**: for the framing `w = ±1` the proof has the element `ω_ε`, `ε = -w`. -/
theorem twistCoefficient_eq (w : ℤˣ) (k : ℕ) :
    Canon.twistCoefficient w k = twistCoefficient (isUnit_T (R := ℤ) 1).unit (-w) k := by
  rw [Canon.twistCoefficient, twistCoefficient, val_unit_T_zpow, map_pow, Canon.twistExponent]
  push_cast
  congr 2
  · simp
  · ring

variable (P : Diagram.PD) (o : P.Orientation)

/-- The coloured Jones polynomials with framing zero are those with the blackboard framing, up to a
sign and a power of the variable. -/
theorem framedColoredJones_toLinkDiagram (n : P.Component → ℕ) :
    (P.toLinkDiagram o).framedColoredJones (fun i => n ((P.componentEquiv o).symm i) + 1) =
      T (∑ i, P.linking o i i * ((n i : ℤ) * (n i + 2))) *
        ((-1) ^ (∑ i, n i) * LinkPoly.multiColoredJones P o n) := by
  rw [Canon.LinkDiagram.framedColoredJones, coloredBracket_toLinkDiagram,
    LinkPoly.multiColoredJones]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Equiv.symm_apply_apply]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [← (P.componentEquiv o).prod_comp]
  simp only [Equiv.symm_apply_apply, selfWrithe_toLinkDiagram]
  have hT : T (∑ i, P.linking o i i * ((n i : ℤ) * (n i + 2))) =
      ∏ i, (T (P.linking o i i * ((n i : ℤ) * (n i + 2))) : ℤ[T;T⁻¹]) := by
    classical
    refine Finset.induction_on Finset.univ (by simp) fun a s ha h => ?_
    rw [Finset.sum_insert ha, Finset.prod_insert ha, T_add, h]
  rw [hT, ← Finset.prod_pow_eq_pow_sum, Units.coe_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hz : ∀ z : ℤ, (((-1 : ℤ[T;T⁻¹]ˣ) ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = C (z.negOnePow : ℤ) := by
    intro z
    rcases Int.even_or_odd z with hz | hz
    · simp [hz.neg_one_zpow, Int.negOnePow_even z hz]
    · simp [hz.neg_one_zpow, Int.negOnePow_odd z hz]
  have hn : (-1 : ℤ[T;T⁻¹]) ^ n k = C ((n k : ℤ).negOnePow : ℤ) := by
    rw [← hz, zpow_natCast]
    simp
  rw [mul_zpow, Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, hz, hn,
    val_unit_T_zpow]
  have hC : ∀ x y : ℤ, (C (x.negOnePow : ℤ) * C (y.negOnePow : ℤ) : ℤ[T;T⁻¹]) =
      C ((x + y).negOnePow : ℤ) := fun x y => by
    rw [← map_mul, Int.negOnePow_add, Units.val_mul]
  rw [mul_comm (T _) (C _), mul_mul_mul_comm, hC, ← T_add,
    show P.linking o k k * ((n k : ℤ) * (n k + 2)) +
      ((n k ^ 2 + 2 * n k : ℕ) : ℤ) * -P.linking o k k = 0 by push_cast; ring, T_zero, mul_one]
  congr 2
  rw [Int.negOnePow_eq_iff]
  exact ⟨n k * P.linking o k k, by ring⟩

/-- The sum in Habiro's basis, in the variable `A` and without the terms that vanish. -/
theorem quantumSquare_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (c : (κ → ℕ) → ℤ[T;T⁻¹]) (n : ι → ℕ) {N : ℕ} (hN : ∀ i, n i < N) :
    Canon.quantumSquare (∑ p ∈ Fintype.piFinset fun _ => Finset.range N,
        c p * ∏ i, Canon.cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n (e.symm i))) =
      ∑ k ∈ Fintype.piFinset fun i => Finset.range (n i + 1),
        (∏ i, cyclotomicFactor (isUnit_T 2).unit (k i) (n i)) *
          Canon.quantumSquare (c (k ∘ e.symm)) := by
  have hu : Units.map (Canon.quantumSquare : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit =
      (isUnit_T (R := ℤ) 2).unit := Units.ext (by simp [Canon.quantumSquare])
  have hq : ∀ k n, Canon.quantumSquare (Canon.cyclotomicBasis (isUnit_T (R := ℤ) 1).unit k n) =
      cyclotomicFactor (isUnit_T 2).unit k n := fun k n => by
    rw [Canon.map_cyclotomicBasis, hu, cyclotomicBasis_eq]
  simp only [map_sum, map_mul, map_prod, hq]
  refine Eq.symm ((Finset.sum_subset (Fintype.piFinset_subset _ (fun _ => Finset.range N) fun i =>
    Finset.range_subset_range.2 (hN i)) fun k _ hk => ?_).trans ?_)
  · obtain ⟨i, hi⟩ : ∃ i, n i < k i := by simpa [Fintype.mem_piFinset, Nat.lt_succ_iff] using hk
    rw [Finset.prod_eq_zero (Finset.mem_univ i) ?_, zero_mul]
    rw [cyclotomicFactor, QuantumGroup.qBinomial_eq_zero_of_lt _ (by omega), zero_mul]
  · refine Finset.sum_equiv (e.arrowCongr (Equiv.refl ℕ)) (fun k => ?_) fun k _ => ?_
    · simp [Fintype.mem_piFinset, e.symm.forall_congr_left]
    · rw [mul_comm, ← e.prod_comp]
      simp [Equiv.arrowCongr]

/-- **The expansions.** Let `w` be the framings of the components of the diagram.  The coefficients
`c` expand its coloured Jones function for all colours exactly when they are the official cyclotomic
expansion, written in the variable `A`. -/
theorem hasCyclotomicExpansion_iff (w : (P.toLinkDiagram o).Component → ℤˣ)
    (hw : ∀ i, (w i : ℤ) = (P.toLinkDiagram o).selfWrithe i)
    (c : ((P.toLinkDiagram o).Component → ℕ) → ℤ[T;T⁻¹]) :
    (∀ N, (P.toLinkDiagram o).HasCyclotomicExpansion w N c) ↔
      IsCyclotomicExpansion P o fun k =>
        Canon.quantumSquare (c (k ∘ (P.componentEquiv o).symm)) := by
  classical
  have key : ∀ (n : P.Component → ℕ) {N : ℕ}, (∀ i, n i < N) →
      ((P.toLinkDiagram o).framedColoredJones (fun i => n ((P.componentEquiv o).symm i) + 1) =
        T (∑ i, (w i : ℤ) * ((n ((P.componentEquiv o).symm i) : ℤ) *
            (n ((P.componentEquiv o).symm i) + 2))) *
          Canon.quantumSquare (∑ p ∈ Fintype.piFinset fun _ => Finset.range N,
            c p * ∏ i, Canon.cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i)
              (n ((P.componentEquiv o).symm i))) ↔
      (-1) ^ (∑ i, n i) * LinkPoly.multiColoredJones P o n =
        ∑ k ∈ Fintype.piFinset fun i => Finset.range (n i + 1),
          (∏ i, cyclotomicFactor (isUnit_T 2).unit (k i) (n i)) *
            Canon.quantumSquare (c (k ∘ (P.componentEquiv o).symm))) := by
    intro n N hN
    have hs : ∑ i, (w i : ℤ) * ((n ((P.componentEquiv o).symm i) : ℤ) *
        (n ((P.componentEquiv o).symm i) + 2)) =
        ∑ i, P.linking o i i * ((n i : ℤ) * (n i + 2)) := by
      rw [← (P.componentEquiv o).sum_comp]
      simp [hw, selfWrithe_toLinkDiagram]
    rw [framedColoredJones_toLinkDiagram, quantumSquare_sum _ c n hN, hs,
      (isUnit_T _).mul_right_inj]
  constructor
  · intro h n
    have hN : ∀ i, n i < ∑ i, n i + 1 := fun i =>
      Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    exact (key n hN).1 (h _ (fun i => n ((P.componentEquiv o).symm i)) fun i => hN _)
  · intro h N n hn
    have := (key (n ∘ P.componentEquiv o) (N := N) fun i => hn _).2 (h _)
    simpa using this

end Published3.Links.CyclotomicExpansion
