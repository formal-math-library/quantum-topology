/-
The differential of the grid complex on generators, its Maslov degree and its Alexander
filtration level.
-/
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Lemmas.Grid.GradingRect

/-!
# The differential of the grid complex on generators

For a grid diagram `G` the grid complex is `Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k` with
the endomorphism `Grid.Diagram.differential`. This file evaluates the differential on the
elements `U^m · x` and proves Proposition 2.9 of Manolescu, Ozsváth, Szabó and Thurston: the
differential lowers the Maslov grading by one and respects the Alexander filtration.

The differential `Grid.Diagram.gridDifferential` is the signed count of rectangles
`Grid.Diagram.differential` for the signs that can serve over `k`
(`Grid.Diagram.gridDifferential_eq`), in particular when `2 = 0` in `k`
(`Grid.Diagram.gridDifferential_of_two_eq_zero`) and for the signs of a sign assignment
(`Grid.Diagram.gridDifferential_sign`), and zero for the others
(`Grid.Diagram.gridDifferential_eq_zero`).
-/

namespace Grid

namespace Diagram

open MvPolynomial

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)

/-- The exponents `(O_1(r), …, O_n(r))` of the monomial attached to a rectangle `r`: the number
of times, `0` or `1`, that the `O` of each column appears in `r`. -/
noncomputable def oExponent (r : RectB n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (r.chain (i, G.O i)).toNat

/-- The value of `oExponent` at a column. -/
theorem oExponent_apply (r : RectB n) (i : Fin n) :
    G.oExponent r i = (r.chain (i, G.O i)).toNat := rfl

/-- The multiplicities of a rectangle are `0` or `1`, so `oExponent` loses nothing. -/
theorem coe_oExponent (r : RectB n) (i : Fin n) : (G.oExponent r i : ℤ) = r.chain (i, G.O i) := by
  rw [oExponent_apply]
  unfold RectB.chain
  split_ifs <;> rfl

/-- The monomial attached to a rectangle. -/
theorem chainMonomial_chain (r : RectB n) :
    G.chainMonomial k r.chain = monomial (G.oExponent r) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  rfl

/-- The differential of the grid complex on a generator `U^m · x`: the sum over the empty
rectangles `r` from `x` of `± U^(m + O(r)) · r.tgt`. -/
theorem differential_single_monomial (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ) :
    G.differential k S (Finsupp.single x (monomial m 1)) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        (((S r : ℤˣ) : ℤ) : k) •
          Finsupp.single r.tgt (monomial (m + G.oExponent r.rect) (1 : k)) := by
  rw [differential_single]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [chainMonomial_chain, Finsupp.smul_single, smul_monomial, smul_eq_mul, mul_one,
    ← mul_assoc, mul_comm (monomial m 1), mul_assoc, monomial_mul, mul_one]
  congr 1
  rw [show (((S r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) = C (((S r : ℤˣ) : ℤ) : k) by simp,
    C_mul_monomial, mul_one]

/-- **The differential lowers the Maslov grading by one** (first half of Proposition 2.9 of
Manolescu, Ozsváth, Szabó and Thurston), for any signs and any ring of coefficients. -/
theorem differential_mem_maslovPiece {d : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.maslovPiece k d) :
    G.differential k S c ∈ G.maslovPiece k (d - 1) := by
  unfold maslovPiece at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hd, rfl⟩ := hc
    rw [differential_single_monomial]
    refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨r.tgt, m + G.oExponent r.rect, ?_, rfl⟩)
    have hx : r.src = x := (Finset.mem_filter.1 hr).2
    have h := G.maslov_src r
    rw [hx] at h
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, coe_oExponent]
    linarith
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a c _ hc => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ hc

/-- **The differential respects the Alexander filtration** (second half of Proposition 2.9 of
Manolescu, Ozsváth, Szabó and Thurston), for any signs and any ring of coefficients. -/
theorem differential_mem_alexanderFiltration {s : G.Component → ℚ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.alexanderFiltration k s) :
    G.differential k S c ∈ G.alexanderFiltration k s := by
  unfold alexanderFiltration at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hm, rfl⟩ := hc
    rw [differential_single_monomial]
    refine Submodule.sum_mem _ fun r hr => Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨r.tgt, m + G.oExponent r.rect, fun comp => ?_, rfl⟩)
    have hx : r.src = x := (Finset.mem_filter.1 hr).2
    have h := G.alexander_src_sub_tgt r comp
    rw [hx] at h
    have h0 : (0 : ℚ) ≤ ((∑ i ∈ G.columns comp, r.rect.chain (i, G.X i) : ℤ) : ℚ) := by
      refine Int.cast_nonneg (Finset.sum_nonneg fun i _ => ?_)
      unfold RectB.chain
      split_ifs <;> norm_num
    have h1 : ∑ i ∈ G.columns comp, ((m + G.oExponent r.rect) i : ℚ) =
        ∑ i ∈ G.columns comp, (m i : ℚ) +
          ((∑ i ∈ G.columns comp, r.rect.chain (i, G.O i) : ℤ) : ℚ) := by
      rw [Int.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.add_apply, Nat.cast_add, ← coe_oExponent, Int.cast_natCast]
    have h2 := hm comp
    rw [Finset.sum_sub_distrib, Int.cast_sub] at h
    rw [h1]
    linarith
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a c _ hc => rw [map_smul]; exact Submodule.smul_mem _ _ hc

/-! ### The differential and the signed count of rectangles -/

/-- For signs that can serve over `k`, the differential of the grid complex is the signed count of
empty rectangles. -/
theorem gridDifferential_eq (hS : IsSignFunction k S) :
    G.gridDifferential k S = G.differential k S := by
  unfold gridDifferential
  exact if_pos hS

/-- For signs that cannot serve over `k`, the differential of the grid complex is zero. -/
theorem gridDifferential_eq_zero (hS : ¬ IsSignFunction k S) : G.gridDifferential k S = 0 := by
  unfold gridDifferential
  exact if_neg hS

/-- When `2 = 0` in `k`, the differential of the grid complex is the signed count of empty
rectangles, for any signs. -/
theorem gridDifferential_of_two_eq_zero (h2 : (2 : k) = 0) :
    G.gridDifferential k S = G.differential k S :=
  G.gridDifferential_eq k S (Or.inl h2)

/-- For a sign assignment, the differential of the grid complex is the signed count of empty
rectangles, over any ring of coefficients. -/
theorem gridDifferential_sign (T : SignAssignment n) :
    G.gridDifferential k T.sign = G.differential k T.sign :=
  G.gridDifferential_eq k T.sign (Or.inr ⟨T, rfl⟩)

end Diagram

end Grid
