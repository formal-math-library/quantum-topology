/-
The determinant line of `O_q(SL_n)` when the parameter is not admissible.
-/
import Canon.Lemmas.KazhdanWenzl.DetLine

/-!
# The determinant line of `O_q(SL_n)` at a root of unity

Let `q` be a unit of a field `k` and `N` the value of the sign functional on the sign vector of
the words of length `n` in `n` letters, the product of the geometric sums
`1 + q⁻² + ⋯ + q⁻²ʲ` for `j < n` (`QuantumGroup.FRT.signFn_signVec_eq_prod`); it does not vanish
when the order of `q ^ 2` is larger than `n`
(`QuantumGroup.FRT.signFn_signVec_ne_zero_of_lt_orderOf`).

The Hecke algebra on `n` strands with parameter `q ^ 2` contains exactly one element that acts on
these words by `x ↦ (signFn x / N) • signVec`, the sign element `QuantumGroup.FRT.signElt`
(`wordRep_signElt`). For `1 + q ^ 2 ≠ 0`, a non-zero idempotent that every generator multiplies
by `-1` from both sides is the sign element (`eq_signElt`); no hypothesis of admissibility is
needed.

Consequently, in the comodule of words of `O_q(SL_n)`, the determinant functional followed by the
determinant vector is the action of the sign element (`QuantumGroup.OqSL.detOut_detIn_eq`), and
the determinant functional is a retraction of the determinant vector when the order of `q ^ 2`
is larger than `n` (`QuantumGroup.OqSL.detIn_detOut_of_lt_orderOf`).
-/

universe u

open CategoryTheory MonoidalCategory

open HeckeAlgebraB.TensorRep (bas op posL posR rep orbit)

namespace QuantumGroup

namespace FRT

section Value

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The sign vector is the sum of the basis vectors of the words, with the sign coefficients. -/
theorem signVec_eq_sum (q : Rˣ) :
    signVec q n = ∑ w : Fin n → Fin n, signCoeff q w • bas w := by
  classical
  ext v
  rw [Finsupp.coe_finsetSum, Finset.sum_apply, signVec_apply]
  simp [bas, Finsupp.single_apply]

end Value

section Field

variable {k : Type*} [Field k] {n : ℕ}

/-- The value of the sign functional on the sign vector does not vanish when the order of
`q ^ 2` is larger than `n`. -/
theorem signFn_signVec_ne_zero_of_lt_orderOf (q : kˣ) (h : n < orderOf (q ^ 2)) :
    signFn q n (signVec q n) ≠ 0 := by
  refine signFn_signVec_ne_zero q fun j hj hjn hq => ?_
  have h1 : (q ^ 2) ^ j = 1 := by
    have h2 : ((q : k) ^ 2) ^ j * ((↑q⁻¹ : k) ^ 2) ^ j = 1 := by
      rw [← mul_pow, ← mul_pow, Units.mul_inv, one_pow, one_pow]
    rw [hq, mul_one] at h2
    ext
    push_cast
    exact h2
  exact absurd (orderOf_le_of_pow_eq_one hj h1) (by omega)

end Field

section SignElt

variable {k : Type*} [Field k] {n : ℕ}

/-- Every element of the Hecke algebra on `n` strands multiplies the sign functional by a
scalar. -/
theorem exists_signFn_wordRep (q : kˣ)
    (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n) :
    ∃ c : k, ∀ x : (Fin n → Fin n) →₀ k,
      signFn q n (OqSL.wordRep q n n h x) = c * signFn q n x := by
  induction h using HeckeAlgebraB.Induced.induction_left with
  | h1 => exact ⟨1, fun x => by rw [map_one, Module.End.one_apply, one_mul]⟩
  | hadd a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, fun x => by rw [map_add, LinearMap.add_apply, map_add, hc, hd, add_mul]⟩
  | hsmul r a ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨r * c, fun x => by
      rw [map_smul, LinearMap.smul_apply, map_smul, hc, smul_eq_mul, mul_assoc]⟩
  | hmul i a ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨-c, fun x => by rw [map_mul, Module.End.mul_apply, signFn_rep_T, hc, neg_mul]⟩

/-- The Hecke algebra on `n` strands acts faithfully on the words of length `n` in `n`
letters. -/
theorem wordRep_injective (q : kˣ) (n : ℕ) : Function.Injective (OqSL.wordRep q n n) := by
  intro h h' hh
  refine HeckeAlgebraB.TensorRep.orbit_injective ((q : k) ^ 2) (q : k)
    (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm (fun _ => Or.inl rfl) q.ne_zero
    (id : Fin n → Fin n) Function.injective_id ?_
  rw [HeckeAlgebraB.TensorRep.orbit_apply, HeckeAlgebraB.TensorRep.orbit_apply]
  exact congrArg (fun A : Module.End k ((Fin n → Fin n) →₀ k) => A (bas id)) hh

/-- The sign vector lies in the orbit of the identity word under the Hecke algebra. -/
theorem exists_wordRep_bas_id_eq_signVec (q : kˣ) (n : ℕ) :
    ∃ z : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n,
      OqSL.wordRep q n n z (bas id) = signVec q n := by
  have hmem : signVec q n ∈ LinearMap.range (orbit ((q : k) ^ 2) (q : k)
      (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm (fun _ => Or.inl rfl)
      (id : Fin n → Fin n)) := by
    rw [signVec_eq_sum, ← sum_perm_eq_sum_fun (fun w => signCoeff q w • bas w) fun r hr => by
      rw [signCoeff_of_not_injective q hr, zero_smul]]
    exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _
      (HeckeAlgebraB.TensorRep.bas_comp_mem_range_orbit _ _ _ _ _ q.ne_zero id
        Function.injective_id σ)
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, hz⟩

/-- **The sign element exists.** The Hecke algebra on `n` strands with parameter `q ^ 2` contains
an element that acts on the words of length `n` in `n` letters by
`x ↦ (signFn x / N) • signVec`, where `N` is the value of the sign functional on the sign
vector (the action is zero when `N = 0`). -/
theorem exists_wordRep_eq_signFn_div_smul_signVec (q : kˣ) (n : ℕ) :
    ∃ z : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n, ∀ x : (Fin n → Fin n) →₀ k,
      OqSL.wordRep q n n z x = (signFn q n x / signFn q n (signVec q n)) • signVec q n := by
  by_cases hN : signFn q n (signVec q n) = 0
  · exact ⟨0, fun x => by rw [map_zero, LinearMap.zero_apply, hN, div_zero, zero_smul]⟩
  by_cases hq1 : 1 + (q : k) ^ 2 = 0
  · -- then `n ≤ 1`, there is one word, and the element is `1`
    have hn : n < 2 := by
      by_contra hn2
      apply hN
      rw [signFn_signVec_eq_prod]
      refine Finset.prod_eq_zero (Finset.mem_range.2 (show 1 < n by omega)) ?_
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      have h0 : (q : k) ^ 2 * (1 + (↑q⁻¹ : k) ^ 2) = 0 := by
        rw [mul_add, mul_one, ← mul_pow, Units.mul_inv, one_pow, add_comm]
        exact hq1
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 q.ne_zero)
    have hsub : ∀ w : Fin n → Fin n, w = id := by
      intro w
      funext i
      have h1 := i.isLt
      have h2 := (w i).isLt
      exact Fin.ext (by simp only [id]; omega)
    refine ⟨1, fun x => ?_⟩
    have hv : signVec q n = bas id := by
      ext w
      rw [hsub w, signVec_apply, signCoeff_id]
      simp [bas]
    have hfn : signFn q n x = x id := by
      rw [signFn_apply, Fintype.sum_eq_single id fun w hw => absurd (hsub w) hw, signCoeff_id,
        mul_one]
    rw [map_one, Module.End.one_apply, hv, signFn_bas_id, div_one, hfn]
    ext w
    rw [hsub w]
    simp [bas]
  · obtain ⟨z₀, hz₀⟩ := exists_wordRep_bas_id_eq_signVec q n
    have hz : OqSL.wordRep q n n ((signFn q n (signVec q n))⁻¹ • z₀) (bas id) =
        (signFn q n (signVec q n))⁻¹ • signVec q n := by
      rw [map_smul, LinearMap.smul_apply, hz₀]
    generalize (signFn q n (signVec q n))⁻¹ • z₀ = z at hz
    -- every generator multiplies `z` by `-1` from the left
    have hT : ∀ j : Fin (n - 1), HeckeAlgebraB.T _ _ j * z = -z := by
      intro j
      apply HeckeAlgebraB.TensorRep.orbit_injective ((q : k) ^ 2) (q : k)
        (fun _ : Fin n => (q : k) ^ 2) (sq (q : k)).symm (fun _ => Or.inl rfl) q.ne_zero
        (id : Fin n → Fin n) Function.injective_id
      rw [HeckeAlgebraB.TensorRep.orbit_apply, HeckeAlgebraB.TensorRep.orbit_apply, map_mul,
        Module.End.mul_apply, HeckeAlgebraB.TensorRep.rep_T, map_neg, LinearMap.neg_apply]
      change op _ _ _ (posL j) (posR j) (OqSL.wordRep q n n z (bas id)) =
        -(OqSL.wordRep q n n z (bas id))
      rw [hz, map_smul, op_signVec q (u := posL j) (v := posR j) rfl, smul_neg]
    -- so the image of every vector is a multiple of the sign vector
    have hvec : ∀ x : (Fin n → Fin n) →₀ k,
        OqSL.wordRep q n n z x = OqSL.wordRep q n n z x id • signVec q n := by
      intro x
      refine eq_smul_signVec hq1 fun i => ?_
      rw [← HeckeAlgebraB.TensorRep.rep_T ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2)
        (sq (q : k)).symm (fun _ => Or.inl rfl) i, ← Module.End.mul_apply, ← map_mul, hT i,
        map_neg, LinearMap.neg_apply]
    -- and the sign functional of the image is the sign functional
    obtain ⟨c, hc⟩ := exists_signFn_wordRep q z
    have hc1 : c = 1 := by
      have h := hc (bas id)
      rw [hz, map_smul, smul_eq_mul, inv_mul_cancel₀ hN, signFn_bas_id, mul_one] at h
      exact h.symm
    refine ⟨z, fun x => ?_⟩
    have h1 : OqSL.wordRep q n n z x id * signFn q n (signVec q n) = signFn q n x := by
      have h := hc x
      rw [hc1, one_mul] at h
      rw [← h]
      conv_rhs => rw [hvec x]
      rw [map_smul, smul_eq_mul]
    rw [hvec x, eq_div_of_mul_eq hN h1]

/-- The sign element of the Hecke algebra on `n` strands with parameter `q ^ 2`: the element
that acts on the words of length `n` in `n` letters by `x ↦ (signFn x / N) • signVec`, where
`N` is the value of the sign functional on the sign vector; for `N = 0` it acts by zero. -/
noncomputable def signElt (q : kˣ) (n : ℕ) :
    HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n :=
  (exists_wordRep_eq_signFn_div_smul_signVec q n).choose

/-- The action of the sign element on words. -/
theorem wordRep_signElt (q : kˣ) (n : ℕ) (x : (Fin n → Fin n) →₀ k) :
    OqSL.wordRep q n n (signElt q n) x =
      (signFn q n x / signFn q n (signVec q n)) • signVec q n :=
  (exists_wordRep_eq_signFn_div_smul_signVec q n).choose_spec x

/-- **Uniqueness of the sign idempotent.** A non-zero idempotent of the Hecke algebra on `n`
strands that every generator multiplies by `-1` from both sides is the sign element. -/
theorem eq_signElt {q : kˣ} (hq1 : 1 + (q : k) ^ 2 ≠ 0)
    {ε : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n} (hε : IsIdempotentElem ε)
    (hε0 : ε ≠ 0) (h1 : ∀ j : Fin (n - 1), HeckeAlgebraB.T _ _ j * ε = -ε)
    (h2 : ∀ j : Fin (n - 1), ε * HeckeAlgebraB.T _ _ j = -ε) : ε = signElt q n := by
  apply wordRep_injective q n
  refine LinearMap.ext fun x => ?_
  rw [wordRep_signElt]
  exact (rep_eq_signFn_div_smul_signVec hq1 hε hε0 h1 h2).2 x

open HeckeAlgebraB.ContentRep in
/-- For an admissible parameter `q ^ 2` the sign element is the sign idempotent, the diagonal
matrix unit of the column tableau. -/
theorem signIdem_eq_signElt (q : kˣ) (ht : Admissible (q ^ 2)) :
    signIdem ht n = signElt q n :=
  eq_signElt ht.one_add_ne_zero (isIdempotentElem_signIdem ht n) (signIdem_ne_zero ht n)
    (T_mul_signIdem ht) (signIdem_mul_T ht)

end SignElt

end FRT

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The determinant functional followed by the determinant vector is the action of the sign
element of the Hecke algebra on `n` strands; no hypothesis on `q` is needed. -/
theorem detOut_detIn_eq : detOut q n ≫ detIn q n = heckeEnd q n n (FRT.signElt q n) := by
  refine FDComod.hom_ext (LinearMap.ext fun x => ?_)
  rw [FDComod.toLinearMap_comp, LinearMap.comp_apply, toLinearMap_detOut, toLinearMap_detIn,
    toLinearMap_heckeEnd]
  exact (FRT.wordRep_signElt q n x).symm

variable {q n}

/-- The determinant functional is a retraction of the determinant vector when the order of
`q ^ 2` is larger than `n`. -/
theorem detIn_detOut_of_lt_orderOf (h : n < orderOf (q ^ 2)) :
    detIn q n ≫ detOut q n = 𝟙 _ :=
  detIn_detOut_of_ne_zero (FRT.signFn_signVec_ne_zero_of_lt_orderOf q h)

end OqSL

end QuantumGroup
