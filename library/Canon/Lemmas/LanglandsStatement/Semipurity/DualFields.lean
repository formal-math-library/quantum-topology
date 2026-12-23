import Canon.Lemmas.LanglandsStatement.Semipurity.VectorFieldBasis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Commuting vector fields in a Lie algebra of vector fields of full rank

Let operators `v_a` of order one act on functions by derivations `θ_a`, let their commutators be
combinations of them over the functions, and let some coordinates have invertible matrix of
derivatives under them. Combinations of the `v_a` dual to these coordinates commute: their
commutator is a combination killing all these coordinates.

## Main results

* `Semipurity.exists_dualFields`: the commuting fields.
-/

universe u

open MvPolynomial

noncomputable section

namespace Semipurity

variable {R D : Type u} [CommRing R] [Ring D] {n d : ℕ} (Φ : DifferentialFrame R D n)

/-- The coefficient of a variable is the constant term of the partial derivative. -/
theorem coeff_zero_pderiv_eq (l : Fin n) (p : MvPolynomial (Fin n) R) :
    coeff 0 (pderiv l p) = coeff (Finsupp.single l 1) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial α r =>
    classical
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h : α = Finsupp.single l 1
    · subst h
      simp
    · rw [if_neg h]
      split_ifs with h'
      · rcases Nat.eq_zero_or_pos (α l) with h0 | h0
        · simp [h0]
        · refine absurd ?_ h
          have := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h0 : Finsupp.single l 1 ≤ α)
          rw [h', zero_add] at this
          exact this.symm
      · rfl
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]

variable {x : Fin n → R} (hx : ∀ l m, Φ.der l (x m) = if m = l then 1 else 0)

include hx in
/-- An operator of order one is, up to functions, the vector field by which it differentiates the
coordinates. -/
theorem sub_nf_sum_mem {P : D} (hP : P ∈ Φ.orderLT 2) (η : R → R)
    (hη : ∀ f, P * Φ.coeff f = Φ.coeff f * P + Φ.coeff (η f)) :
    P - Φ.nf (∑ l, C (η (x l)) * X l) ∈ Φ.orderLT 1 := by
  classical
  obtain ⟨p, hp, rfl⟩ := hP
  change Φ.nf p - _ ∈ _
  rw [← map_sub]
  refine Φ.nf_mem_orderLT (DifferentialFrame.mem_polyLT.2 fun α hα => ?_)
  by_contra hdeg
  have hα2 : α.degree = 1 := by
    by_contra h
    refine hα ?_
    have hp0 : coeff α p = 0 := by_contra fun hne => by
      have := DifferentialFrame.mem_polyLT.1 hp α hne
      omega
    rw [coeff_sub, hp0, coeff_sum, Finset.sum_eq_zero, sub_zero]
    intro l _
    rw [coeff_C_mul, coeff_X, if_neg, mul_zero]
    rintro rfl
    exact h (Finsupp.degree_single l 1)
  obtain ⟨l, rfl⟩ : ∃ l, α = Finsupp.single l 1 := by
    obtain ⟨β, l, rfl⟩ := DifferentialFrame.exists_eq_add_single (show α ≠ 0 by
      rintro rfl; simp at hα2)
    rw [map_add, Finsupp.degree_single] at hα2
    exact ⟨l, by rw [(Finsupp.degree_eq_zero_iff β).1 (by omega), zero_add]⟩
  refine hα ?_
  have h := Φ.commutator_coeff_sub_mem 1 (x l) hp
  have hη' : Φ.nf p * Φ.coeff (x l) - Φ.coeff (x l) * Φ.nf p = Φ.coeff (η (x l)) := by
    exact sub_eq_iff_eq_add'.2 (hη (x l))
  rw [hη', Nat.sub_self, Φ.orderLT_zero, AddSubgroup.mem_bot, sub_eq_zero, ← Φ.nf_C] at h
  have hH := Φ.nf.injective h
  rw [Φ.hamiltonian_apply, Finset.sum_eq_single l (fun m _ hm => by
    rw [hx, if_neg (Ne.symm hm), map_zero, zero_mul]) (fun hl => absurd (Finset.mem_univ l) hl),
    hx, if_pos rfl, map_one, one_mul] at hH
  rw [coeff_sub, ← coeff_zero_pderiv_eq, ← hH, coeff_sum, Finset.sum_eq_single l (fun m _ hm => by
    rw [coeff_C_mul, coeff_X, if_neg fun hml => hm (Finsupp.single_left_injective one_ne_zero hml), mul_zero])
    (fun hl => absurd (Finset.mem_univ l) hl), coeff_C_mul, coeff_X, if_pos rfl, mul_one,
    coeff_C, if_pos rfl, sub_self]

variable {v : Fin d → D} {θ : Fin d → Derivation ℤ R R}
  (hv : ∀ a f, v a * Φ.coeff f = Φ.coeff f * v a + Φ.coeff (θ a f))
  (hord : ∀ a, v a ∈ Φ.orderLT 2)
  (hbr : ∀ a b, v a * v b - v b * v a ∈ (combination Φ.coeff v).range)
  (S : Fin d ↪ Fin n) (hdet : IsUnit (Matrix.of fun a i => θ a (x (S i))).det)

include hx hv hord hbr hdet in
/-- The combinations of the vector fields dual to the coordinates commute, and their symbols are
the variables of these coordinates plus combinations of the others. -/
theorem exists_dualFields :
    ∃ (w : Fin d → D) (δ : Fin d → Derivation ℤ R R),
      (∀ i, w i ∈ (combination Φ.coeff v).range) ∧
      (∀ i f, w i * Φ.coeff f = Φ.coeff f * w i + Φ.coeff (δ i f)) ∧
      (∀ i j, Commute (w i) (w j)) ∧ (∀ i j, δ j (x (S i)) = if i = j then 1 else 0) ∧
      ∀ i, ∃ b : Fin n → R, (∀ i', b (S i') = 0) ∧
        w i - Φ.nf (X (S i) + ∑ l, C (b l) * X l) ∈ Φ.orderLT 1 := by
  classical
  let Θ : Matrix (Fin d) (Fin d) R := Matrix.of fun a i => θ a (x (S i))
  let N : Matrix (Fin d) (Fin d) R := Θ⁻¹
  let w : Fin d → D := fun i => ∑ a, Φ.coeff (N i a) * v a
  let δ : Fin d → Derivation ℤ R R := fun i => ∑ a, N i a • θ a
  have hδ : ∀ i f, δ i f = ∑ a, N i a * θ a f := fun i f => by
    refine (map_sum (AddMonoidHom.mk' (fun D' : Derivation ℤ R R => D' f) fun _ _ => rfl)
      (fun a => N i a • θ a) Finset.univ).trans ?_
    rfl
  have hw : ∀ i f, w i * Φ.coeff f = Φ.coeff f * w i + Φ.coeff (δ i f) := fun i f => by
    simp only [w, hδ, Finset.sum_mul, Finset.mul_sum, map_sum, map_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, hv, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, mul_comm (N i a) f, map_mul]
  have hdual : ∀ i j, δ j (x (S i)) = if i = j then 1 else 0 := fun i j => by
    rw [hδ]
    have := congrFun (congrFun (Matrix.nonsing_inv_mul Θ hdet) j) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [N, Θ, eq_comm] using this
  have hspan : ∀ i, w i ∈ (combination Φ.coeff v).range := fun i => ⟨N i, rfl⟩
  refine ⟨w, δ, hspan, hw, fun i j => ?_, hdual, fun i => ?_⟩
  · have hmem : w i * w j - w j * w i ∈ (combination Φ.coeff v).range := by
      have h : w i * w j - w j * w i =
          ∑ a, ∑ b, (Φ.coeff (N i a * N j b) * (v a * v b - v b * v a) +
            (Φ.coeff (N i a * θ a (N j b)) * v b - Φ.coeff (N j b * θ b (N i a)) * v a)) := by
        simp only [w, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm (γ := Fin d) (f := fun b a => Φ.coeff (N i a) * v a * (Φ.coeff (N j b) * v b)),
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_assoc (Φ.coeff (N i a)), ← mul_assoc (v a), hv, mul_assoc (Φ.coeff (N j b)),
          ← mul_assoc (v b), hv]
        simp only [add_mul, mul_add, map_mul, mul_sub, ← mul_assoc,
          ((Commute.all (N j b) (N i a)).map Φ.coeff).eq]
        abel
      rw [h]
      refine sum_mem fun a _ => sum_mem fun b _ => add_mem ?_ (sub_mem ?_ ?_)
      · exact smul_mem_range_combination Φ.coeff (N := D) _ (hbr a b)
      · exact smul_mem_range_combination Φ.coeff (N := D) _ (self_mem_range_combination _ v b)
      · exact smul_mem_range_combination Φ.coeff (N := D) _ (self_mem_range_combination _ v a)
    obtain ⟨r, hr⟩ := hmem
    have hcomm : ∀ f, (w i * w j - w j * w i) * Φ.coeff f =
        Φ.coeff f * (w i * w j - w j * w i) + Φ.coeff (δ i (δ j f) - δ j (δ i f)) := fun f => by
      rw [sub_mul, mul_assoc, hw, mul_assoc (w j), hw, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
        hw, hw, map_sub, hw, hw]
      noncomm_ring
    have hr0 : r = 0 := by
      have hmul : Matrix.vecMul r Θ = 0 := funext fun l => by
        refine Φ.coeff_injective ?_
        have h := hcomm (x (S l))
        rw [← hr] at h
        simp only [combination_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum] at h
        rw [hdual, hdual] at h
        have h0 : δ i (if l = j then 1 else 0) - δ j (if l = i then 1 else 0) = 0 := by
          split_ifs <;> simp
        rw [h0, map_zero, add_zero] at h
        rw [Pi.zero_apply, map_zero, Matrix.vecMul, dotProduct, map_sum, ← sub_eq_zero.2 h, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_assoc, hv, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
          mul_comm (r a) (x (S l)), add_sub_cancel_left]
        rfl
      have := congrArg (fun y => Matrix.vecMul y Θ⁻¹) hmul
      simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv Θ hdet] using this
    rw [Commute, SemiconjBy, ← sub_eq_zero, ← hr, hr0, map_zero]
  · refine ⟨fun l => if l ∈ Set.range S then 0 else δ i (x l), fun i' => if_pos ⟨i', rfl⟩, ?_⟩
    have hord' : w i ∈ Φ.orderLT 2 :=
      sum_mem fun a _ => Φ.coeff_mul_mem_orderLT (hord a) _
    convert sub_nf_sum_mem Φ hx hord' (fun f => δ i f) (hw i) using 3
    rw [← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib, Finset.sum_eq_single (S i)]
    · beta_reduce
      rw [if_pos ⟨i, rfl⟩, hdual, if_pos rfl, map_zero, zero_mul, map_one, one_mul, sub_zero]
    · intro l _ hl
      beta_reduce
      by_cases h : l ∈ Set.range S
      · obtain ⟨i', rfl⟩ := h
        rw [if_pos ⟨i', rfl⟩, hdual, if_neg fun h : i' = i => hl (by rw [h]), map_zero, zero_mul, sub_self]
      · rw [if_neg h, sub_self]
    · exact fun h => absurd (Finset.mem_univ _) h

end Semipurity
