import Canon.Lemmas.KLR.Extremal.Cyclotomic
import Canon.Lemmas.KLR.TensorProductFinite

/-!
# Diagrams that keep the place of the red strands

Let all diagrams that enter one arrangement of the red strands be in a two-sided ideal of the
diagrams of the black strands. Then Webster's tensor product algebra has the quotient by this ideal
as its quotient. So the quotient by the cyclotomic ideal is finite-dimensional.

## Main definitions

* `KLR.Extremal.cornerHom`: the quotient map.

## Main results

* `KLR.Extremal.finite_quotient_cycIdeal`: the quotient by the cyclotomic ideal.
-/

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster

attribute [local instance] cutsFintype

variable {I k : Type*} [Field k] (C : QuantumGroup.CartanDatum I)
  {Q : I → I → MvPolynomial (Fin 2) k} [hQ : Fact (IsParameterPolynomials C Q)] {r : ℕ}
  {lam : Fin r → I → ℕ} {m₀ : Fin r → Prop} [DecidablePred m₀] {ν : Multiset I}
  {J : Ideal (KLRAlgebra Q ν)} [J.IsTwoSided] {κ₀ : Cuts r ν}

variable (Q lam m₀ J κ₀) in
/-- The diagrams that enter an arrangement of the red strands are in an ideal. -/
def EntersIn : Prop :=
  (∀ {m : Fin r} {s t : StendhalTriple lam ν} (h : s.Step m t), s.kappa = κ₀ →
    dotAt Q ν (s.kappa m) ^ (if m₀ m then 0 else lam m (s.seq h.strand)) * idem Q s.seq ∈ J) ∧
  ∀ {m : Fin r} {s t : StendhalTriple lam ν} (h : s.Step m t), t.kappa = κ₀ →
    dotAt Q ν (s.kappa m) ^ (if m₀ m then lam m (s.seq h.strand) else 0) * idem Q s.seq ∈ J

/-- All diagrams that come from another arrangement are in the ideal. -/
theorem EntersIn.cutRep_apply_mem (h : EntersIn Q lam m₀ J κ₀) (x : StendhalAlgebra Q lam ν) :
    ∀ κ ≠ κ₀, cutRep C Q lam m₀ x κ₀ κ ∈ J := by
  obtain ⟨x, rfl⟩ := StendhalAlgebra.mk_surjective Q lam x
  induction x using FreeAlgebra.induction with
  | grade0 a =>
    intro κ hκ
    rw [AlgHom.commutes, AlgHom.commutes, Matrix.algebraMap_matrix_apply, if_neg hκ.symm]
    exact J.zero_mem
  | grade1 x =>
    intro κ hκ
    have h1 : ∀ (κ' : Cuts r ν) (z : KLRAlgebra Q ν), Matrix.single κ' κ' z κ₀ κ ∈ J :=
      fun κ' z => by
        rw [Matrix.single_apply_of_ne _ _ _ _ _ fun e => hκ (e.2.symm.trans e.1)]
        exact J.zero_mem
    have h2 : ∀ {κ' κ'' : Cuts r ν} {z : KLRAlgebra Q ν}, (κ' = κ₀ → z ∈ J) →
        Matrix.single κ' κ'' z κ₀ κ ∈ J := fun {κ' κ'' z} hz => by
      by_cases e : κ' = κ₀ ∧ κ'' = κ
      · rw [Matrix.single_apply, if_pos e]
        exact hz e.1
      · rw [Matrix.single_apply, if_neg e]
        exact J.zero_mem
    rcases x with s | ⟨a, s⟩ | ⟨⟨a, s⟩, ha⟩ | ⟨⟨m, s, t⟩, ht⟩ | ⟨⟨m, s, t⟩, ht⟩
    · exact cutRep_idem C Q lam m₀ s ▸ h1 _ _
    · exact cutRep_dot C Q lam m₀ a s ▸ h1 _ _
    · exact cutRep_cross C Q lam m₀ a s ha ▸ h1 _ _
    · exact cutRep_up C Q lam m₀ ht ▸ h2 (h.2 ht)
    · exact cutRep_down C Q lam m₀ ht ▸ h2 (h.1 ht)
  | add x y hx hy =>
    intro κ hκ
    rw [map_add, map_add, Matrix.add_apply]
    exact J.add_mem (hx κ hκ) (hy κ hκ)
  | mul x y hx hy =>
    intro κ hκ
    rw [map_mul, map_mul, Matrix.mul_apply]
    refine J.sum_mem fun κ' _ => ?_
    rcases eq_or_ne κ' κ₀ with rfl | h1
    · exact J.mul_mem_left _ (hy κ hκ)
    · exact J.mul_mem_right _ (hx κ' h1)

/-- **Diagrams that keep the place of the red strands**, up to the ideal. -/
noncomputable def cornerHom (h : EntersIn Q lam m₀ J κ₀) :
    StendhalAlgebra Q lam ν →ₐ[k] KLRAlgebra Q ν ⧸ J where
  toFun x := Ideal.Quotient.mk J (cutRep C Q lam m₀ x κ₀ κ₀)
  map_one' := by rw [map_one, Matrix.one_apply_eq, map_one]
  map_mul' x y := by
    rw [map_mul, Matrix.mul_apply, map_sum, Finset.sum_eq_single κ₀ (fun κ _ hκ => ?_)
      fun h => absurd (Finset.mem_univ _) h, map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (J.mul_mem_right _ (h.cutRep_apply_mem C x κ hκ))
  map_zero' := by rw [map_zero, Matrix.zero_apply, map_zero]
  map_add' x y := by rw [map_add, Matrix.add_apply, map_add]
  commutes' a := by
    rw [AlgHom.commutes, Matrix.algebraMap_matrix_apply, if_pos rfl]
    rfl

/-- The value at a generating diagram of black strands. -/
theorem cornerHom_eq_mk (h : EntersIn Q lam m₀ J κ₀) {x : StendhalAlgebra Q lam ν}
    {y : KLRAlgebra Q ν} (hx : cutRep C Q lam m₀ x = Matrix.single κ₀ κ₀ y) :
    cornerHom C h x = Ideal.Quotient.mk J y := by
  show Ideal.Quotient.mk J (cutRep C Q lam m₀ x κ₀ κ₀) = _
  rw [hx, Matrix.single_apply_same]

/-- Other arrangements go to zero. -/
theorem cornerHom_idem_of_ne (h : EntersIn Q lam m₀ J κ₀) {s : StendhalTriple lam ν}
    (hs : s.kappa ≠ κ₀) : cornerHom C h (StendhalAlgebra.idem Q lam s) = 0 := by
  show Ideal.Quotient.mk J (cutRep C Q lam m₀ _ κ₀ κ₀) = _
  rw [cutRep_idem, Matrix.single_apply_of_ne _ _ _ _ _ fun e => hs e.1, map_zero]

/-- All diagrams of the black strands occur if no red strand is between them. -/
theorem cornerHom_surjective (h : EntersIn Q lam m₀ J κ₀)
    (hκ : ∀ m (a : Fin (Multiset.card ν - 1)), (κ₀ m : ℕ) ≠ a + 1) :
    Function.Surjective (cornerHom C h) := fun x => by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact mem_of_generators Q ((cornerHom C h).range.comap (Ideal.Quotient.mkₐ k J))
    (fun s => ⟨_, cornerHom_eq_mk C h (cutRep_idem C Q lam m₀ ⟨s, κ₀⟩)⟩)
    (fun a s => ⟨_, cornerHom_eq_mk C h (cutRep_dot C Q lam m₀ a ⟨s, κ₀⟩)⟩)
    (fun a s => ⟨_, cornerHom_eq_mk C h (cutRep_cross C Q lam m₀ a ⟨s, κ₀⟩ fun m => hκ m a)⟩) x

include C hQ in
/-- **The quotient by the cyclotomic ideal** is finite-dimensional. -/
theorem finite_quotient_cycIdeal (n : I → ℕ) :
    Module.Finite k (KLRAlgebra Q ν ⧸ cycIdeal Q n ν) := by
  let κ₀ : Cuts 1 ν := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have h : EntersIn Q (fun _ => n) (fun _ => False) (cycIdeal Q n ν) κ₀ := by
    refine ⟨fun {m s t} h hs => ?_, fun {m s t} h ht => ?_⟩
    · have h0 : (s.kappa m : ℕ) = 0 := by rw [hs]; rfl
      have h1 := h.strand.isLt
      have h2 : (h.strand : ℕ) = 0 := h0
      rw [if_neg not_false, h0]
      exact dotAt_pow_mul_idem_mem_cycIdeal ((label_of_lt s.seq (by omega)).trans
        (congrArg (fun a => some (s.seq a)) (Fin.ext h2.symm)))
    · have h1 := h.kappa_eq
      rw [ht] at h1
      exact absurd h1 (Nat.succ_ne_zero _).symm
  let f := TensorProductAlgebra.lift Q (fun _ : Fin 1 => n) (cornerHom C h) fun s hs =>
    cornerHom_idem_of_ne C h fun e => by
      obtain ⟨a, ha⟩ := hs
      have h1 := ha 0
      rw [e] at h1
      exact Nat.not_lt_zero _ h1
  have := TensorProductAlgebra.finite_of_parameters hQ.out (fun _ : Fin 1 => n) ν
  refine Module.Finite.of_surjective f.toLinearMap fun x => ?_
  obtain ⟨y, rfl⟩ := cornerHom_surjective C h (fun m a => (Nat.succ_ne_zero _).symm) x
  exact ⟨_, TensorProductAlgebra.lift_mk Q _ _ _ y⟩

end KLR.Extremal
