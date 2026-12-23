import Canon.Lemmas.LieSuper.SlTrace.HighestVector
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.PolynomialRep

/-!
# Singular vectors in the polynomials in a generic matrix

The leading minors of the blocks of a generic matrix are killed by the raising operators of
`∏ GL_(d v)`.  Products of their powers have all dominant weights without negative entries.

## Main definitions and results

* `FurtherProofs.QuiverAzumaya.leadingMinor`: a leading minor at a vertex.
* `FurtherProofs.QuiverAzumaya.exists_highestPolynomial`: the singular vectors.
-/

noncomputable section

open MvPolynomial QuantumGroup.QuiverFrobenius

namespace FurtherProofs.QuiverAzumaya

variable {V : Type*} {d : V → ℕ}

open Classical in
/-- The minor on the first `i` rows and columns at the vertex `v`, as a determinant of full size. -/
def leadingMinor (v : V) (i : ℕ) : MvPolynomial ((Σ v, Fin (d v)) × (Σ v, Fin (d v))) ℂ :=
  (Matrix.of fun r c : Fin (d v) => if (r : ℕ) < i then X ((⟨v, r⟩ : Σ v, Fin (d v)), ⟨v, c⟩)
    else if r = c then 1 else 0).det

/-- The minors are one at the identity. -/
theorem eval_leadingMinor [DecidableEq V] (v : V) (i : ℕ) :
    eval (fun x : (Σ v, Fin (d v)) × (Σ v, Fin (d v)) => if x.1 = x.2 then (1 : ℂ) else 0)
      (leadingMinor v i) = 1 := by
  rw [leadingMinor, RingHom.map_det, show (RingHom.mapMatrix _) (Matrix.of _) =
    (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ) from Matrix.ext fun r c => ?_, Matrix.det_one]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp_all

variable [DecidableEq V]

/-- The raising operators kill the minors. -/
theorem rowDerivation_leadingMinor (p : Σ v, Fin (d v - 1)) (v : V) (i : ℕ) :
    rowDerivation (highSlot d p) (lowSlot d p) (leadingMinor v i) = 0 := by
  rw [leadingMinor, SlTrace.derivation_det]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h : (⟨v, r⟩ : Σ v, Fin (d v)) = highSlot d p ∧ (r : ℕ) < i
  · obtain ⟨w, j⟩ := p
    obtain rfl : v = w := congrArg Sigma.fst h.1
    obtain rfl : r = highIdx j := eq_of_heq (Sigma.mk.inj h.1).2
    refine (congrArg (fun y => (Matrix.updateRow _ _ y).det) (funext fun c => ?_)).trans
      (Matrix.det_updateRow_eq_zero (lowIdx_ne_highIdx j))
    have hl : (lowIdx j : ℕ) < i := (Nat.lt_succ_self _).trans h.2
    rw [Matrix.of_apply, Matrix.of_apply, if_pos h.2, if_pos hl, rowDerivation_X, if_pos h.1]
    rfl
  · refine Matrix.det_eq_zero_of_row_eq_zero r fun c => ?_
    rw [Matrix.updateRow_self, Matrix.of_apply]
    split_ifs with hr
    · rw [rowDerivation_X, if_neg fun h' => h ⟨h', hr⟩]
    · exact Derivation.map_one_eq_zero _
    · exact map_zero _

/-- The weight of a minor. -/
theorem isWeightedHomogeneous_leadingMinor (v : V) (i : ℕ) :
    IsWeightedHomogeneous rowWeight (leadingMinor (d := d) v i)
      fun s => if s.1 = v ∧ (s.2 : ℕ) < i then 1 else 0 := by
  let f (r : Fin (d v)) : (Σ v, Fin (d v)) → ℤ := if (r : ℕ) < i then Pi.single ⟨v, r⟩ 1 else 0
  rw [leadingMinor, Matrix.det_apply']
  refine IsWeightedHomogeneous.sum _ _ _ fun τ _ => ?_
  have h : IsWeightedHomogeneous rowWeight (∏ c, Matrix.of (fun r c : Fin (d v) =>
      if (r : ℕ) < i then X ((⟨v, r⟩ : Σ v, Fin (d v)), ⟨v, c⟩) else
        if r = c then (1 : MvPolynomial _ ℂ) else 0) (τ c) c) (∑ c, f (τ c)) :=
    IsWeightedHomogeneous.prod _ _ _ fun c _ => by
      simp only [Matrix.of_apply, f]
      split_ifs
      · exact isWeightedHomogeneous_X ℂ rowWeight _
      · exact isWeightedHomogeneous_one ℂ rowWeight
      · exact isWeightedHomogeneous_zero ℂ rowWeight 0
  have e : ∑ c, f (τ c) = fun s => if s.1 = v ∧ (s.2 : ℕ) < i then 1 else 0 := by
    rw [Equiv.sum_comp τ f]
    funext ⟨w, r⟩
    rw [Finset.sum_apply]
    by_cases hw : w = v
    · subst hw
      rw [Finset.sum_eq_single r (fun x _ hx => by simp [f, ite_apply, hx.symm])
        (by simp)]
      simp [f, ite_apply]
    · simp [f, ite_apply, hw]
  rw [← e, ← map_intCast (C : ℂ →+* _)]
  exact h.C_mul _

omit [DecidableEq V] in
/-- The jumps of an antitone sequence from a place on. -/
theorem sum_jumps {a : ℕ → ℕ} (ha : Antitone a) {r n : ℕ} (h : r ≤ n) :
    ∑ i ∈ Finset.range n, (a i - a (i + 1)) • (if r < i + 1 then (1 : ℤ) else 0) = a r - a n := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [sub_self]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [if_neg (Nat.not_lt.2 (Finset.mem_range.1 hi)), smul_zero]
  | succ n h ih =>
    rw [Finset.sum_range_succ, ih, if_pos (Nat.lt_succ_of_le h), nsmul_eq_mul, mul_one,
      Nat.cast_sub (ha n.le_succ)]
    ring

/-- **Singular vectors in the polynomials in a generic matrix**, for all dominant weights without
negative entries. -/
theorem exists_highestPolynomial [Fintype V] (a : V → ℕ → ℕ) (ha : ∀ v, Antitone (a v))
    (h0 : ∀ v, a v (d v) = 0) :
    ∃ ψ, ψ ≠ 0 ∧ (∀ p, rowDerivation (highSlot d p) (lowSlot d p) ψ = 0) ∧
      IsWeightedHomogeneous rowWeight ψ fun s => (a s.1 s.2 : ℤ) := by
  refine ⟨∏ v, ∏ i ∈ Finset.range (d v), leadingMinor v (i + 1) ^ (a v i - a v (i + 1)),
    fun h => ?_, fun p => ?_, ?_⟩
  · have h1 := congrArg (eval fun x : (Σ v, Fin (d v)) × (Σ v, Fin (d v)) =>
      if x.1 = x.2 then (1 : ℂ) else 0) h
    simp [map_prod, eval_leadingMinor] at h1
  · have hmul (φ ψ) (hφ : rowDerivation (highSlot d p) (lowSlot d p) φ = 0)
        (hψ : rowDerivation (highSlot d p) (lowSlot d p) ψ = 0) :
        rowDerivation (highSlot d p) (lowSlot d p) (φ * ψ) = 0 := by
      rw [Derivation.leibniz, hφ, hψ, smul_zero, smul_zero, add_zero]
    refine Finset.prod_induction _ _ hmul (Derivation.map_one_eq_zero _) fun v _ =>
      Finset.prod_induction _ _ hmul (Derivation.map_one_eq_zero _) fun i _ => ?_
    rw [Derivation.leibniz_pow, rowDerivation_leadingMinor, smul_zero, smul_zero]
  · have h := IsWeightedHomogeneous.prod Finset.univ _ _ fun v _ =>
      IsWeightedHomogeneous.prod (Finset.range (d v)) _ _ fun i _ =>
        (isWeightedHomogeneous_leadingMinor (d := d) v (i + 1)).pow (a v i - a v (i + 1))
    refine (congrArg (IsWeightedHomogeneous rowWeight _) (funext fun s => ?_)).mpr h
    rw [Finset.sum_apply, Finset.sum_eq_single s.1 (fun v _ hv => by simp [hv.symm]) (by simp),
      Finset.sum_apply]
    have h' := sum_jumps (ha s.1) s.2.2.le
    rw [h0, Nat.cast_zero, sub_zero] at h'
    rw [← h']
    exact Finset.sum_congr rfl fun i _ => by simp

end FurtherProofs.QuiverAzumaya

end
