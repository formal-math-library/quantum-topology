/-
Existence of the Q-deformed A-polynomial of every knot.
-/
import Canon.Homfly.QDeformedAPolynomial
import Canon.Lemmas.Homfly.SymmetricColoured.QDeformedUnique
import Canon.Lemmas.Homfly.SymmetricColoured.Reduced

/-!
# The Q-deformed A-polynomial of a knot exists

Two of the background clauses of `KnotContact.aenv_conjecture`: a knot has exactly one sequence of
unreduced symmetrically coloured invariants, and after any twist by the powers of a unit this
sequence has a recursion in `q ^ (2 n)` that is primitive over `ℤ[a^±1, q^±1]` and holds at every
`n`, hence a Q-deformed A-polynomial.
-/

noncomputable section

-- the iterated Laurent and polynomial rings need one more step of pending instance search
set_option maxSynthPendingDepth 4

open scoped Manifold LaurentPolynomial
open Polynomial QHolonomic QuantumGroup

namespace Homfly.SymColour

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : ℕ → AQField}

/-- A knot has exactly one sequence of unreduced symmetrically coloured invariants. -/
theorem existsUnique_isSymmetricColouredHomfly (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃! P, IsSymmetricColouredHomfly K P := by
  obtain ⟨P, hP⟩ := exists_isSymmetricColouredHomfly K
  refine ⟨P, hP, fun P' hP' => funext fun r => ?_⟩
  obtain ⟨L₁, h₁, hs₁, hy₁⟩ := hP r
  obtain ⟨L₂, h₂, hs₂, hy₂⟩ := hP' r
  exact isSatelliteValue_unique h₂ h₁ (hs₂ 0 L₂ rfl rfl) (hs₁ 0 L₁ rfl rfl) hy₂ hy₁

/-- The unreduced invariants are the coloured sums of one word of writhe zero. -/
theorem exists_word_eq_colouredSum (hP : IsSymmetricColouredHomfly K P) :
    ∃ (k : ℕ) (w : List (Fin (k - 1) × Bool)), 0 < k ∧
      (∀ i j : Fin k, (Braid.strandPerm w).SameCycle i j) ∧ QuantumInvariant.wordWrithe w = 0 ∧
        ∀ r, P r = colouredSum AQField.q AQField.a r w := by
  obtain ⟨k, w, e, hk, hfc, hcyc, hw⟩ :=
    exists_word_of_framing_eq_zero ⟨K.toSphere, fun _ => 0⟩ rfl
  refine ⟨k, w, hk, hcyc, hw, fun r => ?_⟩
  obtain ⟨L', hL, hsl, hy⟩ := hP r
  exact isSatelliteValue_eq_colouredSum hL (hsl 0 L' rfl rfl) hfc hcyc hw hy

/-- The invariants twisted by the powers of a unit satisfy a nonzero recursion in the powers of
`q²`. -/
theorem exists_recursion_twist (hP : IsSymmetricColouredHomfly K P) (u : AQFieldˣ) :
    ∃ β : AQField[X][X], β ≠ 0 ∧
      QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) (fun n => (u : AQField) ^ n * P n) β := by
  obtain ⟨k, w, -, -, -, hval⟩ := exists_word_eq_colouredSum hP
  have hφ : IsQProperOne AQField.q fun z : ℤ => ((u ^ z : AQFieldˣ) : AQField) :=
    isQProperOne_of_quasiperiodic _ _ fun j => ⟨((u ^ j : AQFieldˣ) : AQField), fun z => by
      rw [zpow_add, Units.val_mul, mul_comm]⟩
  obtain ⟨F, hF, hFv⟩ :=
    exists_isQMultisum_colouredSum_mul (a := AQField.a) independent_units w hφ
  obtain ⟨d, c, ⟨i, hi⟩, hc⟩ := exists_recurrence_subfield (K₀ := AQField)
    (show HasGrowth AQField.q 1 F by simpa using hF.hasGrowth) two_ne_zero
    (q := (AQField.q : AQField) ^ 2) (by simp) (fun n => (u : AQField) ^ n * P n)
    (fun n => by simp [hFv, hval, mul_comm])
  refine ⟨∑ i : Fin (d + 1), monomial (i : ℕ) (c i), fun h0 => hi ?_, fun n => ?_⟩
  · simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using
      congrArg (fun p => coeff p (i : ℕ)) h0
  · rw [← hc n]
    have hadd : ∀ p p' : AQField[X][X],
        opValue ((AQField.q : AQField) ^ 2) (fun n => (u : AQField) ^ n * P n) n (p + p') =
          opValue ((AQField.q : AQField) ^ 2) (fun n => (u : AQField) ^ n * P n) n p +
            opValue ((AQField.q : AQField) ^ 2) (fun n => (u : AQField) ^ n * P n) n p' :=
      fun p p' => sum_add_index p p' _ (fun _ => by simp) fun _ _ _ => by
        rw [eval_add, add_smul]
    refine (map_sum (AddMonoidHom.mk'
      (opValue ((AQField.q : AQField) ^ 2) (fun n => (u : AQField) ^ n * P n) n) hadd) _ _).trans
        (Finset.sum_congr rfl fun j _ => ?_)
    simp [opValue, sum_monomial_index, smul_eq_mul]

/-- The invariants of `S^r` and `S^(N - r)` agree at `a = q ^ (-N)` for large even `N`. -/
theorem exists_specialises_reflect_unreduced (hP : IsSymmetricColouredHomfly K P) (r : ℕ) :
    ∃ B : ℕ, ∀ N : ℕ, B < N → Even N → ∃ y,
      Specialises (powHom (negInvPow N) (-(N : ℤ))) (P r) y ∧
        Specialises (powHom (negInvPow N) (-(N : ℤ))) (P (N - r)) y := by
  refine ⟨r, fun N hN heven => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have heven' : Even ((n + 1 : ℕ) : ℤ) := by exact_mod_cast heven
  obtain ⟨y, hy⟩ := QuantumInvariant.exists_isLinkValue (CartanDatum.typeA n)
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (CartanDatum.isFiniteType_typeA n)
    (QuantumInvariant.not_isOfFinOrder_of_transcendental _ transcendental_t.1)
    ⟨K.toSphere, fun _ => 0⟩ (fun _ i => if (i : ℕ) + 1 = r then (1 : ℤ) else 0)
    fun _ i => by simp only; split_ifs <;> omega
  obtain ⟨L₁, hL₁, hs₁, hy₁⟩ := hP r
  obtain ⟨L₂, hL₂, hs₂, hy₂⟩ := hP (n + 1 - r)
  exact ⟨y, specialises_row_of_column hL₁ (hs₁ 0 L₁ rfl rfl) hy₁ heven' (by omega) hy,
    specialises_row_of_column hL₂ (hs₂ 0 L₂ rfl rfl) hy₂ heven' (Nat.sub_le _ _)
      (isLinkValue_column_reflect (r' := n + 1 - r) (by omega) hy)⟩

/-- An eventual recursion in `q ^ (2 n)` of the twisted invariants holds at every `n`. -/
theorem isRecursion_twist_of_eventually (hP : IsSymmetricColouredHomfly K P) (u : AQFieldˣ)
    {β : AQField[X][X]} {n₀ : ℕ}
    (h : ∀ n, n₀ ≤ n →
      opValue ((AQField.q : AQField) ^ 2) (fun n => (u : AQField) ^ n * P n) n β = 0) :
    QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) (fun n => (u : AQField) ^ n * P n) β := by
  let α : AQField[X][X] :=
    ∑ i ∈ β.support, monomial i (C ((u : AQField) ^ i) * (β.coeff i).comp (X ^ 2))
  have key : ∀ n, (u : AQField) ^ n * opValue (AQField.q : AQField) P n α =
      opValue ((AQField.q : AQField) ^ 2) (fun n => (u : AQField) ^ n * P n) n β := by
    intro n
    have hadd : ∀ p p' : AQField[X][X], opValue (AQField.q : AQField) P n (p + p') =
        opValue (AQField.q : AQField) P n p + opValue (AQField.q : AQField) P n p' :=
      fun p p' => sum_add_index p p' _ (fun _ => by simp) fun _ _ _ => by rw [eval_add, add_smul]
    rw [show opValue (AQField.q : AQField) P n α = _ from
      map_sum (AddMonoidHom.mk' (opValue (AQField.q : AQField) P n) hadd) _ _, Finset.mul_sum]
    conv_rhs => rw [opValue, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [AddMonoidHom.mk'_apply, opValue, smul_eq_mul]
    rw [sum_monomial_index _ _ (by simp), eval_mul, eval_C, eval_comp, eval_pow, eval_X,
      ← pow_mul, ← pow_mul, mul_comm 2 n, pow_add (u : AQField)]
    ring
  have hα : QHolonomic.IsRecursion (AQField.q : AQField) P α :=
    isRecursion_of_eventually (fun N hN => transcendental_negInvPow hN)
      (exists_specialises_reflect_unreduced hP) (n₀ := n₀) fun n hn =>
        (mul_eq_zero.1 ((key n).trans (h n hn))).resolve_left (pow_ne_zero _ u.ne_zero)
  exact isRecursion_iff.2 fun n => by rw [← key, isRecursion_iff.1 hα, mul_zero]

/-- **The Q-deformed A-polynomial exists** for every knot and every twist by the powers of a
unit. -/
theorem exists_isQDeformedAPolynomial (hP : IsSymmetricColouredHomfly K P) (u : AQFieldˣ) :
    ∃ A, IsQDeformedAPolynomial (fun n => (u : AQField) ^ n * P n) A := by
  classical
  let := laurentToAQField.toAlgebra
  have := isFractionRing_laurentToAQField
  have := uniqueFactorizationMonoid_laurent
  obtain ⟨β₀, h₀, hrec₀⟩ := exists_recursion_twist hP u
  have hex : ∃ m, ∃ β : AQField[X][X], β ≠ 0 ∧ QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2)
      (fun n => (u : AQField) ^ n * P n) β ∧ β.natDegree = m :=
    ⟨_, β₀, h₀, hrec₀, rfl⟩
  obtain ⟨β, hβ, hrec, hdeg⟩ := Nat.find_spec hex
  obtain ⟨c, γ, hc, hγ, rfl⟩ := exists_isPrimitive (R := ℤ[T;T⁻¹][T;T⁻¹]) hβ
  have hinj : Function.Injective fun n : ℕ => ((AQField.q : AQField) ^ 2) ^ n := fun m n h => by
    simp only [← pow_mul] at h
    have := pow_q_injective h
    omega
  obtain ⟨n₀, hev⟩ := eventually_of_C_mul hinj hc hrec
  refine ⟨_, γ, hγ, isRecursion_twist_of_eventually hP u hev, fun δ hδ hδrec => ?_, rfl⟩
  calc γ.natDegree = (opMap ℤ[T;T⁻¹][T;T⁻¹] AQField γ).natDegree :=
        (natDegree_map_eq_of_injective (map_injective _ laurentToAQField_injective) γ).symm
    _ = _ := (natDegree_C_mul hc).symm
    _ ≤ δ.natDegree := hdeg.trans_le (Nat.find_le ⟨δ, hδ, hδrec, rfl⟩)

end Homfly.SymColour

end
