/-
Reduced invariants of a knot coloured by symmetric powers.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.Duality
import Canon.Lemmas.Homfly.SymmetricColoured.RecursionAlgebra
import Canon.Lemmas.Homfly.SymmetricColoured.Transpose
import Canon.Lemmas.QHolonomic.Action
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# The reduced invariants coloured by symmetric powers

The reduced invariant of `S^r` is the quotient of `colouredSum q a r` of a word of writhe zero by
that of the unknot, it has the quotient of the invariants of `sl_N` as value at `a = q ^ N`, and
these values determine it.  It is `1` for `r = 0` and for the unknot, and the sequence satisfies
a recursion that is not zero.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.existsUnique_isReduced`: existence and uniqueness;
* `Homfly.SymColour.specialises_reduced`: the specialisation;
* `Homfly.SymColour.exists_recursion_reduced`: a recursion;
* `Homfly.SymColour.recursionIdeal_ne_bot_of_isRecursion`: so the annihilator is not zero.
-/

noncomputable section

open QuantumGroup QuantumInvariant Braid
open scoped Manifold

namespace Homfly.SymColour

/-- The value of a sum over the rows at the colour zero. -/
theorem colouredSum_zero {K : Type*} [Field K] {v : Kˣ} (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1)
    (a : Kˣ) {k : ℕ} (w : List (Fin (k - 1) × Bool)) : colouredSum v a 0 w = 1 := by
  classical
  have hrows : rowVectors k (k * 0) = {(0 : Fin k → ℕ)} := by
    ext l
    simp only [rowVectors, mul_zero, Finset.piAntidiag_zero, Finset.mem_filter,
      Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    exact antitone_const
  have hext : extendRows (0 : Fin k → ℕ) = 0 := by
    funext i
    simp [extendRows]
  have hsite : ∀ l : Fin (k - 1) × Bool,
      symSite v l (Finsupp.single 0 1) = Finsupp.single 0 (1 : K) := by
    rintro ⟨i, b⟩
    rw [symSite, Finsupp.linearCombination_single, one_smul]
    cases b <;>
      simp [symBraid, symBraidInv]
  have hword : ∀ w : List (Fin (k - 1) × Bool),
      symWord v w (Finsupp.single 0 1) = Finsupp.single 0 (1 : K) := by
    intro w
    induction w with
    | nil => rfl
    | cons l w ih => rw [symWord, LinearMap.comp_apply, hsite, ih]
  have hcontent : content (fun _ : Fin k => (0 : ℤ)) = 0 := by
    ext i
    simp [content]
  have hstates : contentStates k 0 (0 : ℕ →₀ ℕ) = {(0 : Fin k → ℕ →₀ ℕ)} := by
    simp [contentStates, Finset.piAntidiag_zero, Finset.filter_singleton]
  have htrace : weightTraceInt v 0 w (fun _ : Fin k => (0 : ℤ)) = 1 := by
    rw [weightTraceInt, if_pos fun _ => le_rfl, hcontent, weightTrace, hstates,
      Finset.sum_singleton, hword, Finsupp.single_eq_same]
  have halt : alternatingTrace v 0 w k 0 = 1 := by
    rw [alternatingTrace, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simpa using htrace
    · intro σ _ hσ
      obtain ⟨i, hi⟩ : ∃ i, σ i < i := by
        by_contra h
        exact hσ (Equiv.ext fun i => perm_eq_of_forall_le σ (r := 0)
          (fun j _ => not_lt.1 fun hj => h ⟨j, hj⟩) i (Nat.zero_le _))
      rw [weightTraceInt, if_neg, mul_zero]
      intro h
      have h1 := h i
      have h2 : (σ i : ℕ) < i := hi
      simp only [Pi.zero_apply, Nat.cast_zero, zero_add] at h1
      omega
    · simp
  have hdim : colourDim v a k 0 = 1 := by
    rw [colourDim]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Pi.zero_apply, Finset.prod_range_zero, mul_one]
    refine Finset.prod_eq_one fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    rw [Pi.zero_apply, show ((0 : ℕ) : ℤ) - (0 : ℕ) + j - i = (j : ℤ) - i by simp,
      div_self (qInt_ne_zero_of_zpow hv (by omega))]
  rw [colouredSum, hrows, Finset.sum_singleton, hext, halt, hdim, one_mul]

/-- A monomial in `a` and `q` is `1` only for the exponents zero. -/
theorem independent_units (i j : ℤ) (h : i ≠ 0 ∨ j ≠ 0) :
    AQField.a ^ i * AQField.q ^ j ≠ 1 := by
  intro he
  have ht := not_isOfFinOrder_of_transcendental (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
    transcendental_t.1
  have hg : ∀ g : ℤ, g * i + j = 0 := fun g => by
    by_contra hne
    have h1 := specialises_zpow_mul (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) g i j
    rw [he, Units.val_one] at h1
    have h2 := Units.val_eq_one.1 (h1.unique Specialises.one)
    exact ht (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, hne, h2⟩)
  have h0 := hg 0
  have h1 := hg 1
  omega

/-- The powers of `q` differ. -/
theorem pow_q_injective : Function.Injective fun n : ℕ => (AQField.q : AQField) ^ n := by
  intro m n h
  by_contra hne
  refine independent_units 0 ((m : ℤ) - n) (Or.inr (by omega)) ?_
  rw [zpow_zero, one_mul, zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_one]
  exact Units.ext (by simpa using h)

/-- The value of the unknot is not zero. -/
theorem symmetricUnknotValue_ne_zero (r : ℕ) : symmetricUnknotValue r ≠ 0 := by
  obtain ⟨z, hz, h⟩ := specialises_unknotValue
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
    (not_isOfFinOrder_of_transcendental _ transcendental_t.1) (g := 1) (r := r)
    (fun i _ => by omega)
  exact h.ne_zero hz

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : ℕ → AQField}

/-- A knot has exactly one sequence of reduced invariants. -/
theorem existsUnique_isReduced (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃! P, IsReducedSymmetricColouredHomfly K P := by
  obtain ⟨P, hP⟩ := exists_isSymmetricColouredHomfly K
  have hU := symmetricUnknotValue_ne_zero
  refine ⟨fun r => P r / symmetricUnknotValue r, ?_, fun P' hP' => funext fun r => ?_⟩
  · simpa only [IsReducedSymmetricColouredHomfly, div_mul_cancel₀ _ (hU _)] using hP
  · obtain ⟨L₁, h₁, hs₁, hy₁⟩ := hP r
    obtain ⟨L₂, h₂, hs₂, hy₂⟩ := hP' r
    rw [eq_div_iff (hU r)]
    exact isSatelliteValue_unique h₂ h₁ (hs₂ 0 L₂ rfl rfl) (hs₁ 0 L₁ rfl rfl) hy₂ hy₁

/-- The reduced invariants on a word of writhe zero. -/
theorem reduced_eq_colouredSum_div (hP : IsReducedSymmetricColouredHomfly K P) {k : ℕ}
    {w : List (Fin (k - 1) × Bool)} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hfc : Braid.IsFramedClosure w ⟨K.toSphere, fun _ => 0⟩ e)
    (hcyc : ∀ i j : Fin k, (Braid.strandPerm w).SameCycle i j) (hw : wordWrithe w = 0) (r : ℕ) :
    P r = colouredSum AQField.q AQField.a r w / colourDim AQField.q AQField.a 1 fun _ => r := by
  obtain ⟨L', hL, hsl, hy⟩ := hP r
  rw [colourDim_eq_symmetricUnknotValue, eq_div_iff (symmetricUnknotValue_ne_zero r),
    ← isSatelliteValue_eq_colouredSum hL (hsl 0 L' rfl rfl) hfc hcyc hw hy]

/-- The invariant of `S^0` is one. -/
theorem reduced_zero (hP : IsReducedSymmetricColouredHomfly K P) : P 0 = 1 := by
  obtain ⟨k, w, e, -, hfc, hcyc, hw⟩ :=
    exists_word_of_framing_eq_zero ⟨K.toSphere, fun _ => 0⟩ rfl
  have h1 : ∀ n : ℤ, n ≠ 0 → AQField.q ^ n ≠ 1 := fun n hn => by
    simpa using independent_units 0 n (Or.inr hn)
  rw [reduced_eq_colouredSum_div hP hfc hcyc hw, colouredSum_zero h1,
    colourDim_eq_symmetricUnknotValue]
  simp [symmetricUnknotValue]

/-- The invariants of a knot isotopic to the unknot are one. -/
theorem reduced_eq_one (hP : IsReducedSymmetricColouredHomfly K P)
    (hK : K.IsotopicB Knot.unknot) (r : ℕ) : P r = 1 := by
  obtain ⟨f, L₀, hf, hiso, he, hfr⟩ := Braid.isFramedClosure_nil_unknot
  have hfc : Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool)) ⟨K.toSphere, fun _ => 0⟩
      (fun _ => ReshetikhinTuraev.Component.mk [] 0) :=
    ⟨f, L₀, hf, hK.toSphere.trans hiso, he, hfr⟩
  rw [reduced_eq_colouredSum_div hP hfc (fun i j => by rw [Subsingleton.elim i j])
    (by simp [wordWrithe, ← FreeGroup.one_eq_mk]), colouredSum_nil,
    colourDim_eq_symmetricUnknotValue, div_self (symmetricUnknotValue_ne_zero r)]

/-- The reduced invariant at `a = q ^ N` is the quotient of the invariants of `sl_N`. -/
theorem specialises_reduced (hP : IsReducedSymmetricColouredHomfly K P) {n r : ℕ}
    {y y₀ : RatFunc ℚ}
    (hy : IsLinkValue (CartanDatum.typeA n) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
      ⟨K.toSphere, fun _ => 0⟩ (fun _ j => if (j : ℕ) = 0 then (r : ℤ) else 0) y)
    (hy₀ : IsLinkValue (CartanDatum.typeA n) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
      ⟨Knot.unknot.toSphere, fun _ => 0⟩ (fun _ j => if (j : ℕ) = 0 then (r : ℤ) else 0) y₀) :
    Specialises (powHom (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (n + 1)) ((n + 1 : ℕ) : ℤ))
      (P r) (y / y₀) ∧ y₀ ≠ 0 := by
  rw [← weight_symmetricColour] at hy hy₀
  have hμ : (symmetricColour r).colLen 0 ≤ n + 1 :=
    (colLen_symmetricColour r).trans (Nat.le_add_left 1 n)
  obtain ⟨L, hL, hsl, hv⟩ := hP r
  obtain ⟨L₀, hL₀, hsl₀, hv₀⟩ := isSymmetricColouredHomfly_unknot r
  have h := specialises_linkValue hL (hsl 0 L rfl rfl) hv hμ rfl hy
  have h₀ := specialises_linkValue hL₀ (hsl₀ 0 L₀ rfl rfl) hv₀ hμ rfl hy₀
  have hu : ¬ IsOfFinOrder (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (n + 1)) :=
    fun h' => not_isOfFinOrder_of_transcendental _ transcendental_t.1
      (h'.of_pow (Nat.succ_ne_zero n))
  obtain ⟨z, hz, hz'⟩ := specialises_unknotValue _ hu (g := ((n + 1 : ℕ) : ℤ)) (r := r)
    (fun i _ => by omega)
  have hne : y₀ ≠ 0 := h₀.unique hz' ▸ hz
  have := h.div h₀ hne
  rw [mul_div_cancel_right₀ _ (symmetricUnknotValue_ne_zero r)] at this
  exact ⟨this, hne⟩

/-- The reduced invariants satisfy a recursion that is not zero. -/
theorem exists_recursion_reduced (hP : IsReducedSymmetricColouredHomfly K P) :
    ∃ α : Polynomial (Polynomial AQField),
      α ≠ 0 ∧ QHolonomic.IsRecursion (AQField.q : AQField) P α := by
  obtain ⟨k, w, e, -, hfc, hcyc, hw⟩ :=
    exists_word_of_framing_eq_zero ⟨K.toSphere, fun _ => 0⟩ rfl
  obtain ⟨d, c, ⟨i, hi⟩, hc⟩ := exists_recurrence_reducedColouredSum (K₀ := AQField)
    (a := AQField.a) (v := AQField.q) independent_units w one_ne_zero
    (q := (AQField.q : AQField)) (by simp) P
    (fun n => by simpa using reduced_eq_colouredSum_div hP hfc hcyc hw n)
  refine ⟨∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (c i), fun h0 => hi ?_,
    isRecursion_iff.2 fun n => ?_⟩
  · simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using
      congrArg (fun p => Polynomial.coeff p (i : ℕ)) h0
  · have hadd : ∀ p q, opValue (AQField.q : AQField) P n (p + q) =
        opValue (AQField.q : AQField) P n p + opValue (AQField.q : AQField) P n q := fun p q =>
      Polynomial.sum_add_index p q _ (fun _ => by simp) fun _ _ _ => by
        rw [Polynomial.eval_add, add_smul]
    have h0 : opValue (AQField.q : AQField) P n 0 = 0 := Polynomial.sum_zero_index _
    rw [← hc n]
    refine (map_sum (AddMonoidHom.mk' (opValue (AQField.q : AQField) P n) hadd) _ _).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    simp [opValue, Polynomial.sum_monomial_index, smul_eq_mul]

/-- A recursion that is not zero gives a nonzero element of the annihilator. -/
theorem recursionIdeal_ne_bot_of_isRecursion {R : Type*} [CommRing R] [IsDomain R] {q : R}
    (hq : Function.Injective fun n : ℕ => q ^ n) {f : ℕ → R} {α : Polynomial (Polynomial R)}
    (hα : α ≠ 0) (hrec : QHolonomic.IsRecursion q f α) :
    QHolonomic.recursionIdeal q (fun n : Unit → ℕ => f (n ())) ≠ ⊥ := by
  classical
  open QHolonomic.QWeylAlgebra in
  set X : QHolonomic.QWeylAlgebra R q Unit := α.sum fun i c =>
    Polynomial.aeval (Q q ()) c * E q () ^ i with hX
  have hval : ∀ (g : (Unit → ℕ) → R) (n : Unit → ℕ),
      QHolonomic.QWeylAlgebra.toEnd R q X g n =
        α.sum fun i c => c.eval (q ^ n ()) * g (n + Pi.single () i) := fun g n => by
    simp only [hX, Polynomial.sum, map_sum, map_mul, LinearMap.sum_apply, Finset.sum_apply,
      Module.End.mul_apply, QHolonomic.QWeylAlgebra.toEnd_aeval_Q_apply,
      QHolonomic.QWeylAlgebra.toEnd_E_pow_apply, smul_eq_mul]
  have hmem : X ∈ QHolonomic.recursionIdeal q fun n : Unit → ℕ => f (n ()) :=
    QHolonomic.mem_recursionIdeal.2 (funext fun n => by
      rw [hval]
      simpa using hrec (n ()))
  intro hbot
  rw [hbot, Ideal.mem_bot] at hmem
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 hα
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ : ∃ x ∈ Set.range (fun n : ℕ => q ^ n), (α.coeff i).eval x ≠ 0 := by
    by_contra h
    push Not at h
    exact Polynomial.mem_support_iff.1 hi (Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.infinite_range_of_injective hq).mono h))
  refine hN ?_
  have h := hval (fun m => if m () = N + i then 1 else 0) fun _ => N
  rw [hmem, map_zero, Polynomial.sum, Finset.sum_eq_single i] at h
  · simpa using h.symm
  · intro j _ hj
    simp [hj]
  · exact fun h' => absurd hi h'

/-- A unit of `ℚ[a, q]` is a nonzero rational constant. -/
theorem exists_eq_C_of_isUnit {r : MvPolynomial (Fin 2) ℚ} (h : IsUnit r) :
    ∃ c : ℚ, c ≠ 0 ∧ r = MvPolynomial.C c := by
  obtain ⟨c, hc, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 h
  exact ⟨c, hc.ne_zero, rfl⟩

end Homfly.SymColour
