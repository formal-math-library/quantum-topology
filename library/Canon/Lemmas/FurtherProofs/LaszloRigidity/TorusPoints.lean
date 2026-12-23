/-
The representations on a torus of monomial representations.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.TorusPeriods

/-!
# The monomial representations are one torus

Two irreducible representations that rotate the coordinate lines by the exponent sum of one
generator lie on one torus, up to twists and conjugations with diagonal matrices.

## Main results

* `LaszloRigidity.exists_eq_smul_of_isMonomial`: the other generator of the handle has one value.
* `LaszloRigidity.exists_torusRep_eq`: the torus contains all monomial representations.
-/

open Complex FlatConnection Function Matrix QuantumRep.SUn Set
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups Real commutatorElement

noncomputable section

namespace LaszloRigidity

variable {g n : ℕ} [NeZero n] {x : Fin g × Fin 2}

/-- Two special unitary matrices that permute the coordinate lines in the same way differ by phases
with sum zero. -/
theorem exists_phaseMatrix_mul_eq {A B : specialUnitaryGroup (Fin n) ℂ} {s : Equiv.Perm (Fin n)}
    (hA : ∀ i j, i ≠ s j → A.1 i j = 0) (hB : ∀ i j, i ≠ s j → B.1 i j = 0) :
    ∃ u : Fin n → ℝ, ∑ j, u j = 0 ∧ B.1 = phaseMatrix u * A.1 := by
  set D : specialUnitaryGroup (Fin n) ℂ := B * A⁻¹
  obtain ⟨b, hb⟩ : ∃ b : Fin n → ℂ, D.1 = Matrix.diagonal b := ⟨fun i => D.1 i i, by
    ext i k
    rcases eq_or_ne i k with rfl | hik
    · rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ hik]
    refine (Matrix.mul_apply).trans (Finset.sum_eq_zero fun m _ => ?_)
    by_cases hi : i = s m
    · exact mul_eq_zero_of_right _ ((congrArg star (hA k m (hi ▸ hik.symm))).trans (star_zero ℂ))
    · exact mul_eq_zero_of_left (hB i m hi) _⟩
  have he : ∀ i, exp (arg (b i) * I) = b i := fun i => by
    have h1 := congrFun (congrFun (su_mul_star D) i) i
    rw [hb, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq,
      one_apply_eq, Pi.star_apply, Complex.star_def, mul_conj, ofReal_eq_one, normSq_eq_norm_sq,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h1
    conv_rhs => rw [← norm_mul_exp_arg_mul_I (b i), h1, ofReal_one, one_mul]
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 (show exp ((∑ i, arg (b i) : ℝ) * I) = 1 by
    have h1 : D.1.det = 1 := D.2.2
    rw [hb, det_diagonal] at h1
    rw [ofReal_sum, Finset.sum_mul, exp_sum]
    simp only [he]
    exact h1)
  refine ⟨fun i => arg (b i) - if i = 0 then ∑ i, arg (b i) else 0, by simp, ?_⟩
  have h1 : B.1 = D.1 * A.1 := congrArg Subtype.val (inv_mul_cancel_right B A).symm
  rw [h1, hb, phaseMatrix]
  congr 2
  funext i
  rw [ofReal_sub, sub_mul, exp_sub, he]
  split_ifs
  · rw [hm, exp_int_mul_two_pi_mul_I, div_one]
  · simp

variable {d : ZMod n} {ρ₀ ρ : IrreducibleRep g n d}

/-- The values at the generators have the pattern of the rotations. -/
theorem tuple_apply_eq_zero (hρ : IsMonomial ρ (rotationHom n x)) (y : Fin g × Fin 2) {i j : Fin n}
    (hij : i ≠ rotationHom n x (PresentedGroup.of y) j) : (tuple ρ y).1 i j = 0 := by
  have h1 := hρ (FreeGroup.of y) i j hij
  rwa [← values_tuple] at h1

/-- The values at the other generators are diagonal. -/
theorem tuple_eq_diagonal (hρ : IsMonomial ρ (rotationHom n x)) {y : Fin g × Fin 2} (hy : y ≠ x) :
    (tuple ρ y).1 = diagonal fun i => (tuple ρ y).1 i i := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ hij, tuple_apply_eq_zero hρ y (by
      rwa [rotationHom_of_ne hy, Equiv.Perm.one_apply])]

omit [NeZero n] in
/-- Special unitary matrices that are diagonal commute. -/
theorem commute_of_eq_diagonal {A B : specialUnitaryGroup (Fin n) ℂ} {a b : Fin n → ℂ}
    (hA : A.1 = diagonal a) (hB : B.1 = diagonal b) : Commute A B :=
  Subtype.ext (by
    show A.1 * B.1 = B.1 * A.1
    rw [hA, hB]
    exact commute_diagonal _ _)

/-- The commutator of the partner of the rotating generator with this generator. -/
theorem exists_commutator_eq (x : Fin g × Fin 2) (d : ZMod n) {y : Fin g × Fin 2} (hy : y.1 = x.1)
    (hyx : y ≠ x) : ∃ z ∈ Subgroup.center (specialUnitaryGroup (Fin n) ℂ),
      ∀ ρ : IrreducibleRep g n d, IsMonomial ρ (rotationHom n x) →
        tuple ρ y * tuple ρ x = z * (tuple ρ x * tuple ρ y) := by
  have h0 : ∀ ρ : IrreducibleRep g n d, IsMonomial ρ (rotationHom n x) →
      ⁅tuple ρ (x.1, 0), tuple ρ (x.1, 1)⁆ = (specialUnitaryCentre n d).1 := fun ρ hρ => by
    rw [← lift_tuple ρ, map_surfaceWord_eq_commutator _ x.1 fun i hi => ?_, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact commute_of_eq_diagonal (tuple_eq_diagonal hρ fun h => hi (congrArg Prod.fst h))
      (tuple_eq_diagonal hρ fun h => hi (congrArg Prod.fst h))
  have h1 : ∀ {a b c : specialUnitaryGroup (Fin n) ℂ}, ⁅a, b⁆ = c → a * b = c * (b * a) := by
    rintro a b _ rfl
    rw [commutatorElement_def]
    group
  obtain ⟨k, s⟩ := x
  obtain ⟨_, t⟩ := y
  obtain rfl : _ = k := hy
  fin_cases s <;> fin_cases t
  · exact absurd rfl hyx
  · exact ⟨_, inv_mem (specialUnitaryCentre n d).2, fun ρ hρ =>
      eq_inv_mul_iff_mul_eq.2 (h1 (h0 ρ hρ)).symm⟩
  · exact ⟨_, (specialUnitaryCentre n d).2, fun ρ hρ => h1 (h0 ρ hρ)⟩
  · exact absurd rfl hyx

/-- **The partner of the rotating generator** has one value up to roots of unity. -/
theorem exists_eq_smul_of_isMonomial (hρ₀ : IsMonomial ρ₀ (rotationHom n x))
    (hρ : IsMonomial ρ (rotationHom n x)) {y : Fin g × Fin 2} (hy : y.1 = x.1) (hyx : y ≠ x) :
    ∃ m : ℤ, (tuple ρ y).1 = exp ((2 * π * (m / n) : ℝ) * I) • (tuple ρ₀ y).1 := by
  obtain ⟨z, hz, h0⟩ := exists_commutator_eq x d hy hyx
  obtain ⟨u, -, hu⟩ := exists_phaseMatrix_mul_eq (A := tuple ρ₀ x) (B := tuple ρ x)
    (fun i j => tuple_apply_eq_zero hρ₀ x) fun i j => tuple_apply_eq_zero hρ x
  set E := tuple ρ y * (tuple ρ₀ y)⁻¹
  have hE : E.1 = diagonal fun i => (tuple ρ y).1 i i * star ((tuple ρ₀ y).1 i i) := by
    show (tuple ρ y).1 * star (tuple ρ₀ y).1 = _
    rw [tuple_eq_diagonal hρ hyx, tuple_eq_diagonal hρ₀ hyx, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal]
    simp
  -- the quotient of the two values commutes with the rotating generator
  have h1 : tuple ρ₀ y * tuple ρ x = z * (tuple ρ x * tuple ρ₀ y) := by
    have h2 : Commute (tuple ρ₀ y) (tuple ρ x * (tuple ρ₀ x)⁻¹) :=
      commute_of_eq_diagonal (b := fun i => exp (u i * I)) (tuple_eq_diagonal hρ₀ hyx) (by
        show (tuple ρ x).1 * ((tuple ρ₀ x)⁻¹).1 = _
        rw [hu, mul_assoc]
        exact (congrArg _ (congrArg Subtype.val (mul_inv_cancel (tuple ρ₀ x)))).trans (mul_one _))
    calc tuple ρ₀ y * tuple ρ x = tuple ρ₀ y * (tuple ρ x * (tuple ρ₀ x)⁻¹) * tuple ρ₀ x := by group
      _ = tuple ρ x * (tuple ρ₀ x)⁻¹ * (tuple ρ₀ y * tuple ρ₀ x) := by rw [h2.eq, mul_assoc]
      _ = tuple ρ x * (tuple ρ₀ x)⁻¹ * z * (tuple ρ₀ x * tuple ρ₀ y) := by
        rw [h0 ρ₀ hρ₀, mul_assoc (_ * _) z]
      _ = z * (tuple ρ x * tuple ρ₀ y) := by
        rw [Subgroup.mem_center_iff.1 hz]
        group
  have h2 : Commute (tuple ρ x) E := by
    refine mul_left_cancel (a := z) (mul_right_cancel (b := tuple ρ₀ y) ?_)
    calc z * (tuple ρ x * E) * tuple ρ₀ y = z * (tuple ρ x * tuple ρ y) := by
          simp only [E]
          group
      _ = E * (tuple ρ₀ y * tuple ρ x) := by
        rw [← h0 ρ hρ]
        simp only [E]
        group
      _ = E * z * tuple ρ x * tuple ρ₀ y := by
        rw [h1]
        group
      _ = z * (E * tuple ρ x) * tuple ρ₀ y := by rw [Subgroup.mem_center_iff.1 hz E, mul_assoc z]
  obtain ⟨μ, hμ⟩ := exists_eq_smul_one (isIrreducible_tuple ρ) (Y := E.1) fun z => by
    rcases eq_or_ne z x with rfl | hz
    · exact congrArg Subtype.val h2.eq
    · exact congrArg Subtype.val (commute_of_eq_diagonal (tuple_eq_diagonal hρ hz) hE).eq
  have h3 : E.1.det = 1 := E.2.2
  rw [hμ, det_smul, det_one, mul_one, Fintype.card_fin] at h3
  obtain ⟨m, -, hm⟩ := (isPrimitiveRoot_exp n (NeZero.ne n)).eq_pow_of_pow_eq_one h3
  refine ⟨m, ?_⟩
  have h4 : (tuple ρ y).1 = E.1 * (tuple ρ₀ y).1 :=
    congrArg Subtype.val (inv_mul_cancel_right (tuple ρ y) (tuple ρ₀ y)).symm
  rw [h4, hμ, smul_mul_assoc, one_mul, ← hm, ← exp_nat_mul]
  congr 2
  push_cast
  ring

/-- **All monomial representations lie on one torus**, up to twists and conjugations with diagonal
matrices. -/
theorem exists_torusRep_eq {ι : RelatorGroup g →* SL(2, ℝ)} (h : IsProperCocompact ι)
    (hρ₀ : IsMonomial ρ₀ (rotationHom n x)) (hρ : IsMonomial ρ (rotationHom n x)) :
    ∃ (q : permutedForms ι (rotationHom n x)) (χ : Fin g × Fin 2 → ZMod n) (κ : Fin n → ℝ)
      (hκ : ∑ j, κ j = 0), IsIrreducible (torusTuple ρ₀ q) ∧
        torusRep ρ₀ q = conjugate ⟨phaseMatrix κ, phaseMatrix_mem hκ⟩ (twistRep χ ρ) := by
  classical
  choose u hu hρu using fun y => exists_phaseMatrix_mul_eq (A := tuple ρ₀ y) (B := tuple ρ y)
    (fun i j => tuple_apply_eq_zero hρ₀ y) fun i j => tuple_apply_eq_zero hρ y
  have hm : ∀ y : Fin g × Fin 2, ∃ m : ℤ, y.1 = x.1 ∧ y ≠ x →
      ∀ i j, (tuple ρ y).1 i j = exp ((2 * π * (m / n) : ℝ) * I) * (tuple ρ₀ y).1 i j := fun y => by
    by_cases hy : y.1 = x.1 ∧ y ≠ x
    swap
    · exact ⟨0, fun h => absurd h hy⟩
    obtain ⟨a, ha⟩ := exists_eq_smul_of_isMonomial hρ₀ hρ hy.1 hy.2
    exact ⟨a, fun _ i j => by rw [ha, Matrix.smul_apply, smul_eq_mul]⟩
  choose m hm using hm
  obtain ⟨θ, hθ, hθm⟩ := exists_cocycle (rotationHom n x)
    (fun y => if y.1 = x.1 ∧ y ≠ x then 0 else u y) fun i => by
      have h1 : ∀ y : Fin g × Fin 2, y.1 = x.1 → y ≠ x →
          (⟨.ofAdd (if y.1 = x.1 ∧ y ≠ x then 0 else u y), rotationHom n x (PresentedGroup.of y)⟩ :
            Multiplicative (Fin n → ℝ) ⋊[permuteVector n] Equiv.Perm (Fin n)) = 1 :=
        fun y h1 h2 => SemidirectProduct.ext (by rw [if_pos ⟨h1, h2⟩]; rfl) (rotationHom_of_ne h2)
      by_cases hi : i = x.1
      · by_cases h0 : (i, 0) = x
        · rw [h1 (i, 1) hi (by simp [← h0])]
          exact Commute.one_right _
        · rw [h1 (i, 0) hi h0]
          exact Commute.one_left _
      · have h2 : ∀ s, (i, s) ≠ x := fun s h => hi (congrArg Prod.fst h)
        rw [rotationHom_of_ne (h2 0), rotationHom_of_ne (h2 1)]
        exact SemidirectProduct.ext (by simp [mul_comm]) rfl
  obtain ⟨q, δ, hq⟩ := exists_formPhase_eq h (sum_cocycle_eq_zero hθm fun y => by
    rw [hθ]
    split_ifs
    exacts [Finset.sum_const_zero, hu y]) hθm
  obtain ⟨χ, κ, hκ, h1⟩ := exists_tuple_conjugate_twistRep (ρ := ρ) (a := torusTuple ρ₀ q)
    (M := fun y => if y.1 = x.1 ∧ y ≠ x then -m y else 0) (δ := fun j => δ j / (2 * π))
    fun y i j => by
      by_cases hij : i = rotationHom n x (PresentedGroup.of y) j
      swap
      · rw [tuple_apply_eq_zero hρ y hij, torusTuple_apply, tuple_apply_eq_zero hρ₀ y hij, mul_zero,
          mul_zero]
      subst hij
      rw [torusTuple_apply, hq, hθ]
      split_ifs with hy
      · rw [hm y hy, ← mul_assoc, ← exp_add]
        congr 2
        push_cast
        field_simp
        simp
      · rw [hρu, phaseMatrix, diagonal_mul, ← mul_assoc, ← exp_add]
        congr 2
        push_cast
        field_simp
        ring
  exact ⟨q, χ, κ, hκ, h1 ▸ isIrreducible_tuple _, torusRep_eq hρ₀ h1⟩

end LaszloRigidity

end
