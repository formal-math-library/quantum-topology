/-
A representation of a closed surface group by a Heisenberg pair on two handles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergExistence
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergPair

/-!
# A Heisenberg representation without curvature

Two matrices of `SU(N)` that commute up to a primitive root of unity, as values on two handles, are
an irreducible representation of the surface group.  The adjoint bundle of the representation is a
sum of flat line bundles, and only the multiples of the identity give a trivial one.

## Main definitions

* `LaszloVacuum.heisenbergTuple`: the values on the generators.
* `LaszloVacuum.heisenbergPhase`: the phases of the line bundles.

## Main results

* `LaszloVacuum.exists_isHeisenbergPair`: Heisenberg pairs exist.
* `LaszloVacuum.exists_tuple_eq_heisenbergTuple`: the representation.
* `LaszloVacuum.trace_conj_heisenbergTuple`: the adjoint action.
-/

open FlatConnection Matrix Module QuantumRep.SUn FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open scoped commutatorElement

noncomputable section

namespace LaszloVacuum

variable {g N : ℕ} {ω : ℂ} {A B : specialUnitaryGroup (Fin N) ℂ}

/-- Matrices that commute up to a primitive root of unity have no common invariant subspace. -/
theorem isIrreducible_of_mul_eq (hN : 0 < N) (hω : IsPrimitiveRoot ω N)
    (h : A.1 * B.1 = ω • (B.1 * A.1)) : IsIrreducible ![A, B] := by
  refine ⟨hN, fun W hW => ?_⟩
  have hA : ∀ v ∈ W, toLin' A.1 v ∈ W := hW 0
  have hB : ∀ v ∈ W, toLin' B.1 v ∈ W := hW 1
  have hinj : ∀ (C : specialUnitaryGroup (Fin N) ℂ) (hC : ∀ v ∈ W, toLin' C.1 v ∈ W),
      LinearMap.det ((toLin' C.1).restrict hC) ≠ 0 := fun C hC => by
    refine ((LinearMap.isUnit_iff_isUnit_det _).1 ((LinearMap.isUnit_iff_ker_eq_bot _).2
      (LinearMap.ker_eq_bot.2 fun v w hvw => ?_))).ne_zero
    have h1 := congrArg (fun v => star C.1 *ᵥ v) (congrArg Subtype.val hvw)
    simp only [LinearMap.coe_restrict_apply, toLin'_apply, mulVec_mulVec, su_star_mul,
      one_mulVec] at h1
    exact Subtype.ext h1
  have h1 : (toLin' A.1).restrict hA * (toLin' B.1).restrict hB =
      ω • ((toLin' B.1).restrict hB * (toLin' A.1).restrict hA) := LinearMap.ext fun v =>
    Subtype.ext <| by
      have h2 := congrArg (· *ᵥ v.1) h
      simpa [← mulVec_mulVec, smul_mulVec] using h2
  have h2 := congrArg LinearMap.det h1
  rw [map_mul, LinearMap.det_smul, map_mul, mul_comm (LinearMap.det ((toLin' B.1).restrict hB)),
    eq_comm, mul_eq_right₀ (mul_ne_zero (hinj A hA) (hinj B hB))] at h2
  have h3 := (hω.pow_eq_one_iff_dvd _).1 h2
  have h4 : finrank ℂ W ≤ N := by simpa using Submodule.finrank_le W
  rcases Nat.eq_zero_or_pos (finrank ℂ W) with h0 | h0
  · exact Or.inl (Submodule.finrank_eq_zero.1 h0)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (by
      simpa using le_antisymm h4 (Nat.le_of_dvd h0 h3)))

/-- **Heisenberg pairs exist** in every dimension. -/
theorem exists_isHeisenbergPair (hN : 0 < N) :
    ∃ (ω : ℂ) (A B : specialUnitaryGroup (Fin N) ℂ), IsHeisenbergPair ω A B := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨A, B, -, -, hAB⟩ := exists_clock_shift (1 : ZMod N)
  set ω : ℂ := Complex.exp ((2 * Real.pi * (1 : ZMod N).val / N : ℝ) * Complex.I) with hω
  have h1 : IsPrimitiveRoot ω N := by
    convert Complex.isPrimitiveRoot_exp_of_coprime (1 : ZMod N).val N hN.ne'
      (ZMod.val_coe_unit_coprime 1) using 2
    push_cast
    ring
  have h2 : A.1 * B.1 = ω • (B.1 * A.1) := by
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc] at hAB
    refine (congrArg Subtype.val hAB).trans ?_
    show ω • 1 * _ = _
    rw [smul_mul_assoc, one_mul]
    rfl
  exact ⟨ω, A, B, h1, h2, isIrreducible_of_mul_eq hN h1 h2⟩

/-- The values `A` and `B` on the first generators of two handles, and trivial values on the other
generators. -/
def heisenbergTuple (i₀ i₁ : Fin g) (A B : specialUnitaryGroup (Fin N) ℂ) : Tuple g N := fun x =>
  if x = (i₀, 0) then A else if x = (i₁, 0) then B else 1

/-- **A Heisenberg representation** of the surface group. -/
theorem exists_tuple_eq_heisenbergTuple {i₀ i₁ : Fin g} (hi : i₀ ≠ i₁)
    (h : IsHeisenbergPair ω A B) :
    ∃ ρ : IrreducibleRep g N 0, tuple ρ = heisenbergTuple i₀ i₁ A B := by
  refine exists_tuple_eq ⟨h.pos, fun W hW => h.isIrreducible.2 W fun x => ?_⟩ ?_
  · fin_cases x
    · simpa [heisenbergTuple] using hW (i₀, 0)
    · simpa [heisenbergTuple, hi.symm] using hW (i₁, 0)
  · rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn]
    refine (List.prod_eq_one fun x hx => ?_).trans (Subtype.ext ?_)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      simp [heisenbergTuple, map_commutatorElement]
    · show (1 : Matrix (Fin N) (Fin N) ℂ) = Complex.exp _ • 1
      simp

/-- The phases of the adjoint action of the Heisenberg representation on the multiples of
`AʲBᵏ`. -/
def heisenbergPhase (i₀ i₁ : Fin g) (u : Circle) (j k : ℕ) : RelatorGroup g →* Circle :=
  PresentedGroup.toGroup (f := fun x : Fin g × Fin 2 =>
    if x = (i₀, 0) then u ^ k else if x = (i₁, 0) then (u ^ j)⁻¹ else 1) (by
      rintro _ rfl
      exact Relator.map_surfaceWord_eq_one _)

/-- Only the multiples of the identity have trivial phases. -/
theorem heisenbergPhase_ne_one {i₀ i₁ : Fin g} (hi : i₀ ≠ i₁) {u : Circle}
    (hu : IsPrimitiveRoot u N) {j k : ℕ} (hj : j < N) (hk : k < N) (h : ¬(j = 0 ∧ k = 0)) :
    heisenbergPhase i₀ i₁ u j k ≠ 1 := fun h1 => by
  have h2 : ∀ x, heisenbergPhase i₀ i₁ u j k (PresentedGroup.of x) = 1 := fun x => by rw [h1]; rfl
  have h3 := h2 (i₀, 0)
  have h4 := h2 (i₁, 0)
  simp only [heisenbergPhase, PresentedGroup.toGroup.of, Prod.mk.injEq, hi.symm, if_true, if_false,
    false_and, inv_eq_one] at h3 h4
  exact h ⟨Nat.eq_zero_of_dvd_of_lt ((hu.pow_eq_one_iff_dvd _).1 h4) hj,
    Nat.eq_zero_of_dvd_of_lt ((hu.pow_eq_one_iff_dvd _).1 h3) hk⟩

/-- **The adjoint action of the Heisenberg representation** multiplies the coefficients of a matrix
with phases. -/
theorem trace_conj_heisenbergTuple {i₀ i₁ : Fin g} {u : Circle} (h : IsHeisenbergPair (u : ℂ) A B)
    (x : Fin g × Fin 2) (M : Matrix (Fin N) (Fin N) ℂ) (j k : ℕ) :
    ((heisenbergTuple i₀ i₁ A B x).1 * M * star (heisenbergTuple i₀ i₁ A B x).1 *
      star (A.1 ^ j * B.1 ^ k)).trace =
        heisenbergPhase i₀ i₁ u j k (PresentedGroup.of x) *
          (M * star (A.1 ^ j * B.1 ^ k)).trace := by
  have key : ∀ (C : specialUnitaryGroup (Fin N) ℂ) (v : Circle),
      A.1 ^ j * B.1 ^ k * C.1 = (v : ℂ)⁻¹ • (C.1 * (A.1 ^ j * B.1 ^ k)) →
      (C.1 * M * star C.1 * star (A.1 ^ j * B.1 ^ k)).trace =
        v * (M * star (A.1 ^ j * B.1 ^ k)).trace := fun C v hC => by
    have h1 : star C.1 * star (A.1 ^ j * B.1 ^ k) * C.1 =
        star (star C.1 * (A.1 ^ j * B.1 ^ k * C.1)) := by
      simp only [star_mul, star_star, mul_assoc]
    have h2 : star (v : ℂ)⁻¹ = v := by
      rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.star_def, Complex.conj_conj]
    rw [hC, mul_smul_comm, ← mul_assoc, su_star_mul, one_mul, star_smul, h2] at h1
    rw [mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, h1, mul_smul_comm, trace_smul, smul_eq_mul]
  have hu : ∀ n, (u : ℂ) ^ n ≠ 0 := fun n => pow_ne_zero n (Circle.coe_ne_zero u)
  simp only [heisenbergPhase, PresentedGroup.toGroup.of, heisenbergTuple]
  split_ifs with h1 h2
  · refine key A _ ?_
    rw [Circle.coe_pow, eq_inv_smul_iff₀ (hu k), mul_assoc, ← mul_smul_comm, ← h.mul_pow_eq,
      ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ']
  · refine key B _ ?_
    rw [Circle.coe_inv, inv_inv, Circle.coe_pow, mul_assoc, ← pow_succ, pow_succ', ← mul_assoc,
      h.pow_mul_eq, smul_mul_assoc, mul_assoc]
  · simp

/-- A matrix of trace zero is zero if all its other coefficients are. -/
theorem eq_zero_of_trace_eq_zero (h : IsHeisenbergPair ω A B) {M : Matrix (Fin N) (Fin N) ℂ}
    (h0 : M.trace = 0) (hM : ∀ j < N, ∀ k < N, ¬(j = 0 ∧ k = 0) →
      (M * star (A.1 ^ j * B.1 ^ k)).trace = 0) : M = 0 := by
  have h1 := h.eq_sum M
  rw [Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk => ?_, smul_eq_zero] at h1
  · exact h1.resolve_left (Nat.cast_ne_zero.2 h.pos.ne')
  · by_cases hjk : j = 0 ∧ k = 0
    · simp [hjk.1, hjk.2, h0]
    · rw [hM j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk) hjk, zero_smul]

end LaszloVacuum

end
