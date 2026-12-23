/-
The trace on singular vectors in type A as an alternating sum of traces on weight spaces.
-/
import Canon.Lemmas.QuantumInvariant.TorusKnot.Decomposition
import Canon.Lemmas.RootSystem.TypeASchur

/-!
# Traces on singular vectors in type A

For a weight module of the quantum group of type `A_n` and a matrix `Z` commuting with it, the
trace of `Z` on the singular vectors of the weight of a decreasing `a : Fin (n + 1) → ℤ` is the
alternating sum over the permutations `σ` of the traces of `Z` on the weight spaces of
`a + δ - δ ∘ σ`, where `δ = (n, n - 1, …, 0)`.  This is Weyl's character formula inverted.
-/

noncomputable section

namespace QuantumGroup

open Finset CartanDatum

variable {n : ℕ} {K : Type*} [Field K] {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ (typeA n).index) (RootDatum.rootLattice (typeA n)) →ₐ[K] Matrix ι ι K}

/-- The alternating sum of the multiplicities of the weights `a + δ - δ ∘ σ` in a Weyl character
is the coefficient of `a + δ` in the product with the alternant of `ρ`. -/
theorem sum_sign_coeff_weylCharacter (a : Fin (n + 1) → ℤ) (μ : Fin n → ℤ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        ((typeA n).weylCharacter μ).coeff (typeAWeight n
          (a + (fun i => (typeADelta n i : ℤ)) - fun i => (typeADelta n (σ i) : ℤ))) =
      ((typeA n).weylAlternant (μ + (typeA n).rho)).coeff
        (typeAWeight n a + (typeA n).rho) := by
  have hanti : StrictAnti fun i => (typeADelta n i : ℤ) := by
    intro i j hij
    have := i.isLt
    have := j.isLt
    simp only [typeADelta, Fin.lt_def] at hij ⊢
    omega
  rw [← (isFiniteType_typeA n).weylAlternant_rho_mul_weylCharacter μ,
    ← typeAWeight_typeADelta, weylAlternant_typeAWeight hanti, ← map_add, typeAAlternant,
    sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [AddMonoidAlgebra.coeff_single_mul_apply]
  congr 2
  rw [map_sub, sub_eq_neg_add, Function.comp_def]

/-- The trace of an intertwiner on the singular vectors of a dominant weight is an alternating
sum of its traces on weight spaces. -/
theorem singularTrace_typeAWeight_eq_sum (h2 : (2 : K) ≠ 0)
    (hq : ∀ m : ℕ, m ≠ 0 → (s ^ (typeA n).index) ^ m ≠ 1)
    (hW : ⨆ μ, weightVectors (typeA n) s ρ μ = ⊤) {Z : Matrix ι ι K}
    (hZ : ∀ u, Commute Z (ρ u)) {a : Fin (n + 1) → ℤ} (ha : Antitone a) :
    singularTrace (typeA n) s ρ (typeAWeight n a) Z =
      ∑ σ : Equiv.Perm (Fin (n + 1)), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
        Matrix.trace (weightProj (typeA n) s ρ (typeAWeight n
          (a + (fun i => (typeADelta n i : ℤ)) - fun i => (typeADelta n (σ i) : ℤ))) * Z) := by
  classical
  obtain ⟨S, hS, hbot, h⟩ := exists_trace_weightProj_mul h2 (isFiniteType_typeA n) hq hW
  simp only [h Z hZ, mul_sum]
  rw [sum_comm]
  have hdom : (typeA n).IsDominant (typeAWeight n a) := fun i => by
    simpa using ha (Fin.castSucc_le_succ i)
  have key : ∀ μ ∈ S,
      ∑ σ : Equiv.Perm (Fin (n + 1)), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) *
        (singularTrace (typeA n) s ρ μ Z * (((typeA n).weylCharacter μ).coeff (typeAWeight n
          (a + (fun i => (typeADelta n i : ℤ)) - fun i => (typeADelta n (σ i) : ℤ))) : K)) =
      if μ = typeAWeight n a then singularTrace (typeA n) s ρ μ Z else 0 := by
    intro μ hμ
    have hp : ∀ (x : Fin n → ℤ), (typeA n).IsDominant x → ∀ i, 0 < (x + (typeA n).rho) i :=
      fun x hx i => by
        have := hx i
        simp only [Pi.add_apply, CartanDatum.rho]
        omega
    have hc := congrArg (fun z : ℤ => (z : K) * singularTrace (typeA n) s ρ μ Z)
      (sum_sign_coeff_weylCharacter a μ)
    simp only [(isFiniteType_typeA n).coeff_weylAlternant_of_pos (hp μ (hS μ hμ)) (hp _ hdom),
      add_left_inj, Int.cast_sum, Int.cast_mul, sum_mul, Int.cast_ite, Int.cast_one,
      Int.cast_zero, ite_mul, one_mul, zero_mul] at hc
    rw [← hc]
    exact sum_congr rfl fun σ _ => by ring
  rw [sum_congr rfl key, sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [singularTrace, hbot _ hmem, traceOn_bot]

end QuantumGroup
