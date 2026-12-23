/-
The connection matrices determined by derivatives of a Clifford frame in dimension four.
-/
import Canon.Lemmas.LinearAlgebra.QuaternionTriple

/-!
# Clifford frames in dimension four

Let `P₀, …, P₃` be two by two complex matrices with `Pₐᴴ P_b + P_bᴴ Pₐ = 2 δ_ab` and
`P₀ᴴ P₁ P₂ᴴ P₃ = -1`, the matrices of Clifford multiplication `S⁺ → S⁻` by a positive
orthonormal frame.  For values `Rₐ` compatible with these relations and an imaginary number `τ`
there is exactly one pair of skew-Hermitian matrices `(ω, η)` with `η Pₐ - Pₐ ω = Rₐ` for all
`a` and `trace ω = τ` (`Matrix.existsUnique_cliffordFrame`).
-/

open Matrix

noncomputable section

namespace Matrix

/-- Matrices satisfying the relations of an orthonormal Clifford frame. -/
def IsUnitaryClifford (P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ a b, (P a)ᴴ * P b + (P b)ᴴ * P a = if a = b then 2 else 0

namespace IsUnitaryClifford

variable {P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (h : IsUnitaryClifford P)
include h

/-- The matrices are unitary. -/
theorem conjTranspose_mul_self (a : Fin 4) : (P a)ᴴ * P a = 1 := by
  have h2 := h a a
  rw [if_pos rfl, ← two_smul ℂ] at h2
  refine smul_right_injective _ (two_ne_zero (α := ℂ)) ?_
  simpa [two_smul, one_add_one_eq_two] using h2

/-- The matrices are unitary, on the other side. -/
theorem self_mul_conjTranspose (a : Fin 4) : P a * (P a)ᴴ = 1 :=
  mul_eq_one_comm.1 (h.conjTranspose_mul_self a)

end IsUnitaryClifford

/-- The relations of a positive orthonormal Clifford frame from `S⁺` to `S⁻`. -/
structure IsCliffordFrameFour (P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  /-- The Clifford relations. -/
  rel : IsUnitaryClifford P
  /-- The volume element. -/
  volume : (P 0)ᴴ * P 1 * (P 2)ᴴ * P 3 = -1

variable {P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}

namespace IsCliffordFrameFour

variable (hP : IsCliffordFrameFour P)
include hP

/-- The matrices of a Clifford frame are unitary. -/
theorem conjTranspose_mul (a : Fin 4) : (P a)ᴴ * P a = 1 :=
  hP.rel.conjTranspose_mul_self a

/-- The matrices of a Clifford frame are unitary, on the other side. -/
theorem mul_conjTranspose (a : Fin 4) : P a * (P a)ᴴ = 1 :=
  hP.rel.self_mul_conjTranspose a

/-- The first matrix times the adjoint of the first is a cancellable pair. -/
theorem cancel (X : Matrix (Fin 2) (Fin 2) ℂ) : P 0 * ((P 0)ᴴ * X) = X := by
  rw [← Matrix.mul_assoc, hP.mul_conjTranspose, Matrix.one_mul]

/-- Divided by the first matrix, the others form a quaternionic triple. -/
theorem isQuaternionTriple : IsQuaternionTriple fun k : Fin 3 => (P 0)ᴴ * P k.succ := by
  have hskew : ∀ k : Fin 3, (P k.succ)ᴴ * P 0 = -((P 0)ᴴ * P k.succ) := fun k =>
    eq_neg_of_add_eq_zero_left
      ((hP.rel k.succ 0).trans (if_neg (Fin.succ_ne_zero k)))
  have hprod : ∀ j k : Fin 3, (P 0)ᴴ * P j.succ * ((P 0)ᴴ * P k.succ) =
      -((P j.succ)ᴴ * P k.succ) := fun j k => by
    rw [show (P 0)ᴴ * P j.succ = -((P j.succ)ᴴ * P 0) by rw [hskew, neg_neg], Matrix.neg_mul,
      Matrix.mul_assoc, hP.cancel]
  refine ⟨fun k => ?_, fun j k hjk => ?_, ?_⟩
  · rw [hprod, hP.conjTranspose_mul]
  · rw [hprod, hprod, neg_neg]
    exact neg_eq_of_add_eq_zero_right
      ((hP.rel j.succ k.succ).trans (if_neg fun h => hjk (Fin.succ_injective _ h)))
  · calc (P 0)ᴴ * P 1 * ((P 0)ᴴ * P 2) * ((P 0)ᴴ * P 3)
        = (P 0)ᴴ * P 1 * (((P 0)ᴴ * P 2) * ((P 0)ᴴ * P 3)) := Matrix.mul_assoc _ _ _
      _ = (P 0)ᴴ * P 1 * -((P 2)ᴴ * P 3) := congrArg _ (hprod 1 2)
      _ = 1 := by rw [Matrix.mul_neg, ← Matrix.mul_assoc, hP.volume, neg_neg]

end IsCliffordFrameFour

/-- Compatible derivatives of a Clifford frame in dimension four are those of exactly one pair of
skew-Hermitian connection matrices with the given trace on `S⁺`. -/
theorem existsUnique_cliffordFrame (hP : IsCliffordFrameFour P)
    (R : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hR : ∀ a b, (R a)ᴴ * P b + (P a)ᴴ * R b + ((R b)ᴴ * P a + (P b)ᴴ * R a) = 0)
    (τ : ℂ) (hτ : star τ = -τ) :
    ∃! p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ,
      p.1ᴴ = -p.1 ∧ p.2ᴴ = -p.2 ∧ p.1.trace = τ ∧ ∀ a, p.2 * P a - P a * p.1 = R a := by
  set U : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k => (P 0)ᴴ * P k.succ with hUdef
  have hU : IsQuaternionTriple U := hP.isQuaternionTriple
  set Q : Matrix (Fin 2) (Fin 2) ℂ := (P 0)ᴴ * R 0 with hQdef
  set T : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun k => (P 0)ᴴ * R k.succ - Q * U k with hTdef
  have hUs : ∀ k, (U k)ᴴ = -U k := fun k => by
    rw [hUdef]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    exact eq_neg_of_add_eq_zero_left
      ((hP.rel k.succ 0).trans (if_neg (Fin.succ_ne_zero k)))
  have hQ : Qᴴ = -Q := by
    have h := hR 0 0
    rw [hQdef, conjTranspose_mul, conjTranspose_conjTranspose]
    refine smul_right_injective _ (two_ne_zero (α := ℂ)) ?_
    linear_combination (norm := module) h
  have hPk : ∀ k : Fin 3, P k.succ = P 0 * U k := fun k => (hP.cancel _).symm
  have hRk : ∀ k : Fin 3, R k.succ = P 0 * (T k + Q * U k) := fun k => by
    rw [hTdef]; simp only [sub_add_cancel]; exact (hP.cancel _).symm
  have hR0 : R 0 = P 0 * Q := (hP.cancel _).symm
  have h00 := hP.conjTranspose_mul 0
  have cancel' : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, (P 0 * X)ᴴ * (P 0 * Y) = Xᴴ * Y := fun X Y => by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P 0)ᴴ, h00, Matrix.one_mul]
  clear_value U Q T
  have hTs : ∀ k, (T k)ᴴ = -T k := fun k => by
    have h := hR 0 k.succ
    rw [hR0, hPk, hRk] at h
    have e : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (P 0)ᴴ * (P 0 * X) = X := fun X => by
      rw [← Matrix.mul_assoc, h00, Matrix.one_mul]
    simp only [conjTranspose_mul, conjTranspose_add, Matrix.mul_one, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc, e, h00, hUs, hQ] at h
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← h]
    noncomm_ring
  have hT : ∀ j k, T j * U k + U j * T k + (T k * U j + U k * T j) = 0 := fun j k => by
    have h := hR j.succ k.succ
    rw [hPk, hPk, hRk, hRk, cancel', cancel', cancel', cancel', conjTranspose_add,
      conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hUs, hUs, hQ, hTs, hTs] at h
    rw [← neg_eq_zero, ← h]
    noncomm_ring
  set ω₀ : Matrix (Fin 2) (Fin 2) ℂ := -(1 / 4 : ℂ) • ∑ k, T k * U k with hω₀
  have hω₀s : ω₀ᴴ = -ω₀ := by
    have hs : ∀ k, (T k * U k)ᴴ = -(T k * U k) := fun k => by
      have h := hT k k
      have h2 : (2 : ℂ) • (U k * T k + T k * U k) = 0 := by rw [two_smul, ← h]; abel
      rw [conjTranspose_mul, hUs, hTs, neg_mul_neg]
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
    rw [hω₀, conjTranspose_smul, conjTranspose_sum]
    simp [hs]
  set ω : Matrix (Fin 2) (Fin 2) ℂ := ω₀ + (τ / 2) • 1 with hω
  have hωs : ωᴴ = -ω := by
    rw [hω, conjTranspose_add, hω₀s, conjTranspose_smul, conjTranspose_one]
    simp only [star_div₀, hτ, star_ofNat, neg_div, neg_smul, neg_add]
  have hωtr : ω.trace = τ := by
    rw [hω, trace_add, hω₀, IsQuaternionTriple.trace_correction T hT, trace_smul, trace_one]
    simp
  have hcomm : ∀ k, ω * U k - U k * ω = T k := fun k => by
    refine Eq.trans ?_ (hU.commutator_correction T hT k)
    rw [hω, hω₀]
    simp [Matrix.add_mul, Matrix.mul_add]
  refine ⟨(ω, P 0 * (Q + ω) * (P 0)ᴴ), ⟨hωs, ?_, hωtr, fun a => ?_⟩, fun p hp => ?_⟩
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_add, hQ, hωs]
    noncomm_ring
  · simp only
    obtain rfl | ⟨k, rfl⟩ := a.eq_zero_or_eq_succ
    · rw [Matrix.mul_assoc, h00, Matrix.mul_one, hR0]
      noncomm_ring
    · rw [hPk, hRk, ← hcomm k, Matrix.mul_assoc (P 0 * (Q + ω)), ← Matrix.mul_assoc (P 0)ᴴ, h00,
        Matrix.one_mul]
      noncomm_ring
  · obtain ⟨p₁, p₂⟩ := p
    obtain ⟨h1, -, h3, h4⟩ := hp
    simp only at h1 h3 h4
    have hη : p₂ = P 0 * (Q + p₁) * (P 0)ᴴ := by
      calc p₂ = p₂ * P 0 * (P 0)ᴴ := by rw [Matrix.mul_assoc, hP.mul_conjTranspose, Matrix.mul_one]
        _ = (R 0 + P 0 * p₁) * (P 0)ᴴ := by rw [← h4 0, sub_add_cancel]
        _ = _ := by rw [hR0, ← Matrix.mul_add]
    have hp₁ : ∀ k, p₁ * U k - U k * p₁ = T k := fun k => by
      have h := congrArg ((P 0)ᴴ * ·) (h4 k.succ)
      simp only [hη, hPk, hRk, ← Matrix.mul_assoc, Matrix.mul_sub, h00, Matrix.one_mul] at h
      rw [Matrix.mul_assoc (Q + p₁), h00, Matrix.mul_one] at h
      linear_combination (norm := noncomm_ring) h
    have hz : p₁ - ω = 0 := hU.eq_zero_of_commute (fun k => by
      have e := (hp₁ k).trans (hcomm k).symm
      linear_combination (norm := noncomm_ring) e) (by rw [trace_sub, h3, hωtr, sub_self])
    rw [sub_eq_zero] at hz
    rw [hz] at hη
    rw [hz, hη]

end Matrix
