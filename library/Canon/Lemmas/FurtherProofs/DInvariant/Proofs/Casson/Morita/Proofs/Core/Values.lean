import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.Core.Existence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.BlockTwist

/-!
# Values of the core on separating twists

The function of the core is additive next to elements that act trivially on the classes and are
killed by `k`, and is invariant under their conjugation.  By the lantern relation its value on the
twist of a block of `h` handles is `-4 h (h - 1)`.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.IsCoreFun.apply_conj_of_trivial`:
  invariance.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.IsCoreFun.apply_blockTwist`: the
  values from genus three on.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.exists_isCoreFun_blockTwist`: such a
  function in every genus. -/

open Matrix

noncomputable section

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

variable {g : ℕ}

namespace IsCoreFun

variable {r : ℚ} {d : wordStabilizer g → ℚ}

/-- Additivity on the right. -/
theorem apply_mul_of_trivial_right (hd : IsCoreFun r d) {a : wordStabilizer g}
    (h₁ : classMatrix (a : Aut g) = 1) (h₂ : crossed (a : Aut g) = 0) (b : wordStabilizer g) :
    d (b * a) = d b + d a := by
  have h := hd b a
  rw [pairCocycle, h₂, map_zero, sigma_eq_zero_right h₁] at h
  simp only [Int.cast_zero, mul_zero, add_zero] at h
  linarith

/-- Additivity on the left. -/
theorem apply_mul_of_trivial_left (hd : IsCoreFun r d) {a : wordStabilizer g}
    (h₁ : classMatrix (a : Aut g) = 1) (h₂ : crossed (a : Aut g) = 0) (b : wordStabilizer g) :
    d (a * b) = d a + d b := by
  have h := hd a b
  rw [pairCocycle_eq, h₂, map_zero, LinearMap.zero_apply, sigma_eq_zero_left h₁] at h
  simp only [neg_zero, Int.cast_zero, mul_zero, add_zero] at h
  linarith

/-- Conjugates of an element that acts trivially on the classes and is killed by `k`. -/
theorem crossed_conj_of_trivial {a : wordStabilizer g} (h₁ : classMatrix (a : Aut g) = 1)
    (h₂ : crossed (a : Aut g) = 0) (q : wordStabilizer g) :
    classMatrix ((q * a * q⁻¹ : wordStabilizer g) : Aut g) = 1 ∧
      crossed ((q * a * q⁻¹ : wordStabilizer g) : Aut g) = 0 := by
  constructor
  · simp only [Subgroup.coe_mul, classMatrix_mul, h₁, Matrix.mul_one]
    rw [← classMatrix_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, classMatrix_one]
  · have h := crossed_mul q q⁻¹
    rw [mul_inv_cancel, Subgroup.coe_one, crossed_one] at h
    rw [crossed_mul, crossed_mul, Subgroup.coe_mul, classMatrix_mul, h₁, h₂, Matrix.mul_one,
      Matrix.mulVec_zero, add_zero]
    exact h.symm

/-- **Invariance under conjugation.** -/
theorem apply_conj_of_trivial (hd : IsCoreFun r d) {a : wordStabilizer g}
    (h₁ : classMatrix (a : Aut g) = 1) (h₂ : crossed (a : Aut g) = 0) (q : wordStabilizer g) :
    d (q * a * q⁻¹) = d a := by
  obtain ⟨h₁', h₂'⟩ := crossed_conj_of_trivial h₁ h₂ q
  have h := hd.apply_mul_of_trivial_left h₁' h₂' q
  rw [show q * a * q⁻¹ * q = q * a by group, hd.apply_mul_of_trivial_right h₁ h₂] at h
  linarith

/-- The value on a twist does not depend on the place of the block. -/
theorem apply_blockTwist_eq (hd : IsCoreFun r d) :
    ∀ (p : ℕ) {h : ℕ} (hph : p + h ≤ g),
      d (blockTwist p h hph) = d (blockTwist 0 h (by omega))
  | 0, h, _ => rfl
  | p + 1, h, hph => by
    obtain ⟨γ, hγ⟩ := isConj_blockTwist (g := g) hph
    have := hd.apply_conj_of_trivial (a := blockTwist (p + 1) h hph) crossed_blockTwistAut.1
      crossed_blockTwistAut.2 γ
    rw [hγ] at this
    rw [← this, apply_blockTwist_eq hd p]

/-- **The values on the twists of blocks.** -/
theorem apply_blockTwist {d : wordStabilizer g → ℚ} (hd : IsCoreFun 3 d) (hg : 3 ≤ g) :
    ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨-, -, h1, h2⟩ := genusThree_core hd.comp_addHandles
  rw [handleTwist_eq_blockTwist, addHandles_blockTwist] at h1 h2
  suffices h : ∀ h, ∀ hh : 0 + h ≤ 3 + n, d (blockTwist 0 h hh) = -4 * h * (h - 1) from
    fun p k hpk => (hd.apply_blockTwist_eq p hpk).trans (h k _)
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro hh
    rcases h with _ | _ | _ | m
    · rw [blockTwist_zero, hd.apply_one]; simp
    · rw [h1]; simp
    · rw [h2]; norm_num
    · obtain ⟨β, e⟩ := blockTwist_lantern (g := 3 + n) (m := m + 1) (by omega)
      have tr : ∀ {p k : ℕ} (hpk : p + k ≤ 3 + n),
          classMatrix ((blockTwist p k hpk : wordStabilizer (3 + n)) : Aut (3 + n)) = 1 ∧
            crossed ((blockTwist p k hpk : wordStabilizer (3 + n)) : Aut (3 + n)) = 0 :=
        fun _ => crossed_blockTwistAut
      have e' := congrArg d e
      rw [hd.apply_mul_of_trivial_right (tr _).1 (tr _).2,
        hd.apply_mul_of_trivial_right (tr _).1 (tr _).2,
        hd.apply_mul_of_trivial_right (tr _).1 (tr _).2,
        hd.apply_mul_of_trivial_right (tr _).1 (tr _).2,
        hd.apply_mul_of_trivial_left (tr _).1 (tr _).2,
        hd.apply_conj_of_trivial (tr _).1 (tr _).2, hd.apply_blockTwist_eq (m + 1),
        hd.apply_blockTwist_eq (m + 1 + 1), hd.apply_blockTwist_eq (m + 1), ih (m + 2) (by omega),
        ih (m + 1) (by omega), h1, h2] at e'
      push_cast at e' ⊢
      linear_combination e'

end IsCoreFun

/-- **A function of the core with its values on the twists, in every genus.** -/
theorem exists_isCoreFun_blockTwist (g : ℕ) : ∃ d : wordStabilizer g → ℚ, IsCoreFun 3 d ∧
    ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1) := by
  obtain ⟨d, hd⟩ := exists_isCoreFun (g + 3)
  exact ⟨_, hd.comp_addHandles, fun p h hph => by
    rw [addHandles_blockTwist]; exact hd.apply_blockTwist (by omega) p h _⟩

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
