import Canon.Published3.ModularData.InvertibleLabelGroup
import Mathlib.Algebra.Ring.Aut

/-!
# The action of field automorphisms on the characters of modular data

A field automorphism `σ` of `ℂ` sends the character of the fusion ring given by a label to that
given by exactly one label (`Published3.ModularData.existsUnique_map_fusionCharacter`), and it acts
on the corresponding rows of the `S`-matrix by a sign
(`Published3.ModularData.existsUnique_map_S`).
-/

open Matrix

namespace Published3.ModularData

variable {L : Type*} [Fintype L] [DecidableEq L] {Λ : LabelSet L}

/-- The values of a character of the fusion ring multiply by the fusion rules. -/
theorem sum_N_mul_fusionCharacter (F : ModularFusionRule Λ) (i j a : L) :
    ∑ k, (F.N i j k : ℂ) * fusionCharacter F a k
      = fusionCharacter F a i * fusionCharacter F a j := by
  simp only [fusionCharacter, ← mul_div_assoc]
  rw [← Finset.sum_div, sum_N_mul_sTilde, fusionCharacter, mul_comm]

/-- A vector that is orthogonal to all rows of the `S`-matrix is zero. -/
theorem eq_zero_of_sTilde_mulVec (F : ModularFusionRule Λ) {v : L → ℂ} (hv : F.sTilde *ᵥ v = 0) :
    v = 0 := by
  refine eq_zero_of_vecMul_sTilde F ?_
  rw [← F.isSymm.eq, vecMul_transpose, hv]

/-- Every vector is a combination of the columns of the `S`-matrix. -/
theorem exists_sTilde_mulVec_eq (F : ModularFusionRule Λ) (v : L → ℂ) :
    ∃ c, F.sTilde *ᵥ c = v := by
  have h : Function.Injective F.sTilde.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => eq_zero_of_sTilde_mulVec F hv
  exact LinearMap.surjective_of_injective h v

/-- A family of numbers that multiplies by the fusion rules and is not zero is the character of the
fusion ring given by some label. -/
theorem exists_fusionCharacter_eq (F : ModularFusionRule Λ) {μ : L → ℂ} (h0 : μ ≠ 0)
    (hμ : ∀ i j, ∑ k, (F.N i j k : ℂ) * μ k = μ i * μ j) : ∃ a, fusionCharacter F a = μ := by
  obtain ⟨c, rfl⟩ := exists_sTilde_mulVec_eq F μ
  obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by rw [show c = 0 from funext h, mulVec_zero])
  refine ⟨a, funext fun i => ?_⟩
  set μ := F.sTilde *ᵥ c with hc
  have h1 : (F.N i).map ((↑) : ℚ → ℂ) *ᵥ μ = μ i • μ := funext fun j => hμ i j
  have h2 : F.sTilde *ᵥ ((diagonal fun a => fusionCharacter F a i) *ᵥ c - μ i • c) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, mulVec_smul, ← hc, ← h1, hc, mulVec_mulVec, F.verlinde]
    exact sub_self _
  have h3 := congrFun (eq_zero_of_sTilde_mulVec F h2) a
  rw [Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← sub_mul] at h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right ha)

/-- Different labels give different characters of the fusion ring. -/
theorem fusionCharacter_injective (F : ModularFusionRule Λ) :
    Function.Injective (fusionCharacter F) := by
  intro a b hab
  by_contra hne
  have h1 := eq_zero_of_sTilde_mulVec F
    (v := Pi.single a (F.sTilde Λ.unit a)⁻¹ - Pi.single b (F.sTilde Λ.unit b)⁻¹) (by
      rw [mulVec_sub, mulVec_single, mulVec_single]
      refine sub_eq_zero.2 (funext fun i => ?_)
      exact congrFun hab i)
  have h2 := congrFun h1 a
  rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero] at h2
  exact inv_ne_zero (sTilde_unit_left_ne_zero F a) h2

/-- A field automorphism of `ℂ` sends the character of the fusion ring given by a label to the
character given by exactly one label. -/
theorem existsUnique_map_fusionCharacter (F : ModularFusionRule Λ) (σ : RingAut ℂ) (a : L) :
    ∃! b, ∀ i, σ (fusionCharacter F a i) = fusionCharacter F b i := by
  obtain ⟨b, hb⟩ := exists_fusionCharacter_eq F (μ := fun i => σ (fusionCharacter F a i))
    (fun h => one_ne_zero ((map_one σ).symm.trans
      ((congrArg σ (fusionCharacter_unit F a)).symm.trans (congrFun h Λ.unit))))
    (fun i j => by
      rw [← map_mul, ← sum_N_mul_fusionCharacter, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_ratCast])
  exact ⟨b, fun i => (congrFun hb i).symm, fun b' hb' =>
    fusionCharacter_injective F (funext fun i => (hb' i).symm.trans (congrFun hb i).symm)⟩

/-- The first entry of the `S`-matrix is not zero. -/
theorem S_unit_unit_ne_zero (M : ModularSymbol Λ) : M.S Λ.unit Λ.unit ≠ 0 := by
  intro h
  have h1 := M.sTilde_unit_unit
  rw [M.sTilde_eq, Matrix.smul_apply, h, smul_zero] at h1
  exact zero_ne_one h1

/-- The `S`-matrix is a multiple of the unnormalised one. -/
theorem S_eq_mul_sTilde (M : ModularSymbol Λ) (i j : L) :
    M.S i j = M.S Λ.unit Λ.unit * M.sTilde i j := by
  rw [M.sTilde_eq, Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (S_unit_unit_ne_zero M)]

/-- The rows of the `S`-matrix are multiples of the characters of the fusion ring. -/
theorem S_eq_mul_fusionCharacter (M : ModularSymbol Λ) (a j : L) :
    M.S a j = M.S Λ.unit a * fusionCharacter M.toModularFusionRule a j := by
  rw [S_eq_mul_sTilde M a j, S_eq_mul_sTilde M Λ.unit a, ← M.isSymm.apply a j,
    sTilde_eq_mul_fusionCharacter, mul_assoc]

/-- The entries of the first row of the `S`-matrix are not zero. -/
theorem S_unit_ne_zero (M : ModularSymbol Λ) (a : L) : M.S Λ.unit a ≠ 0 := by
  rw [S_eq_mul_sTilde]
  exact mul_ne_zero (S_unit_unit_ne_zero M) (sTilde_unit_left_ne_zero _ a)

/-- The square of an entry of the first row of the `S`-matrix is the inverse of the squared length
of the character. -/
theorem sq_S_unit_mul_sum (M : ModularSymbol Λ) (a : L) :
    M.S Λ.unit a ^ 2 * ∑ j, fusionCharacter M.toModularFusionRule a j *
      fusionCharacter M.toModularFusionRule a (Λ.dual j) = 1 := by
  have h1 := congrFun (congrFun M.S_sq a) (Λ.dual a)
  rw [LabelSet.chargeConjugation, of_apply, if_pos (Λ.dual_involutive a).symm, pow_two,
    mul_apply] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : M.S j (Λ.dual a) = M.S a (Λ.dual j) := by
    rw [S_eq_mul_sTilde M j, S_eq_mul_sTilde M a, M.sTilde_dual, M.sTilde_dual, M.isSymm.apply]
  rw [h2, S_eq_mul_fusionCharacter M a j, S_eq_mul_fusionCharacter M a (Λ.dual j)]
  ring

/-- If a field automorphism `σ` of `ℂ` sends the character given by `a` to that given by `b`, then
it sends the row `a` of the `S`-matrix to the row `b` or to its negative. -/
theorem existsUnique_map_S (M : ModularSymbol Λ) (σ : RingAut ℂ) {a b : L}
    (h : ∀ i, σ (fusionCharacter M.toModularFusionRule a i)
      = fusionCharacter M.toModularFusionRule b i) :
    ∃! ε : ℤˣ, ∀ j, σ (M.S a j) = ((ε : ℤ) : ℂ) * M.S b j := by
  have h1 := congrArg σ (sq_S_unit_mul_sum M a)
  simp only [map_mul, map_pow, map_sum, h, map_one] at h1
  have h2 := sq_S_unit_mul_sum M b
  have h3 : σ (M.S Λ.unit a) ^ 2 = M.S Λ.unit b ^ 2 :=
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, σ (M.S Λ.unit a) = ((ε : ℤ) : ℂ) * M.S Λ.unit b := by
    obtain h4 | h4 := sq_eq_sq_iff_eq_or_eq_neg.1 h3
    · exact ⟨1, by simp [h4]⟩
    · exact ⟨-1, by simp [h4]⟩
  refine ⟨ε, fun j => ?_, fun ε' hε' => ?_⟩
  · rw [S_eq_mul_fusionCharacter M a, S_eq_mul_fusionCharacter M b, map_mul, h, hε, mul_assoc]
  · have h5 := hε' Λ.unit
    rw [S_eq_mul_fusionCharacter M a, S_eq_mul_fusionCharacter M b, fusionCharacter_unit,
      fusionCharacter_unit, mul_one, mul_one, hε] at h5
    exact Units.ext (by exact_mod_cast (mul_right_cancel₀ (S_unit_ne_zero M b) h5).symm)

end Published3.ModularData
