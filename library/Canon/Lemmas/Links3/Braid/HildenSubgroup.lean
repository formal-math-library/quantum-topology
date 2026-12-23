/-
Hilden's subgroup of the braid group on four strands, by matrices.
-/
import Canon.Lemmas.Burau.FaithfulThree
import Canon.Lemmas.Links3.Braid.FourToThree
import Canon.Published3.Braid.FourStrandsToSL
import Canon.Published3.Braid.HildenSubgroup

/-!
# Hilden's subgroup on four strands

The braid group on four strands acts on the homology of the torus.  Hilden's subgroup consists of
the braids that keep the first basis vector up to sign, that is, of those whose matrix is upper
triangular.

The homomorphism to `SL(2, ℤ)` factors through the braid group on three strands, whose elements with
trivial matrix are known.  A braid on four strands that becomes trivial on three strands lies in the
subgroup, by the generators of `Braid.BraidGroup.mem_closure_of_fourToThree_eq_one`.

## Main results

* `Published3.Braid.σ_mem_hildenSubgroup`: the generators `σ i` with `i` even lie in Hilden's
  subgroup, for any number of strands.
* `Published3.Braid.mem_hildenSubgroup_two_iff`: Hilden's subgroup on four strands.
-/

open Matrix MatrixGroups

namespace Published3.Braid

open _root_.Braid BraidGroup

/-- The generators that twist two strands which end at the same arc lie in Hilden's subgroup. -/
theorem σ_mem_hildenSubgroup {n : ℕ} (i : ℕ) (h : 2 * i < 2 * n - 1) :
    σ ⟨2 * i, h⟩ ∈ hildenSubgroup n := by
  induction i with
  | zero => exact Subgroup.subset_closure (.inl (.inl ⟨h, rfl⟩))
  | succ i ih =>
    let a : Fin (2 * n - 1) := ⟨2 * i, by lia⟩
    let b : Fin (2 * n - 1) := ⟨2 * i + 1, by lia⟩
    let c : Fin (2 * n - 1) := ⟨2 * (i + 1), h⟩
    have hab : σ a * σ b * σ a = σ b * σ a * σ b := σ_braid rfl
    have hbc : σ b * σ c * σ b = σ c * σ b * σ c := σ_braid (by simp only [b, c]; lia)
    have hac : σ a * σ c = σ c * σ a := σ_comm (by simp only [a, c]; lia)
    have ha : σ a ∈ hildenSubgroup n := ih (by lia)
    have hg : σ b * σ a * σ c * σ b ∈ hildenSubgroup n :=
      Subgroup.subset_closure (.inr ⟨i, by lia, rfl⟩)
    have key : σ b * σ a * σ c * σ b * σ a = σ c * (σ b * σ a * σ c * σ b) := by
      calc σ b * σ a * σ c * σ b * σ a = σ b * σ c * (σ a * σ b * σ a) := by
            rw [mul_assoc (σ b), hac]; simp only [mul_assoc]
        _ = (σ b * σ c * σ b) * σ a * σ b := by rw [hab]; simp only [mul_assoc]
        _ = σ c * σ b * (σ c * σ a) * σ b := by rw [hbc]; simp only [mul_assoc]
        _ = σ c * (σ b * σ a * σ c * σ b) := by rw [← hac]; simp only [mul_assoc]
    have h : σ c = σ b * σ a * σ c * σ b * σ a * (σ b * σ a * σ c * σ b)⁻¹ :=
      eq_mul_inv_iff_mul_eq.2 key.symm
    change σ c ∈ hildenSubgroup n
    rw [h]
    exact mul_mem (mul_mem hg ha) (inv_mem hg)

/-- The generators of Hilden's subgroup on four strands. -/
theorem mem_hildenSubgroup_two_generators :
    (σ 0 : BraidGroup 4) ∈ hildenSubgroup 2 ∧ σ 1 * σ 0 ^ 2 * σ 1 ∈ hildenSubgroup 2 ∧
      σ 1 * σ 0 * σ 2 * σ 1 ∈ hildenSubgroup 2 :=
  ⟨Subgroup.subset_closure (.inl (.inl ⟨by decide, rfl⟩)),
    Subgroup.subset_closure (.inl (.inr ⟨by decide, rfl⟩)),
    Subgroup.subset_closure (.inr ⟨0, by decide, rfl⟩)⟩

/-- A braid on four strands that becomes trivial on three strands lies in Hilden's subgroup. -/
theorem mem_hildenSubgroup_two_of_fourToThree_eq_one {g : BraidGroup 4} (hg : fourToThree g = 1) :
    g ∈ hildenSubgroup 2 := by
  obtain ⟨h0, h1, h2⟩ := mem_hildenSubgroup_two_generators
  have h3 : (σ 2 : BraidGroup 4) ∈ hildenSubgroup 2 := σ_mem_hildenSubgroup (n := 2) 1 (by decide)
  refine (Subgroup.closure_le (hildenSubgroup 2)).2 ?_ (mem_closure_of_fourToThree_eq_one hg)
  rintro _ (rfl | rfl)
  · exact mul_mem h3 (inv_mem h0)
  · have hc : (σ 0 : BraidGroup 4) * σ 2 = σ 2 * σ 0 := σ_comm (by decide)
    have : (σ 1 : BraidGroup 4) * (σ 2 * (σ 0)⁻¹) * (σ 1)⁻¹ =
        σ 1 * σ 0 * σ 2 * σ 1 * (σ 1 * σ 0 ^ 2 * σ 1)⁻¹ := by
      rw [mul_assoc (σ 1) (σ 0) (σ 2), hc]; group
    rw [this]
    exact mul_mem h2 (inv_mem h1)

/-- The matrix of a braid on four strands is conjugate to that of its image on three strands. -/
theorem fourStrandsToSL_eq (g : BraidGroup 4) : fourStrandsToSL g =
    ModularGroup.S * Burau.toSLThree (fourToThree g) * ModularGroup.S⁻¹ := by
  suffices h : fourStrandsToSL =
      (MulAut.conj ModularGroup.S).toMonoidHom.comp (Burau.toSLThree.comp fourToThree) from
    DFunLike.congr_fun h g
  apply hom_ext
  intro i
  change fourStrandsToSL (σ i) =
    ModularGroup.S * Burau.toSLThree (fourToThree (σ i)) * ModularGroup.S⁻¹
  rw [fourStrandsToSL, lift_σ]
  fin_cases i
  · change _ = ModularGroup.S * Burau.toSLThree (fourToThree (σ 0)) * ModularGroup.S⁻¹
    rw [fourToThree_σ_zero, Burau.toSLThree, lift_σ]
    decide
  · change _ = ModularGroup.S * Burau.toSLThree (fourToThree (σ 1)) * ModularGroup.S⁻¹
    rw [fourToThree_σ_one, Burau.toSLThree, lift_σ]
    decide
  · change _ = ModularGroup.S * Burau.toSLThree (fourToThree (σ 2)) * ModularGroup.S⁻¹
    rw [fourToThree_σ_two, Burau.toSLThree, lift_σ]
    decide

/-- The full twist of three strands, as the image of a braid in Hilden's subgroup. -/
theorem fourToThree_fullTwist :
    fourToThree (σ 0 * (σ 1 * σ 0 ^ 2 * σ 1) * σ 0) = Burau.halfTwistThree ^ 2 := by
  simp only [map_mul, fourToThree_σ_zero, fourToThree_σ_one, Burau.halfTwistThree, pow_two,
    mul_assoc]

/-- A braid on four strands with trivial matrix lies in Hilden's subgroup. -/
theorem mem_hildenSubgroup_two_of_fourStrandsToSL_eq_one {g : BraidGroup 4}
    (hg : fourStrandsToSL g = 1) : g ∈ hildenSubgroup 2 := by
  obtain ⟨h0, h1, -⟩ := mem_hildenSubgroup_two_generators
  rw [fourStrandsToSL_eq, mul_inv_eq_one, mul_eq_left] at hg
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (Burau.mem_zpowers_of_toSLThree_eq_one hg)
  set z : BraidGroup 4 := σ 0 * (σ 1 * σ 0 ^ 2 * σ 1) * σ 0 with hz
  have hzK : (z ^ 2) ^ m ∈ hildenSubgroup 2 := zpow_mem (pow_mem (mul_mem (mul_mem h0 h1) h0) 2) m
  have h : fourToThree (((z ^ 2) ^ m)⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, map_zpow, map_pow, hz, fourToThree_fullTwist, ← hm, ← pow_mul,
      inv_mul_cancel]
  have := mul_mem hzK (mem_hildenSubgroup_two_of_fourToThree_eq_one h)
  rwa [mul_inv_cancel_left] at this

/-- **Hilden's subgroup on four strands** consists of the braids whose matrix is upper triangular.
-/
theorem mem_hildenSubgroup_two_iff {g : BraidGroup 4} :
    g ∈ hildenSubgroup 2 ↔ (fourStrandsToSL g) 1 0 = 0 := by
  obtain ⟨h0, h1, -⟩ := mem_hildenSubgroup_two_generators
  have hσ : ∀ n : ℤ, (fourStrandsToSL (σ 0 ^ n)).1 = !![1, n; 0, 1] := fun n => by
    have h : fourStrandsToSL (σ 0) = ModularGroup.T := by
      rw [fourStrandsToSL, lift_σ]; decide
    rw [map_zpow, h, ModularGroup.coe_T_zpow]
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain (⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨k, h, rfl⟩ := hg
      · simp [fourStrandsToSL]
      · rw [map_mul, map_mul, map_pow, fourStrandsToSL, lift_σ, lift_σ]
        decide +revert
      · obtain rfl : k = 0 := by lia
        simp only [fourStrandsToSL, map_mul, lift_σ]
        decide +revert
    | one => simp
    | mul x y _ _ hx hy => simp [Matrix.mul_apply, hx, hy]
    | inv x _ hx => simp [SpecialLinearGroup.SL2_inv_expl, hx]
  · -- an upper triangular matrix is a power of the matrix of `σ 0`, up to sign
    have key : ∀ g : BraidGroup 4, (fourStrandsToSL g).1 1 0 = 0 → (fourStrandsToSL g).1 1 1 = 1 →
        g ∈ hildenSubgroup 2 := by
      intro g h10 h11
      have hdet := (fourStrandsToSL g).2
      rw [det_fin_two, h10, h11, mul_zero, sub_zero, mul_one] at hdet
      have h : fourStrandsToSL (σ 0 ^ (-(fourStrandsToSL g).1 0 1) * g) = 1 := by
        apply Subtype.ext
        rw [map_mul, SpecialLinearGroup.coe_mul, hσ]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, hdet]
      have := mul_mem (inv_mem (zpow_mem h0 (-(fourStrandsToSL g).1 0 1)))
        (mem_hildenSubgroup_two_of_fourStrandsToSL_eq_one h)
      rwa [inv_mul_cancel_left] at this
    intro hg
    have h10 : (fourStrandsToSL g).1 1 0 = 0 := hg
    have hdet := (fourStrandsToSL g).2
    rw [det_fin_two, h10, mul_zero, sub_zero, mul_comm] at hdet
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h11 | h11
    · exact key g h10 h11
    · have hz : (fourStrandsToSL (σ 0 * (σ 1 * σ 0 ^ 2 * σ 1) * σ 0)).1 = !![-1, 0; 0, -1] := by
        simp only [map_mul, map_pow, fourStrandsToSL, lift_σ]
        decide
      have := mul_mem (inv_mem (mul_mem (mul_mem h0 h1) h0))
        (key (σ 0 * (σ 1 * σ 0 ^ 2 * σ 1) * σ 0 * g)
          (by rw [map_mul, SpecialLinearGroup.coe_mul, hz]
              simp [Matrix.mul_apply, Fin.sum_univ_two, h10])
          (by rw [map_mul, SpecialLinearGroup.coe_mul, hz]
              simp [Matrix.mul_apply, Fin.sum_univ_two, h11]))
      rwa [inv_mul_cancel_left] at this

end Published3.Braid
