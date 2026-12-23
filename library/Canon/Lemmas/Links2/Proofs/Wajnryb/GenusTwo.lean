/-
The relations of Birman and Hilden and Wajnryb's relations in genus two.
-/
import Canon.Lemmas.Links2.Proofs.Wajnryb.Relations
import Canon.Published2.BirmanHilden

/-!
# The relations in genus two

In genus two the proof of Wajnryb's presentation uses the relations of Birman and Hilden for the
chain of the curves `1, 2, 3, 4, 0`. They are equivalent to Wajnryb's.

## Main results

* `Published2.Links.Wajnryb.genusTwoRelations_iff_birmanHilden`: they are the official relations of
  Birman and Hilden.
* `Published2.Links.Wajnryb.genusTwoRelations_iff`: they are equivalent to Wajnryb's.
* `Published2.Links.Wajnryb.hasRelations_iff`: the relations of the proof are equivalent to
  Wajnryb's in every genus from two on.
-/

open FreeGroup (of lift)
open Surface.Wajnryb Published2.Wajnryb

namespace Published2.Links.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G} {g : ℕ}

/-- Five elements in a chain have the braid relations of Humphries' curves in genus two. -/
theorem isBraidFive_iff : IsBraidFive ![x 1, x 2, x 3, x 4, x 0] ↔ HasPattern (pattern 4) x := by
  rw [hasPattern_iff_chain]
  constructor
  · rintro ⟨h, b⟩
    refine ⟨fun i hi hin => ?_, fun i j hi hij hj => ?_, fun _ => (b 3 4 rfl).symm,
      fun i hi hi4 hin => ?_⟩
    · have hin' : i ≤ 3 := by omega
      interval_cases i
      exacts [b 0 1 rfl, b 1 2 rfl, b 2 3 rfl]
    · have hi' : i ≤ 2 := by omega
      interval_cases i <;> interval_cases j
      exacts [h 0 2 (by decide), h 0 3 (by decide), h 1 3 (by decide)]
    · interval_cases i
      exacts [(h 0 4 (by decide)).symm, (h 1 4 (by decide)).symm, (h 2 4 (by decide)).symm,
        absurd rfl hi4]
  · rintro ⟨b, h, b₀, h₀⟩
    constructor <;> intro i j hij <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | skip
    exacts [h 1 3 (by omega) (by omega) (by omega), h 1 4 (by omega) (by omega) (by omega),
      (h₀ 1 (by omega) (by omega) (by omega)).symm, h 2 4 (by omega) (by omega) (by omega),
      (h₀ 2 (by omega) (by omega) (by omega)).symm, (h₀ 3 (by omega) (by omega) (by omega)).symm,
      b 1 (by omega) (by omega), b 2 (by omega) (by omega), b 3 (by omega) (by omega),
      (b₀ (by omega)).symm]

/-- The value of a word up and down the chain in the generators. -/
theorem lift_palindrome (n : ℕ) : lift x (palindrome of n) = palindrome x n := by
  rw [map_palindrome, lift_comp_of]

/-- The full twist of six strands. -/
private theorem full_twist (hx : HasPattern (pattern 4) x) :
    (x 1 * x 2 * x 3 * x 4 * x 0) ^ 6 =
      (x 1 * x 2 * x 3) ^ 4 * palindrome x 4 * (x 0 * palindrome x 4 * x 0) := by
  have h := hx.lift_eq (k := 200) (w := (of 1 * of 2 * of 3 * of 4 * of 0) ^ 6)
    (w' := (of 1 * of 2 * of 3) ^ 4 * palindrome of 4 * (of 0 * palindrome of 4 * of 0))
    (by decide +kernel)
  simpa only [map_mul, map_pow, lift_palindrome, FreeGroup.lift_apply_of] using h

/-- The lantern relation for three pairs of strands. -/
private theorem full_twist_lantern (hx : HasPattern (pattern 4) x) :
    (x 1 * x 2 * x 3 * x 4 * x 0) ^ 6 * (x 1 ^ 2 * x 3 ^ 2 * x 0 ^ 2) =
      (x 1 * x 2 * x 3) ^ 4 *
        ((x 1 * x 2 * x 3 * x 4 * x 0) ^ 2 * (x 1 * x 2 * x 3) ^ 4 *
          ((x 1 * x 2 * x 3 * x 4 * x 0) ^ 2)⁻¹) *
        ((x 1 * x 2 * x 3 * x 4 * x 0) ^ 4 * (x 1 * x 2 * x 3) ^ 4 *
          ((x 1 * x 2 * x 3 * x 4 * x 0) ^ 4)⁻¹) := by
  have h := hx.lift_eq (k := 200) (w := (of 1 * of 2 * of 3 * of 4 * of 0) ^ 6 *
    (of 1 ^ 2 * of 3 ^ 2 * of 0 ^ 2)) (w' := (of 1 * of 2 * of 3) ^ 4 *
      ((of 1 * of 2 * of 3 * of 4 * of 0) ^ 2 * (of 1 * of 2 * of 3) ^ 4 *
        ((of 1 * of 2 * of 3 * of 4 * of 0) ^ 2)⁻¹) *
      ((of 1 * of 2 * of 3 * of 4 * of 0) ^ 4 * (of 1 * of 2 * of 3) ^ 4 *
        ((of 1 * of 2 * of 3 * of 4 * of 0) ^ 4)⁻¹)) (by decide +kernel)
  simpa only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of] using h

/-- **In genus two the relations of Birman and Hilden for the chain of the curves `1, 2, 3, 4, 0`
are equivalent to Wajnryb's.** -/
theorem genusTwoRelations_iff : GenusTwoRelations x ↔ Published2.Wajnryb.Relations x 2 := by
  rw [relations_iff_official le_rfl, show 2 * 2 = 4 from rfl]
  set P := palindrome x 4 with hP
  have hP' : P = x 4 * x 3 * x 2 * x 1 * x 1 * x 2 * x 3 * x 4 := by
    simp [hP, palindrome, mul_assoc]
  set c := x 1 * x 2 * x 3 * x 4 * x 0 with hc
  set H := x 1 * x 2 * x 3 * x 4 * x 0 * x 0 * x 4 * x 3 * x 2 * x 1 with hH
  have hb : boundaryTwist x 1 = P * x 0 * P⁻¹ := rfl
  have hcH : H * c = c * (x 0 * P * x 0) := by rw [hP']; simp only [H, c, mul_assoc]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have hx := isBraidFive_iff.1 h₁
    have hk (i : ℕ) (h : vanishes (pattern 4) 100 (of 1 * of 2 * of 3 * of 4 * of 0 * of 0 * of 4 *
        of 3 * of 2 * of 1 * of i * (of i * (of 1 * of 2 * of 3 * of 4 * of 0 * of 0 * of 4 * of 3 *
          of 2 * of 1))⁻¹).toWord = true) : Commute H (x i) := by
      have := hx.lift_eq h
      simp only [map_mul, FreeGroup.lift_apply_of] at this
      exact this
    have h₀ : Commute H (x 0) := hk 0 (by decide +kernel)
    have hHc : Commute H c := (((h₄.mul_right (hk 2 (by decide +kernel))).mul_right
      (hk 3 (by decide +kernel))).mul_right (hk 4 (by decide +kernel))).mul_right h₀
    have hHP : H = x 0 * P * x 0 := mul_left_cancel (a := c) (by rw [← hcH, hHc.eq])
    have h₅ : Commute (x 0) P := by
      have := h₀.eq
      rw [hHP, mul_assoc, mul_assoc, mul_assoc (x 0) P, mul_right_inj, ← mul_assoc, ← mul_assoc,
        mul_left_inj] at this
      exact this.symm
    refine ⟨hx, ?_, fun h => absurd rfl h, by rwa [closingTwist_two hx]⟩
    have hCP : (x 1 * x 2 * x 3) ^ 4 * P * H = H * H := by
      rw [hHP, ← full_twist hx, h₂, ← hHP, ← pow_two, h₃]
    rw [hb, ← h₅.eq, mul_inv_cancel_right]
    exact mul_right_cancel (b := P)
      (by rw [mul_right_cancel hCP, hHP, mul_assoc, ← h₅.eq, mul_assoc])
  · rintro ⟨hx, h₂, -, h₄⟩
    rw [closingTwist_two hx] at h₄
    rw [hb, ← h₄.eq, mul_inv_cancel_right, ← pow_two] at h₂
    have hk (i j k : ℕ) (h : vanishes (pattern 4) 100
        ((of 1 * of 2 * of 3 * of 4 * of 0) ^ k * of i *
          (of j * (of 1 * of 2 * of 3 * of 4 * of 0) ^ k)⁻¹).toWord = true) :
        c ^ k * x i ^ 2 * (c ^ k)⁻¹ = x j ^ 2 := by
      have := hx.lift_eq h
      simp only [map_mul, map_pow, FreeGroup.lift_apply_of] at this
      rw [← conj_pow, this, mul_inv_cancel_right]
    obtain ⟨-, -, -, h₀⟩ := hasPattern_iff_chain.1 hx
    have h₆ : c ^ 6 = 1 := by
      have e : x 0 ^ 2 * x 1 ^ 2 * x 3 ^ 2 = x 1 ^ 2 * x 3 ^ 2 * x 0 ^ 2 := by
        rw [((h₀ 1 le_rfl (by omega) (by omega)).pow_pow 2 2).eq, mul_assoc,
          ((h₀ 3 (by omega) (by omega) (by omega)).pow_pow 2 2).eq, mul_assoc]
      have h := full_twist_lantern hx
      rw [h₂, hk 0 1 2 (by decide +kernel), hk 0 3 4 (by decide +kernel), e] at h
      exact mul_eq_right.1 h
    have hP₀ : x 0 * P * x 0 = (x 1 * x 2 * x 3) ^ 4 * P := by
      rw [h₂, pow_two, mul_assoc, ← h₄.eq, mul_assoc]
    have hc' (i : ℕ) (h : vanishes (pattern 4) 100
        ((of 1 * of 2 * of 3) ^ 4 * palindrome of 4 * of i *
          (of i * ((of 1 * of 2 * of 3) ^ 4 * palindrome of 4))⁻¹).toWord = true) :
        Commute (x 0 * P * x 0) (x i) := by
      have := hx.lift_eq h
      simp only [map_mul, map_pow, lift_palindrome, FreeGroup.lift_apply_of] at this
      rw [hP₀]
      exact this
    have h₁' := hc' 1 (by decide +kernel)
    have hcc : Commute (x 0 * P * x 0) c := (((h₁'.mul_right (hc' 2 (by decide +kernel))).mul_right
      (hc' 3 (by decide +kernel))).mul_right (hc' 4 (by decide +kernel))).mul_right
        (((Commute.refl _).mul_left h₄.symm).mul_left (Commute.refl _))
    have hHP : H = x 0 * P * x 0 := mul_right_cancel (b := c) (by rw [hcH, hcc.eq])
    rw [← hHP] at h₁'
    refine ⟨isBraidFive_iff.2 hx, h₆, ?_, h₁'⟩
    calc H ^ 2 = (x 1 * x 2 * x 3) ^ 4 * P * (x 0 * P * x 0) := by rw [← hP₀, hHP, pow_two]
      _ = 1 := by rw [← full_twist hx, h₆]

/-- The relations of genus two in the proof are the relations of Birman and Hilden for the chain of
the curves `1, 2, 3, 4, 0`. -/
theorem genusTwoRelations_iff_birmanHilden :
    GenusTwoRelations x ↔ Published2.BirmanHilden.Relations ![x 1, x 2, x 3, x 4, x 0] :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁.1, h₁.2⟩, h₂, h₃, h₄⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁.1, h₁.2⟩, h₂, h₃, h₄⟩⟩

/-- **The relations of the two versions of Wajnryb's presentation are equivalent** in every genus
from two on. -/
theorem hasRelations_iff (hg : 2 ≤ g) : HasRelations g x ↔ Published2.Wajnryb.Relations x g := by
  rcases hg.eq_or_lt with rfl | hg
  · exact genusTwoRelations_iff
  · rw [Surface.Wajnryb.hasRelations_iff hg, relations_iff hg]

end Published2.Links.Wajnryb
