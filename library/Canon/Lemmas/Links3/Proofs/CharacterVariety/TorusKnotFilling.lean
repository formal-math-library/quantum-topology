import Canon.Lemmas.Links3.CharacterVariety.DehnFilling
import Canon.Other.Proofs.Lemmas.CharacterVariety.TorusKnotFillingCount
import Canon.Published3.CharacterVariety.DehnFilling
import Canon.Published3.CharacterVariety.TorusKnotSlope

/-!
# Characters of the fillings of a torus knot exterior

Some proofs define the meridian and the slopes of the torus knot `T(2, 2n+1)` in the generators `a`
and `b` of its group, for a natural number `n`, and the characters of a filling as those of the
representations that send the slope to the identity. These are the official ones.

## Main results

* `meridian_eq`, `slopeElement_eq`: the meridian and the slopes.
* `slopeCharacters_eq`, `abelianPart_eq`: the characters of a filling, and the abelian ones;
  `abelianPart_eq_inter`: the latter in a group that `a` and `b` need not generate.
-/

open CharacterVariety
open scoped commutatorElement

namespace Published3.Links.TorusKnotFilling

open Canon.CharacterVariety.TorusKnotFilling

/-- **The meridian.** At the generators `a` and `b` of the group `⟨a, b | a² = b²ⁿ⁺¹⟩` the meridian
of the proofs is the official one. -/
theorem meridian_eq (n : ℕ) :
    meridian n (.of 0 : TorusKnotGroup n) (.of 1) = TorusKnotGroup.meridian n := by
  rw [TorusKnotGroup.meridian, zpow_neg, zpow_natCast, meridian]

/-- **Slopes.** At the generators `a` and `b` of the group `⟨a, b | a² = b²ⁿ⁺¹⟩` the element of
slope `p/q` of the proofs is the official one. -/
theorem slopeElement_eq (n : ℕ) (p q : ℤ) :
    slopeElement n p q (.of 0 : TorusKnotGroup n) (.of 1) = torusKnotSlope n p q := by
  have h : (-4 * n - 2 : ℤ) = -((4 * n + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [slopeElement, torusKnotSlope, TorusKnotGroup.longitude, meridian_eq, h, zpow_neg,
    zpow_natCast]

variable {G : Type*} [Group G] {a b : G}

/-- **Characters of a filling.** The characters of the representations that send the slope to the
identity are the official characters of the filling along the slope. -/
theorem slopeCharacters_eq (n : ℕ) (p q : ℤ) (a b : G) :
    slopeCharacters n p q a b =
      (↑) '' CharacterVariety.fillingCharacters (slopeElement n p q a b) := by
  ext χ
  constructor
  · rintro ⟨ρ, hs, rfl⟩
    refine ⟨characterMapB ρ, fun g => ?_, rfl⟩
    change character ρ (g * slopeElement n p q a b) = character ρ g
    rw [character, map_mul, hs, mul_one, character]
  · rintro ⟨⟨_, ρ, rfl⟩, h, rfl⟩
    exact CharacterVariety.exists_apply_eq_one h

/-- **Representations that send `a` and `b` to commuting matrices.** For any two elements `a` and
`b` of a group, the characters of the representations that send the slope to the identity and `a`
and `b` to commuting matrices are the official characters of the filling along the slope that are
also characters of the filling along the commutator of `a` and `b`. -/
theorem abelianPart_eq_inter (n : ℕ) (p q : ℤ) (a b : G) :
    abelianPart n p q a b = (↑) '' (CharacterVariety.fillingCharacters (slopeElement n p q a b) ∩
      CharacterVariety.fillingCharacters ⁅a, b⁆) := by
  ext χ
  constructor
  · rintro ⟨ρ, hs, hab, rfl⟩
    refine ⟨characterMapB ρ, ⟨fun g => ?_, fun g => ?_⟩, rfl⟩
    · change character ρ (g * slopeElement n p q a b) = character ρ g
      rw [character, map_mul, hs, mul_one, character]
    · change character ρ (g * ⁅a, b⁆) = character ρ g
      rw [character, map_mul, map_commutatorElement, commutatorElement_eq_one_iff_commute.2 hab,
        mul_one, character]
  · rintro ⟨⟨_, ρ, rfl⟩, ⟨hs, hab⟩, rfl⟩
    obtain ⟨σ, hσ, h⟩ := CharacterVariety.exists_forall_apply_eq_one ρ
    refine ⟨σ, h _ hs, ?_, hσ⟩
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact h _ hab

/-- **Abelian characters of a filling.** In a group that `a` and `b` generate, the characters of the
representations that send the slope to the identity and `a` and `b` to commuting matrices are the
official abelian characters of the filling along the slope. -/
theorem abelianPart_eq (hgen : Subgroup.closure {a, b} = ⊤) (n : ℕ) (p q : ℤ) :
    abelianPart n p q a b =
      (↑) '' CharacterVariety.abelianFillingCharacters (slopeElement n p q a b) := by
  ext χ
  constructor
  · rintro ⟨ρ, hs, hab, rfl⟩
    obtain ⟨χ, hχ, h⟩ := (slopeCharacters_eq n p q a b).le ⟨ρ, hs, rfl⟩
    have hcomm : IsMulCommutative (Subgroup.closure (ρ '' {a, b})) :=
      Subgroup.isMulCommutative_closure (by
        rintro _ ⟨_, rfl | rfl, rfl⟩ _ ⟨_, rfl | rfl, rfl⟩
        exacts [rfl, hab, hab.symm, rfl])
    have hmem (g : G) : ρ g ∈ Subgroup.closure (ρ '' {a, b}) := by
      rw [← MonoidHom.map_closure, hgen]
      exact Subgroup.mem_map_of_mem ρ (Subgroup.mem_top g)
    exact ⟨χ, ⟨hχ, ρ, fun g g' => setLike_mul_comm (hmem g) (hmem g'), h.symm⟩, h⟩
  · rintro ⟨χ, ⟨h, σ, hσ, hσχ⟩, rfl⟩
    have h2 : character σ (slopeElement n p q a b) = 2 := by
      have h1 := h 1
      change χ.1 (1 * slopeElement n p q a b) = χ.1 1 at h1
      rw [← hσχ, one_mul] at h1
      rw [h1]
      simp [character]
    obtain ⟨τ, hτ, hs, hτσ⟩ := CharacterVariety.exists_diagonal_apply_eq_one hσ h2
    refine ⟨τ, hs, ?_, hτσ.trans hσχ⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, (hτ a).1, (hτ a).2, (hτ b).1, (hτ b).2, mul_comm]

end Published3.Links.TorusKnotFilling
