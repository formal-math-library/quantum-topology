import Canon.CharacterVariety.Abelian
import Canon.Lemmas.CharacterVariety.Helling
import Canon.Lemmas.CharacterVariety.Reducibility
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Characters that do not see an element of the group

Let `χ` be the character of a representation of a group `G` in `SL₂(ℂ)`, and `s` an element of `G`
with `χ (g s) = χ g` for all `g`.  Then `χ` is the character of a representation that sends `s` to
the identity, and of a diagonal one if `χ` is the character of a representation with commutative
image.

For the group of a knot and `s = m^p ℓ^q`, with the meridian `m` and the longitude `ℓ`, these are
the characters of the Dehn filling of the knot exterior of slope `p/q`.
-/

namespace Published3.CharacterVariety

open _root_.CharacterVariety Matrix

variable {G : Type*} [Group G]

/-- Every character `χ` is the character of a representation that sends all elements `s` with
`χ (g s) = χ g` for all `g` to the identity. -/
theorem exists_forall_apply_eq_one (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    ∃ σ : G →* SpecialLinearGroup (Fin 2) ℂ, character σ = character ρ ∧
      ∀ s, (∀ g, character ρ (g * s) = character ρ g) → σ s = 1 := by
  have hcomm (a b : G) : character ρ (a * b) = character ρ (b * a) := by
    simp only [character, map_mul, SpecialLinearGroup.coe_mul]
    exact Matrix.trace_mul_comm _ _
  -- the elements that the character does not see form a normal subgroup
  let N : Subgroup G :=
    { carrier := {n | ∀ g, character ρ (g * n) = character ρ g}
      one_mem' := fun g => by rw [mul_one]
      mul_mem' := fun {a b} ha hb g => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by rw [← ha (g * a⁻¹), inv_mul_cancel_right] }
  have hN : N.Normal := ⟨fun n hn g k => by
    rw [← mul_assoc, hcomm, ← mul_assoc, ← mul_assoc, hn, mul_assoc, hcomm,
      mul_inv_cancel_right]⟩
  -- the character descends to the quotient, where Helling's theorem applies
  let f : G ⧸ N → ℂ := Quotient.lift (character ρ) fun a b hab => by
    have hab' : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.1 hab
    rw [← hab' a, mul_inv_cancel_left]
  have hone : f 1 = 2 := by
    change character ρ 1 = 2
    simp [character]
  have hmul (a b : G ⧸ N) : f (a * b) + f (a * b⁻¹) = f a * f b := by
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    change character ρ (a * b) + character ρ (a * b⁻¹) = character ρ a * character ρ b
    simp only [character, map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv]
    exact Matrix.trace_mul_add_trace_mul_adjugate _ _
  obtain ⟨τ, hτ⟩ := exists_rep_of_traceIdentity f hone hmul
  refine ⟨τ.comp (QuotientGroup.mk' N), funext fun g => hτ (g : G ⧸ N), fun s hs => ?_⟩
  have hs' : s ∈ N := hs
  rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff s).2 hs', map_one]

/-- A character `χ` with `χ (g s) = χ g` for all `g` is the character of a representation that
sends `s` to the identity. -/
theorem exists_apply_eq_one {ρ : G →* SpecialLinearGroup (Fin 2) ℂ} {s : G}
    (h : ∀ g, character ρ (g * s) = character ρ g) :
    ∃ σ : G →* SpecialLinearGroup (Fin 2) ℂ, σ s = 1 ∧ character σ = character ρ :=
  have ⟨σ, hσ, h1⟩ := exists_forall_apply_eq_one ρ
  ⟨σ, h1 s h, hσ⟩

/-- A diagonal matrix of determinant one and trace two is the identity. -/
theorem eq_one_of_diagonal {A : SpecialLinearGroup (Fin 2) ℂ} (h01 : A.1 0 1 = 0)
    (h10 : A.1 1 0 = 0) (htr : Matrix.trace A.1 = 2) : A = 1 := by
  have hdet := A.2
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hdet
  rw [Matrix.trace_fin_two] at htr
  have h0 : A.1 0 0 = 1 := by
    have hsq : (A.1 0 0 - 1) ^ 2 = 0 := by linear_combination A.1 0 0 * htr - hdet
    linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 hsq
  have h1 : A.1 1 1 = 1 := by linear_combination htr - h0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h01, h10]

/-- The character of a representation with commutative image is the character of a diagonal
representation. -/
theorem exists_diagonal {ρ : G →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : ∀ g h : G, ρ g * ρ h = ρ h * ρ g) :
    ∃ σ : G →* SpecialLinearGroup (Fin 2) ℂ,
      (∀ g, (σ g).1 0 1 = 0 ∧ (σ g).1 1 0 = 0) ∧ character σ = character ρ := by
  obtain ⟨v, hv, hv'⟩ := (forall_trace_commutator_eq_two_iff ρ).1 fun g h => by
    simp [hρ g h]
  obtain ⟨σ, hσ, hσρ, -⟩ := exists_diagonal_mem_closure_range_conjRep hv hv'
  exact ⟨σ, hσ, hσρ⟩

/-- A character `χ` of a representation with commutative image, with `χ s = 2`, is the character
of a diagonal representation that sends `s` to the identity. -/
theorem exists_diagonal_apply_eq_one {ρ : G →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : ∀ g h : G, ρ g * ρ h = ρ h * ρ g) {s : G} (h : character ρ s = 2) :
    ∃ σ : G →* SpecialLinearGroup (Fin 2) ℂ, (∀ g, (σ g).1 0 1 = 0 ∧ (σ g).1 1 0 = 0) ∧
      σ s = 1 ∧ character σ = character ρ := by
  obtain ⟨σ, hσ, hσρ⟩ := exists_diagonal hρ
  exact ⟨σ, hσ, eq_one_of_diagonal (hσ s).1 (hσ s).2 ((congrFun hσρ s).trans h), hσρ⟩

end Published3.CharacterVariety
