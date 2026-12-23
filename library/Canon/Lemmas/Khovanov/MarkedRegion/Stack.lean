/-
The Euler characteristic of a surface on top of another one.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.BarNatan.Underlying.LevelCut

/-!
# The Euler characteristic of a stack

Two sets over the plane, with levels between `0` and `1`, are put on top of each other.  If they are
vertical near the ends, the Euler characteristic of the stack is the sum of theirs minus the one of
the section in the middle.

## Main result

* `Supplements.MarkedRegion.eulerCharacteristic_stack`
-/

open Set AlgebraicTopology BarNatan.EmbeddedCob3

noncomputable section

namespace Supplements.MarkedRegion

variable {C D : Set (ℂ × ℝ)} {S : Set ℂ}

/-- **The Euler characteristic of a stack** is the sum of those of its two parts minus the one of
their common section. -/
theorem eulerCharacteristic_stack (hC : ∀ p ∈ C, p.2 ∈ Icc (0 : ℝ) 1)
    (hD : ∀ p ∈ D, p.2 ∈ Icc (0 : ℝ) 1) (hCv : IsVertical C) (hDv : IsVertical D)
    (hCS : ∀ z, (z, (0 : ℝ)) ∈ C ↔ z ∈ S) (hDS : ∀ z, (z, (1 : ℝ)) ∈ D ↔ z ∈ S)
    (hCf : ∃ N, IsHomologyFinite C N) (hDf : ∃ N, IsHomologyFinite D N)
    (hSf : ∃ N, IsHomologyFinite S N) :
    eulerCharacteristic (stack C D) =
      eulerCharacteristic C + eulerCharacteristic D - eulerCharacteristic S := by
  obtain ⟨ε, hε, hCv⟩ := hCv
  obtain ⟨δ, hδ, hDv⟩ := hDv
  have hmem : ∀ z t, (z, t) ∈ stack C D ↔ (z, 2 * t) ∈ D ∨ (z, 2 * t - 1) ∈ C := fun _ _ => Iff.rfl
  -- the levels near the middle
  have hmid : ∀ z t, |t - 1 / 2| < min ε δ / 2 → ((z, t) ∈ stack C D ↔ z ∈ S) := fun z t ht => by
    have h1 := abs_lt.1 ht
    have h2 := min_le_left ε δ
    have h3 := min_le_right ε δ
    rw [hmem]
    rcases lt_trichotomy t (1 / 2) with h | rfl | h
    · rw [or_iff_left fun h' => by linarith [(hC _ h').1],
        (hDv z (2 * t)).2 (by linarith) (by linarith), hDS]
    · norm_num [hCS, hDS]
    · rw [or_iff_right fun h' => by linarith [(hD _ h').2],
        (hCv z (2 * t - 1)).1 (by linarith) (by linarith), hCS]
  have hpos : 0 < min ε δ / 2 := half_pos (lt_min hε hδ)
  have hhalf : ∀ z, (z, (1 / 2 : ℝ)) ∈ stack C D ↔ z ∈ S := fun z => hmid z _ (by simpa using hpos)
  -- the three parts
  let r : ℝ → ℂ × ℝ ≃ₜ ℂ × ℝ := fun c => (Homeomorph.refl ℂ).prodCongr
    ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).trans (Homeomorph.addRight (-c)))
  have e₁ : ↥(stack C D ∩ Prod.snd ⁻¹' Ici (1 / 2)) ≃ₜ C := (r 1).subtype fun p => by
    show ((p.1, 2 * p.2) ∈ D ∨ (p.1, 2 * p.2 - 1) ∈ C) ∧ 1 / 2 ≤ p.2 ↔ (p.1, 2 * p.2 - 1) ∈ C
    refine ⟨fun ⟨h, h'⟩ => h.elim (fun h => ?_) id, fun h => ⟨Or.inr h, by linarith [(hC _ h).1]⟩⟩
    have h1 : 2 * p.2 = 1 := le_antisymm (hD _ h).2 (by linarith)
    rw [h1, sub_self, hCS, ← hDS, ← h1]
    exact h
  have e₂ : ↥(stack C D ∩ Prod.snd ⁻¹' Iic (1 / 2)) ≃ₜ D := (r 0).subtype fun p => by
    show ((p.1, 2 * p.2) ∈ D ∨ (p.1, 2 * p.2 - 1) ∈ C) ∧ p.2 ≤ 1 / 2 ↔ (p.1, 2 * p.2 + -0) ∈ D
    rw [neg_zero, add_zero]
    refine ⟨fun ⟨h, h'⟩ => h.elim id fun h => ?_, fun h => ⟨Or.inl h, by linarith [(hD _ h).2]⟩⟩
    have h1 : 2 * p.2 - 1 = 0 := le_antisymm (by linarith) (hC _ h).1
    rw [sub_eq_zero.1 h1, hDS, ← hCS, ← h1]
    exact h
  have e₃ : ↥(stack C D ∩ Prod.snd ⁻¹' {1 / 2}) ≃ₜ S :=
    { toFun := fun p => ⟨p.1.1, (hmid p.1.1 p.1.2 (by
        rwa [show p.1.2 = 1 / 2 from p.2.2, sub_self, abs_zero])).1 p.2.1⟩
      invFun := fun z => ⟨(z, 1 / 2), (hhalf _).2 z.2, rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl p.2.2.symm)
      right_inv := fun z => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [BarNatan.Underlying.eulerCharacteristic_cut
    (fun z t ht => (hmid z t ht).trans (hhalf z).symm) hpos
    (hCf.imp fun _ h => h.of_homeomorph e₁.symm) (hDf.imp fun _ h => h.of_homeomorph e₂.symm)
    (hSf.imp fun _ h => h.of_homeomorph e₃.symm), eulerCharacteristic_eq_of_homeomorph e₁,
    eulerCharacteristic_eq_of_homeomorph e₂, eulerCharacteristic_eq_of_homeomorph e₃]

end Supplements.MarkedRegion

end
