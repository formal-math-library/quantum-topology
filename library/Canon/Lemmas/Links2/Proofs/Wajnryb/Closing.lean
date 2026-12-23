/-
The twist about the last curve of the chain in Wajnryb's presentation.
-/
import Canon.Lemmas.Links2.Proofs.Wajnryb.Shift

/-!
# The twist about the last curve of the chain

The proof of Wajnryb's presentation and its official version reach the twist about the curve that
prolongs the chain in different ways. The proof goes from the circle round the first holes to that
round one more hole, which is the outer boundary circle of a lantern. The official version uses in
addition the twists about the other boundary circles of neighbourhoods of longer and longer parts of
the chain. The braid relations and the lantern relation suffice to see that they reach the same
element.

## Main result

* `Published2.Links.Wajnryb.closingTwist_eq`
-/

open FreeGroup (of lift)
open Surface.Wajnryb Published2.Wajnryb

namespace Published2.Links.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G} {n : ℕ}

/-- The circles round the first holes in the configurations further on. -/
theorem shift_iterate (x : ℕ → G) (j : ℕ) : shift^[j] x 0 = holesWord x (j + 2) ∧
    shift^[j] x 1 = holesWord x (j + 1) ∧ ∀ a, shift^[j] x (a + 2) = x (2 * j + (a + 2)) := by
  induction j with
  | zero => simp [holesWord]
  | succ j ih =>
    obtain ⟨h₀, h₁, h⟩ := ih
    simp only [Function.iterate_succ_apply', shift]
    refine ⟨?_, h₀, fun a => ?_⟩
    · have hy : (fun a => if a = 0 then holesWord x (j + 2) else
          if a = 1 then holesWord x (j + 1) else x (2 * j + a)) = shift^[j] x := by
        funext a
        rcases a with _ | _ | a
        · exact h₀.symm
        · exact h₁.symm
        · exact (h a).symm
      simp only [holesWord, hy, lanternWord, Matrix.cons_val, h₀]
    · rw [h (a + 2)]
      congr 1
      omega

/-- The value of a word `v i` in the generators. -/
theorem lift_boundaryTwist (i : ℕ) : lift x (boundaryTwist of i) = boundaryTwist x i := by
  rw [map_boundaryTwist, lift_comp_of]

/-- The element that carries the circle round the first holes to the other boundary circle of a
neighbourhood of the chain. -/
private def carrier (y : ℕ → G) : G := y 6 * y 5 * y 4 * y 0 * y 3 * y 4 * y 5 * y 6

/-- The second of the words `v i` in terms of the lantern. -/
private theorem boundaryTwist_two (hx : HasPattern (pattern 6) x) :
    boundaryTwist x 2 = carrier x * lanternWord x 2 * (carrier x)⁻¹ := by
  have h := hx.lift_eq (k := 200) (w := boundaryTwist of 2)
    (w' := carrier of * lanternWord of 2 * (carrier of)⁻¹) (by decide +kernel)
  simpa only [carrier, map_mul, map_inv, lift_boundaryTwist, lift_lanternWord,
    FreeGroup.lift_apply_of] using h

/-- In genus two the last curve of the chain is the curve `0`. -/
theorem closingTwist_two (hx : HasPattern (pattern 4) x) : closingTwist x 2 = x 0 := by
  have h := hx.lift_eq (k := 200) (w := closingTwist of 2) (w' := of 0) (by decide +kernel)
  simpa only [closingTwist, map_mul, map_inv, lift_boundaryTwist, FreeGroup.lift_apply_of] using h

/-- The word that carries one circle round the first holes to the next does so. -/
private theorem carrier_conj (hx : HasPattern (pattern 6) x) :
    (x 3 * x 4 * x 5 * x 6)⁻¹ * (carrier x * lanternWord x 2 * (carrier x)⁻¹) * (x 6 * x 5 * x 4) *
      x 0 * ((x 3 * x 4 * x 5 * x 6)⁻¹ * (carrier x * lanternWord x 2 * (carrier x)⁻¹) *
        (x 6 * x 5 * x 4))⁻¹ = lanternWord x 2 := by
  have h := hx.lift_eq (k := 200) (w := (of 3 * of 4 * of 5 * of 6)⁻¹ *
    (carrier of * lanternWord of 2 * (carrier of)⁻¹) * (of 6 * of 5 * of 4) * of 0 *
      ((of 3 * of 4 * of 5 * of 6)⁻¹ * (carrier of * lanternWord of 2 * (carrier of)⁻¹) *
        (of 6 * of 5 * of 4))⁻¹) (w' := lanternWord of 2) (by decide +kernel)
  simpa only [carrier, map_mul, map_inv, lift_lanternWord, FreeGroup.lift_apply_of] using h

/-- The other boundary circle of a longer chain. -/
private theorem carrier_shift (hx : HasPattern (pattern 8) x)
    (hl : x 0 * lanternWord x 1 * lanternWord x 0 = x 1 * x 3 * x 5 * lanternWord x 2) :
    (x 6 * x 7 * x 5 * x 6 * (x 4 * x 5 * x 3 * x 4))⁻¹ *
      (carrier x * lanternWord x 2 * (carrier x)⁻¹) *
        (x 6 * x 7 * x 5 * x 6 * (x 4 * x 5 * x 3 * x 4)) =
      carrier (shift x) * lanternWord (shift x) 2 * (carrier (shift x))⁻¹ := by
  have h₁ := hx.lift_eq (k := 200)
    (w := (of 6 * of 7 * of 5 * of 6 * (of 4 * of 5 * of 3 * of 4))⁻¹ * carrier of)
    (w' := (of 7 * of 6 * of 5 * of 4)⁻¹ * (of 0 * of 4 * of 5 * of 6)) (by decide +kernel)
  have h₂ := (hasPattern_shift hx (by omega) hl).lift_eq (k := 200)
    (w := (of 5 * of 4 * of 3 * of 2)⁻¹ * (of 1 * of 2 * of 3 * of 4) * of 0 *
      ((of 5 * of 4 * of 3 * of 2)⁻¹ * (of 1 * of 2 * of 3 * of 4))⁻¹)
    (w' := carrier of * lanternWord of 2 * (carrier of)⁻¹) (by decide +kernel)
  simp only [carrier, map_mul, map_inv, lift_lanternWord, FreeGroup.lift_apply_of] at h₁ h₂
  rw [carrier, carrier, ← h₂]
  show _ = (x 7 * x 6 * x 5 * x 4)⁻¹ * (x 0 * x 4 * x 5 * x 6) * lanternWord x 2 *
    ((x 7 * x 6 * x 5 * x 4)⁻¹ * (x 0 * x 4 * x 5 * x 6))⁻¹
  rw [← h₁]
  group

/-- The words of the official presentation in the configurations further on. -/
private theorem closing_aux (hx : HasPattern (pattern n) x)
    (hl : x 0 * lanternWord x 1 * lanternWord x 0 = x 1 * x 3 * x 5 * lanternWord x 2) (j : ℕ)
    (hj : 2 * j + 6 ≤ n) :
    let y := shift^[j] x
    HasPattern (pattern (n - 2 * j)) y ∧
      y 0 * lanternWord y 1 * lanternWord y 0 = y 1 * y 3 * y 5 * lanternWord y 2 ∧
        boundaryTwist x (j + 2) = carrier y * lanternWord y 2 * (carrier y)⁻¹ ∧
          closingTwist x (j + 2) = y 0 := by
  induction j with
  | zero => exact ⟨hx, hl, boundaryTwist_two (hx.mono hj), closingTwist_two (hx.mono (by omega))⟩
  | succ j ih =>
    obtain ⟨hy, hly, hb, hc⟩ := ih (by omega)
    obtain ⟨-, -, h⟩ := shift_iterate x j
    simp only [Function.iterate_succ_apply']
    set y := shift^[j] x
    have h₃ : y 3 = x (2 * j + 3) := h 1
    have h₄ : y 4 = x (2 * j + 4) := h 2
    have h₅ : y 5 = x (2 * j + 5) := h 3
    have h₆ : y 6 = x (2 * j + 6) := h 4
    have h₇ : y 7 = x (2 * j + 7) := h 5
    refine ⟨hasPattern_shift (hy.mono (by omega)) (by omega) hly,
      lantern_shift (hy.mono (by omega)) hly, ?_, ?_⟩
    · rw [← carrier_shift (hy.mono (by omega)) hly, ← hb, h₃, h₄, h₅, h₆, h₇]
      rfl
    · rw [show shift y 0 = lanternWord y 2 from rfl, ← carrier_conj (hy.mono (by omega)), ← hb,
        ← hc, h₃, h₄, h₅, h₆]
      rfl

/-- **The two words for the twist about the last curve of the chain agree** on elements with the
braid relations and the lantern relation. -/
theorem closingTwist_eq {g : ℕ} (hg : 3 ≤ g) (hx : HasPattern (pattern (2 * g)) x)
    (hl : x 0 * lanternWord x 1 * lanternWord x 0 = x 1 * x 3 * x 5 * lanternWord x 2) :
    closingTwist x g = holesWord x g := by
  obtain ⟨j, rfl⟩ : ∃ j, g = j + 3 := ⟨g - 3, by omega⟩
  obtain ⟨hy, -, hb, hc⟩ := closing_aux hx hl j (by omega)
  obtain ⟨-, -, h⟩ := shift_iterate x j
  have h₁ := (shift_iterate x (j + 1)).1
  rw [Function.iterate_succ_apply'] at h₁
  set y := shift^[j] x
  have h₃ : y 3 = x (2 * j + 3) := h 1
  have h₄ : y 4 = x (2 * j + 4) := h 2
  have h₅ : y 5 = x (2 * j + 5) := h 3
  have h₆ : y 6 = x (2 * j + 6) := h 4
  rw [← h₁, show shift y 0 = lanternWord y 2 from rfl, ← carrier_conj (hy.mono (by omega)), ← hb,
    ← hc, h₃, h₄, h₅, h₆]
  rfl

end Published2.Links.Wajnryb
