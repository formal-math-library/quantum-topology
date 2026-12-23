/-
Cyclic orders at the rim of a convex set when one direction out of it is changed.
-/
import Canon.Lemmas.FloerLinks.Locality.Orders

/-!
# Orders at the rim

A direction that leaves a strictly convex set at a point of its rim lies on one side of all
directions into the set.  So among directions into the set it may be replaced by any other that
leaves there, and all cyclic orders are kept.

## Main results

* `Surroundings.turnsLeft_moved`: cyclic orders with another direction out of the set.
-/

open GlFoam Set

namespace GlFoam

/-- Directions in the order of a turn are no positive multiples of each other. -/
theorem TurnsLeft.ne_smul {a b c : ℝ × ℝ} (h : TurnsLeft a b c) {l : ℝ} (hl : 0 < l) :
    b ≠ l • a := by
  rintro rfl
  have h₁ : det2 a (l • a) = 0 := by simp [det2]; ring
  have h₂ : det2 (l • a) c = -l * det2 c a := by simp [det2]; ring
  simp only [TurnsLeft, h₁, h₂, lt_self_iff_false, false_and, and_false, or_false, false_or] at h
  nlinarith [h.1, h.2, mul_pos hl h.2]

/-- Directions in the order of a turn are not zero. -/
theorem TurnsLeft.ne_zero {a b c : ℝ × ℝ} (h : TurnsLeft a b c) : a ≠ 0 := by
  rintro rfl
  simp [TurnsLeft, det2] at h

end GlFoam

namespace FloerLinks.TangleMaps.Surroundings

variable {U : Set (ℝ × ℝ)} {p x x' : ℝ × ℝ}

/-- What leaves a convex set at a point is no combination of directions into it. -/
theorem leaving_ne_combination (hU : Convex ℝ U) (hp : p ∈ U) (hx : x ≠ p)
    (hout : ∀ y ∈ segment ℝ p x, y ∈ U → y = p) {A B : ℝ × ℝ} (hA : A ∈ U) (hB : B ∈ U) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : x - p ≠ α • (A - p) + β • (B - p) := by
  intro e
  have hs : 0 < 1 + α + β := by positivity
  refine hx (sub_eq_zero.1 ((smul_eq_zero.1 (?_ : (1 + α + β)⁻¹ • (x - p) = 0)).resolve_left
    (inv_ne_zero hs.ne')))
  refine add_eq_left.1 (hout (p + (1 + α + β)⁻¹ • (x - p)) ?_ ?_)
  · rw [segment_eq_image']
    exact ⟨_, ⟨inv_nonneg.2 hs.le, inv_le_one_of_one_le₀ (by linarith)⟩, rfl⟩
  · have : p + (1 + α + β)⁻¹ • (x - p) =
        (1 + α + β)⁻¹ • p + ((1 + α + β)⁻¹ * α) • A + ((1 + α + β)⁻¹ * β) • B := by
      have h1 : (1 + α + β)⁻¹ * (1 + α + β) = 1 := inv_mul_cancel₀ hs.ne'
      rw [e]
      linear_combination (norm := module) (-h1) • p
    rw [this]
    have h := hU.sum_mem (t := Finset.univ)
      (w := ![(1 + α + β)⁻¹, (1 + α + β)⁻¹ * α, (1 + α + β)⁻¹ * β]) (z := ![p, A, B])
      (fun i _ => by fin_cases i <;> simp <;> positivity)
      (by simp [Fin.sum_univ_three]; field_simp) fun i _ => by fin_cases i <;> simp [hp, hA, hB]
    simpa [Fin.sum_univ_three] using h

/-- **One direction out of the set for another.**  Its order with two directions into the set is
kept. -/
theorem turnsLeft_of_leaving (hU : StrictConvex ℝ U) (hp : p ∈ U) (hpi : p ∉ interior U)
    (hx : x ≠ p) (hx' : x' ≠ p) (hout : ∀ y ∈ segment ℝ p x, y ∈ U → y = p)
    (hout' : ∀ y ∈ segment ℝ p x', y ∈ U → y = p) {A B : ℝ × ℝ} (hA : A ∈ U) (hB : B ∈ U)
    (h : TurnsLeft (x - p) (A - p) (B - p)) : TurnsLeft (x' - p) (A - p) (B - p) := by
  have hne := fun {α β : ℝ} => leaving_ne_combination (α := α) (β := β) hU.convex hp hx hout hA hB
  have hne' := fun {α β : ℝ} =>
    leaving_ne_combination (α := α) (β := β) hU.convex hp hx' hout' hA hB
  have inv : ∀ {a b : ℝ × ℝ} {l : ℝ}, 0 < l → b = l • a → a = l⁻¹ • b := fun hl e => by
    rw [e, inv_smul_smul₀ hl.ne']
  rcases det2_two_pos_or_two_neg (sub_ne_zero.2 hx') h.rotate.ne_zero
    (fun l hl e => hne' (inv_nonneg.2 hl.le) le_rfl (by rw [zero_smul, add_zero]; exact inv hl e))
    (fun l hl => h.rotate.ne_smul hl)
    (fun l hl e => hne' le_rfl hl.le (by rw [zero_smul, zero_add]; exact e))
    (fun l hl e => hne' le_rfl (inv_nonneg.2 hl.le) (by rw [zero_smul, zero_add]; exact inv hl e))
    h.rotate.rotate.ne_zero with q | q
  · exact q
  · refine absurd ⟨h, ?_⟩ (Locality.not_turnsLeft_both hU hpi hA hB (w' := x' - p)
      (fun α β hα hβ => hne hα hβ) fun α β hα hβ => hne' hα hβ)
    have anti : ∀ a b : ℝ × ℝ, det2 a b = -det2 b a := fun a b => by simp only [det2]; ring
    unfold TurnsLeft
    rw [anti (x' - p) (B - p), anti (B - p) (A - p), anti (A - p) (x' - p)]
    simp only [neg_pos]
    tauto

/-- **Cyclic orders at the rim are kept.**  Each of the directions points into the set, or is
changed from one direction out of the set to another. -/
theorem turnsLeft_moved (hU : StrictConvex ℝ U) (hp : p ∈ U) (hpi : p ∉ interior U)
    (hx : x ≠ p) (hx' : x' ≠ p) (hout : ∀ y ∈ segment ℝ p x, y ∈ U → y = p)
    (hout' : ∀ y ∈ segment ℝ p x', y ∈ U → y = p) {ι : Type*} {u u' : ι → ℝ × ℝ}
    (h : ∀ i, (∃ A ∈ U, u i = A - p ∧ u' i = A - p) ∨
      ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), u i = c • (x - p) ∧ u' i = c' • (x' - p)) {i j k : ι}
    (ht : TurnsLeft (u i) (u j) (u k)) : TurnsLeft (u' i) (u' j) (u' k) := by
  have one : ∀ {i j k : ι}, TurnsLeft (u i) (u j) (u k) →
      (∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), u i = c • (x - p) ∧ u' i = c' • (x' - p)) →
      TurnsLeft (u' i) (u' j) (u' k) := by
    rintro i j k ht ⟨c, hc, c', hc', e, e'⟩
    have far : ∀ {a b : ι}, TurnsLeft (u i) (u a) (u b) ∨ TurnsLeft (u i) (u b) (u a) →
        ∃ A ∈ U, u a = A - p ∧ u' a = A - p := fun {a b} hab => (h a).resolve_right
      fun ⟨d, hd, _, _, q, _⟩ => by
        have e₁ : u a = (d / c) • u i := by
          rw [q, e, smul_smul, div_mul_cancel₀ _ hc.ne']
        have e₂ : u i = (c / d) • u a := by
          rw [q, e, smul_smul, div_mul_cancel₀ _ hd.ne']
        rcases hab with hab | hab
        exacts [hab.ne_smul (div_pos hd hc) e₁, hab.rotate.rotate.ne_smul (div_pos hc hd) e₂]
    obtain ⟨A, hA, q₁, q₁'⟩ := far (Or.inl ht)
    obtain ⟨B, hB, q₂, q₂'⟩ := far (Or.inr ht)
    rw [q₁', q₂', e', ← one_smul ℝ (A - p), ← one_smul ℝ (B - p),
      turnsLeft_smul_each hc' one_pos one_pos]
    rw [q₁, q₂, e, ← one_smul ℝ (A - p), ← one_smul ℝ (B - p),
      turnsLeft_smul_each hc one_pos one_pos] at ht
    exact turnsLeft_of_leaving hU hp hpi hx hx' hout hout' hA hB ht
  rcases h i with ⟨A, -, e₁, e₁'⟩ | hi
  · rcases h j with ⟨B, -, e₂, e₂'⟩ | hj
    · rcases h k with ⟨C, -, e₃, e₃'⟩ | hk
      · rwa [e₁', e₂', e₃', ← e₁, ← e₂, ← e₃]
      · exact (one ht.rotate.rotate hk).rotate
    · exact (one ht.rotate hj).rotate.rotate
  · exact one ht hi

end FloerLinks.TangleMaps.Surroundings
