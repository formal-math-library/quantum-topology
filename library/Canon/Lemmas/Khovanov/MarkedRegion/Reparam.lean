/-
Stacks that differ by a vertical reparametrisation.
-/
import Canon.BarNatan.EmbeddedCob3

/-!
# The laws of stacking, up to a vertical reparametrisation

A subset of `ℂ × ℝ` that is a product near its bottom is carried by an increasing change of the
vertical coordinate to its stack on a curtain, and the two stacks of three sets differ by such a
change too.  The change of coordinate depends only on the height of the product.

## Main results

* `Supplements.exists_reparam_curtain_below`, `Supplements.exists_reparam_curtain_above`,
  `Supplements.exists_reparam_assoc`.
-/

open Set BarNatan.EmbeddedCob3

namespace Supplements

/-- An increasing change of the vertical coordinate between the levels `0` and `1`. -/
structure IsReparam (φ : ℝ → ℝ) : Prop where
  continuous : Continuous φ
  strictMono : StrictMono φ
  eq_self : ∀ t ∉ Ioo (0 : ℝ) 1, φ t = t

/-- A set that is a product up to the level `ε` is a stack on a curtain, reparametrised. -/
theorem exists_reparam_curtain_below {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ φ, IsReparam φ ∧ ∀ (C : Set (ℂ × ℝ)) (S : Set ℂ),
      (∀ (z : ℂ) (t : ℝ), t ≤ ε → ((z, t) ∈ C ↔ z ∈ S ∧ 0 ≤ t)) → (∀ p ∈ C, p.2 ≤ 1) →
        ∀ (z : ℂ) (t : ℝ), (z, t) ∈ stack C (curtain S) ↔ (z, φ t) ∈ C := by
  set c : ℝ := 2 * ε / (1 + ε)
  have hc : c * (1 + ε) = 2 * ε := div_mul_cancel₀ _ (by positivity)
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by rw [div_lt_one (by positivity)]; linarith
  refine ⟨fun t => min t (max (c * t) (2 * t - 1)), ⟨by fun_prop, fun s t h =>
    min_lt_min h (max_lt_max (by nlinarith) (by linarith)), fun t ht => min_eq_left ?_⟩,
      fun C S hbot htop z t => ?_⟩
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    exact ht.elim (fun ht => le_max_of_le_left (by nlinarith)) fun ht =>
      le_max_of_le_right (by linarith)
  · show _ ↔ (z, min t (max (c * t) (2 * t - 1))) ∈ C
    rw [mem_stack]
    rcases le_total t ((1 + ε) / 2) with h | h
    · rw [max_eq_left (by nlinarith),
        hbot z (min t (c * t)) ((min_le_right _ _).trans (by nlinarith)), hbot z _ (by linarith),
        mem_curtain, ← and_or_left, le_min_iff]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · have : 0 ≤ t := by rcases h with h | h <;> linarith
        exact ⟨this, by positivity⟩
      · exact (le_total (2 * t) 1).imp (fun h1 => ⟨by linarith, h1⟩) fun h1 => by linarith
    · rw [max_eq_right (by nlinarith), or_iff_right fun h1 => by linarith [(mem_curtain.1 h1).2.2]]
      rcases lt_or_ge 1 t with h1 | h1
      · rw [min_eq_left (by linarith)]
        exact iff_of_false (fun h => by linarith [htop _ h]) fun h => by linarith [htop _ h]
      · rw [min_eq_right (by linarith)]

/-- A set that is a product from the level `1 - ε` on is a stack under a curtain, reparametrised. -/
theorem exists_reparam_curtain_above {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ φ, IsReparam φ ∧ ∀ (C : Set (ℂ × ℝ)) (S : Set ℂ),
      (∀ (z : ℂ) (t : ℝ), 1 - ε ≤ t → ((z, t) ∈ C ↔ z ∈ S ∧ t ≤ 1)) → (∀ p ∈ C, 0 ≤ p.2) →
        ∀ (z : ℂ) (t : ℝ), (z, t) ∈ stack (curtain S) C ↔ (z, φ t) ∈ C := by
  set c : ℝ := 2 * ε / (1 + ε)
  have hc : c * (1 + ε) = 2 * ε := div_mul_cancel₀ _ (by positivity)
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by rw [div_lt_one (by positivity)]; linarith
  refine ⟨fun t => max t (min (2 * t) (1 - c * (1 - t))), ⟨by fun_prop, fun s t h =>
    max_lt_max h (min_lt_min (by linarith) (by nlinarith)), fun t ht => max_eq_left ?_⟩,
      fun C S htop hbot z t => ?_⟩
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    exact ht.elim (fun ht => min_le_of_left_le (by linarith)) fun ht =>
      min_le_of_right_le (by nlinarith)
  · show _ ↔ (z, max t (min (2 * t) (1 - c * (1 - t)))) ∈ C
    rw [mem_stack]
    rcases le_total t ((1 - ε) / 2) with h | h
    · rw [min_eq_left (by nlinarith), or_iff_left fun h1 => by linarith [(mem_curtain.1 h1).2.1]]
      rcases lt_or_ge t 0 with h1 | h1
      · rw [max_eq_left (by linarith)]
        exact iff_of_false (fun h => by linarith [hbot _ h]) fun h => by linarith [hbot _ h]
      · rw [max_eq_right (by linarith)]
    · rw [min_eq_right (by nlinarith),
        htop z (max t (1 - c * (1 - t))) (le_trans (by nlinarith) (le_max_right _ _)),
        htop z _ (by linarith), mem_curtain, ← and_or_left, max_le_iff]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · have : t ≤ 1 := by rcases h with h | h <;> linarith
        exact ⟨this, by nlinarith⟩
      · exact (le_total (2 * t) 1).imp (fun h1 => h1) fun h1 => ⟨by linarith, by linarith⟩

/-- The two ways to stack three sets differ by a reparametrisation. -/
theorem exists_reparam_assoc : ∃ φ, IsReparam φ ∧ ∀ C D E : Set (ℂ × ℝ),
    (∀ p ∈ C, p.2 ∈ Icc (0 : ℝ) 1) → (∀ p ∈ D, p.2 ∈ Icc (0 : ℝ) 1) →
      (∀ p ∈ E, p.2 ∈ Icc (0 : ℝ) 1) → ∀ (z : ℂ) (t : ℝ),
        (z, t) ∈ stack (stack E D) C ↔ (z, φ t) ∈ stack E (stack D C) := by
  refine ⟨fun t => min t (max (t / 2) (max (t - 1 / 4) (2 * t - 1))), ⟨by fun_prop, fun s t h =>
    min_lt_min h (max_lt_max (by linarith) (max_lt_max (by linarith) (by linarith))), fun t ht =>
      min_eq_left ?_⟩, fun C D E hC hD hE z t => ?_⟩
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    exact ht.elim (fun ht => le_max_of_le_left (by linarith)) fun ht =>
      le_max_of_le_right (le_max_of_le_right (by linarith))
  · have key : ∀ {F : Set (ℂ × ℝ)}, (∀ p ∈ F, p.2 ∈ Icc (0 : ℝ) 1) → ∀ {a b : ℝ},
        (a ≠ b → a < 0 ∧ b < 0 ∨ 1 < a ∧ 1 < b) → ((z, a) ∈ F ↔ (z, b) ∈ F) := by
      intro F hF a b h
      rcases eq_or_ne a b with rfl | hab
      · rfl
      · refine iff_of_false (fun ha => ?_) fun hb => ?_
        · rcases h hab with h | h <;> linarith [(hF _ ha).1, (hF _ ha).2]
        · rcases h hab with h | h <;> linarith [(hF _ hb).1, (hF _ hb).2]
    generalize hr : min t (max (t / 2) (max (t - 1 / 4) (2 * t - 1))) = r
    have hr' : t ≤ 0 ∧ r = t ∨ (0 ≤ t ∧ t ≤ 1 / 2) ∧ r = t / 2 ∨
        (1 / 2 ≤ t ∧ t ≤ 3 / 4) ∧ r = t - 1 / 4 ∨ (3 / 4 ≤ t ∧ t ≤ 1) ∧ r = 2 * t - 1 ∨
          1 ≤ t ∧ r = t := by
      subst hr
      rcases le_total t 0 with h | h
      · exact Or.inl ⟨h, min_eq_left (le_max_of_le_left (by linarith))⟩
      rcases le_total t (1 / 2) with h' | h'
      · refine Or.inr (Or.inl ⟨⟨h, h'⟩, ?_⟩)
        rw [max_eq_left (max_le (by linarith) (by linarith)), min_eq_right (by linarith)]
      rcases le_total t (3 / 4) with h'' | h''
      · refine Or.inr (Or.inr (Or.inl ⟨⟨h', h''⟩, ?_⟩))
        rw [max_eq_left (b := 2 * t - 1) (by linarith), max_eq_right (by linarith),
          min_eq_right (by linarith)]
      rcases le_total t 1 with h3 | h3
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h'', h3⟩, ?_⟩)))
        rw [max_eq_right (b := 2 * t - 1) (by linarith), max_eq_right (by linarith),
          min_eq_right (by linarith)]
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨h3, min_eq_left (le_max_of_le_right (le_max_of_le_right (by linarith)))⟩)))
    refine (or_congr (key hC ?_) (or_congr (key hD ?_) (key hE ?_))).trans or_assoc.symm
    all_goals
      intro h
      rcases lt_or_gt_of_ne h with h | h <;>
      rcases hr' with ⟨h1, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩ |
        ⟨h1, rfl⟩ <;>
      first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr ⟨by linarith, by linarith⟩

end Supplements
