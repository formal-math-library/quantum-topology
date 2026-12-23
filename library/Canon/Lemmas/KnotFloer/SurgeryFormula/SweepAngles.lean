/-
The angles at which the waves and the heights of a sweep cross.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandModel
import Canon.Lemmas.KnotFloer.SurgeryFormula.ProductCrossings

/-!
# The crossings of a sweep

The waves of the translate, of the two moved families and of the cores cross at the angles where
`cos`, `8 sin - cos`, `4 sin - cos` or `sin` vanish, and the two heights at the meridian where two
humps take one value each, whatever the depth of the heights.  So a frame that keeps its lower
circles off finitely many points has no triple point among these curves.

## Main results

* `KnotFloer.SurgeryFormula.exists_crossingAngles`: finitely many angles a period.
* `KnotFloer.SurgeryFormula.wave_ne_wave`, `dippedHeight_ne_zero`,
  `loweredHeight_ne_dippedHeight`: no crossing elsewhere.
-/

open Set Real
open scoped Real
open FloerAnalysis.Isotopy (wave)

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- An angle at which `c sin = cos` is that of slope `c⁻¹` up to half turns. -/
private theorem exists_of_mul_sin_eq_cos {c y : ℝ} (hc : c ≠ 0) (h : c * sin y = cos y) :
    ∃ k : ℤ, y = arctan c⁻¹ + k * π := by
  have hs : sin (arctan c⁻¹) = c⁻¹ * cos (arctan c⁻¹) := by
    rw [← tan_mul_cos (cos_arctan_pos c⁻¹).ne', tan_arctan]
  have h0 : sin (y - arctan c⁻¹) = 0 := by
    rw [sin_sub, hs, ← h]
    field_simp
    ring
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h0
  exact ⟨k, by linarith⟩

/-- Half turns up to whole turns. -/
private theorem exists_turn (a : ℝ) (k : ℤ) :
    ∃ b ∈ ({a, a + π} : Set ℝ), ∃ l : ℤ, a + k * π = b + l * (2 * π) := by
  rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
  · exact ⟨a, .inl rfl, l, by push_cast; ring⟩
  · exact ⟨a + π, .inr rfl, l, by push_cast; ring⟩

/-- A hump takes a value at two points a period. -/
private theorem exists_hump_angles {w p v : ℝ} (hw : 0 < w) (hwπ : w ≤ π)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ A : Set ℝ, A.Finite ∧
      ∀ u, cosineHump w p u = v → ∃ a ∈ A, ∃ k : ℤ, u = a + k * (2 * π) := by
  obtain ⟨x, -, -, habove, hbelow⟩ := exists_cosineHump_crossings (p := p) hw hwπ hv
  refine ⟨{x, 2 * p - x, x + 2 * π}, toFinite _, fun u hu => ?_⟩
  have hT := Real.two_pi_pos
  have hmem := toIcoMod_mem_Ico hT x u
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at hmem
  set k := toIcoDiv hT x u
  have hv' : cosineHump w p (u - k * (2 * π)) = v := by
    rw [(cosineHump_spec w p).2.1.sub_int_mul_eq k, hu]
  refine ⟨u - k * (2 * π), ?_, k, by ring⟩
  by_contra hne
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  rcases lt_trichotomy (u - k * (2 * π)) (2 * p - x) with h | h | h
  · linarith [habove _ ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne.1), h⟩]
  · exact hne.2.1 h
  · linarith [hbelow _ ⟨h, hmem.2⟩]

/-- **The angles of the crossings**: finitely many a period, at a tunnel and, from the radius
opposite to the longitude, at the meridian. -/
theorem exists_crossingAngles :
    ∃ A B : Set ℝ, A.Finite ∧ B.Finite ∧
      (∀ y, cos y = 0 ∨ 8 * sin y = cos y ∨ 4 * sin y = cos y →
        ∃ a ∈ A, ∃ k : ℤ, y = a + k * (2 * π)) ∧
      ∀ u, cosineHump (2 / 5) 2 u = 2 / 3 ∨ cosineHump (1 / 4) (3 / 4) u = 1 / 2 →
        ∃ b ∈ B, ∃ k : ℤ, u = b + k * (2 * π) := by
  have hπ := Real.pi_gt_three
  obtain ⟨B₁, hB₁, h₁⟩ := exists_hump_angles (w := 2 / 5) (p := 2) (v := 2 / 3) (by norm_num)
    (by linarith) ⟨by norm_num, by norm_num⟩
  obtain ⟨B₂, hB₂, h₂⟩ := exists_hump_angles (w := 1 / 4) (p := 3 / 4) (v := 1 / 2) (by norm_num)
    (by linarith) ⟨by norm_num, by norm_num⟩
  refine ⟨{π / 2, π / 2 + π} ∪ {arctan 8⁻¹, arctan 8⁻¹ + π} ∪ {arctan 4⁻¹, arctan 4⁻¹ + π},
    B₁ ∪ B₂, toFinite _, hB₁.union hB₂, fun y hy => ?_, fun u hu => ?_⟩
  · rcases hy with h | h | h
    · obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 h
      obtain ⟨b, hb, l, hl⟩ := exists_turn (π / 2) k
      exact ⟨b, .inl (.inl hb), l, by rw [hk, ← hl]; ring⟩
    · obtain ⟨k, rfl⟩ := exists_of_mul_sin_eq_cos (by norm_num) h
      obtain ⟨b, hb, l, hl⟩ := exists_turn (arctan 8⁻¹) k
      exact ⟨b, .inl (.inr hb), l, hl⟩
    · obtain ⟨k, rfl⟩ := exists_of_mul_sin_eq_cos (by norm_num) h
      obtain ⟨b, hb, l, hl⟩ := exists_turn (arctan 4⁻¹) k
      exact ⟨b, .inr hb, l, hl⟩
  · rcases hu with h | h
    · obtain ⟨b, hb, k, hk⟩ := h₁ u h
      exact ⟨b, .inl hb, k, hk⟩
    · obtain ⟨b, hb, k, hk⟩ := h₂ u h
      exact ⟨b, .inr hb, k, hk⟩

/-- **No two of the waves cross** off the angles of the crossings. -/
theorem wave_ne_wave {y : ℝ} (h₀ : sin y ≠ 0) (h₁ : cos y ≠ 0) (h₂ : 8 * sin y ≠ cos y)
    (h₃ : 4 * sin y ≠ cos y) {v v' : ℝ × ℝ}
    (hv : v ∈ ({0, (1 / 4, 0), (0, 1 / 32), (0, 1 / 16)} : Set (ℝ × ℝ)))
    (hv' : v' ∈ ({0, (1 / 4, 0), (0, 1 / 32), (0, 1 / 16)} : Set (ℝ × ℝ))) (hne : v ≠ v') :
    wave v y ≠ wave v' y := by
  simp only [mem_insert_iff, mem_singleton_iff] at hv hv'
  intro h
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
    simp only [wave, Prod.fst_zero, Prod.snd_zero, zero_mul, zero_add, add_zero, ne_eq,
      not_true_eq_false] at h hne <;>
    first
      | exact h₀ (by linarith)
      | exact h₁ (by linarith)
      | exact h₂ (by linarith)
      | exact h₃ (by linarith)

/-- **The first height misses the meridian** off the angles of the crossings. -/
theorem dippedHeight_ne_zero {κ u : ℝ} (hκ : 0 ≤ κ) (h : cosineHump (2 / 5) 2 u ≠ 2 / 3) :
    dippedHeight κ u ≠ 0 := by
  intro h0
  obtain ⟨b0, -⟩ := (cosineHump_spec (1 / 4) π).2.2 u
  rcases (arc_eq_zero_or u).1 with e | e
  · simp only [dippedHeight, e] at h0
    nlinarith
  · simp only [dippedHeight, e] at h0
    exact h (by linarith)

/-- **The second height misses the first** off the angles of the crossings. -/
theorem loweredHeight_ne_dippedHeight {κ δ u : ℝ} (hδ : 0 < δ)
    (h : cosineHump (1 / 4) (3 / 4) u ≠ 1 / 2) : loweredHeight κ δ u ≠ dippedHeight κ u := by
  intro h0
  obtain ⟨a0, -⟩ := (cosineHump_spec (2 / 5) 2).2.2 u
  rcases (arc_eq_zero_or u).2 with e | e
  · simp only [loweredHeight, dippedHeight, e] at h0
    exact h (mul_left_cancel₀ (mul_ne_zero two_ne_zero hδ.ne') (by linarith))
  · simp only [loweredHeight, dippedHeight, e] at h0
    nlinarith

end KnotFloer.SurgeryFormula

end
