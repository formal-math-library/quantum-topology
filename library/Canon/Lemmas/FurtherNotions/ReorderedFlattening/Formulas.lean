/-
The formulas for flattened tetrahedra whose vertices are put in another order.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Inversion
import Canon.Lemmas.FurtherNotions.ReorderedFlattening

/-!
# Formulas for reordered vertices

Let `(z; p, q)` be a flattening with `z` in the upper half-plane. The even orders of the vertices of
its tetrahedron give the flattenings `(z; p, q)`, `(1 / (1 - z); q, -1 - p - q)` and
`(1 - 1 / z; -1 - p - q, p)`, the odd ones `(1 / z; -p, 1 + p + q)`, `(1 - z; -q, -p)` and
`(z / (z - 1); 1 + p + q, -q)`.

## Main results

* `FurtherNotions.exists_isReordering_even_iff`
* `FurtherNotions.exists_isReordering_odd_iff`
-/

noncomputable section

open Complex FurtherTheory FurtherTheory.FlattenedBlochGroup FlattenedBloch
open scoped Real

namespace FurtherNotions

variable {F G : Flattening}

/-- A permutation of the pairs of opposite edges comes from one of the vertices, of the same
sign. -/
theorem exists_perm_edgePair : ∀ τ : Equiv.Perm (Fin 3), ∃ σ : Equiv.Perm (Fin 4),
    Equiv.Perm.sign σ = Equiv.Perm.sign τ ∧
      ∀ a b, a ≠ b → edgePair (σ a) (σ b) = τ (edgePair a b) := by
  decide +kernel

/-- A permutation of the vertices permutes the pairs of opposite edges with the same sign. -/
theorem sign_eq_of_edgePair : ∀ (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 3)),
    (∀ a b, a ≠ b → edgePair (σ a) (σ b) = τ (edgePair a b)) →
      Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
  decide +kernel

/-- The orders of one sign are the permutations of the log-parameters with this sign. -/
theorem exists_isReordering_iff (ε : ℤˣ) :
    (∃ σ, Equiv.Perm.sign σ = ε ∧ IsReordering σ F G) ↔ ∃ τ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign τ = ε ∧ ∀ i, G.logParam (τ i) = ((ε : ℤ) : ℂ) * F.logParam i := by
  constructor
  · rintro ⟨σ, rfl, h⟩
    obtain ⟨τ, hτ⟩ := exists_edgePair σ
    refine ⟨τ, (sign_eq_of_edgePair σ τ hτ).symm, fun i => ?_⟩
    rw [(isReordering_iff hτ).1 h, zsmul_eq_mul]
  · rintro ⟨τ, hε, h⟩
    obtain ⟨σ, hσ, hτ⟩ := exists_perm_edgePair τ
    refine ⟨σ, hσ.trans hε, (isReordering_iff hτ).2 fun i => ?_⟩
    rw [h, hσ, hε, zsmul_eq_mul]

/-- A flattening with given log-parameters is the one that has them. -/
theorem forall_logParam_iff {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) {p q : ℤ} (τ : Equiv.Perm (Fin 3))
    (ε : ℂ) (h : ∀ i, (⟨⟨w, hw⟩, p, q⟩ : Flattening).logParam (τ i) = ε * F.logParam i) :
    (∀ i, G.logParam (τ i) = ε * F.logParam i) ↔ G.z.1 = w ∧ G.p = p ∧ G.q = q := by
  constructor
  · intro hG
    obtain rfl : G = ⟨⟨w, hw⟩, p, q⟩ := logParam_injective <| funext fun i => by
      obtain ⟨j, rfl⟩ := τ.surjective i
      rw [hG, h]
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨⟨w', hw'⟩, p', q'⟩ := G
    rintro ⟨rfl, rfl, rfl⟩
    exact h

/-- Logarithms of the shape parameters over the upper half-plane. -/
theorem log_shape_of_im_pos {z : ℂ} (hz : 0 < z.im) : log z⁻¹ = -log z ∧
    log (1 - z)⁻¹ = -log (1 - z) ∧ log (1 - z⁻¹) = log (1 - z) - log z + π * I ∧
    log (z / (z - 1)) = -(log (1 - z) - log z + π * I) := by
  have h₀ : z ≠ 0 := fun h => by simp [h] at hz
  have him : (1 - z⁻¹).im ≠ 0 := by
    rw [sub_im, one_im, inv_im, zero_sub, neg_div, neg_neg]
    exact (div_pos hz (normSq_pos.2 h₀)).ne'
  have inv : ∀ {w : ℂ}, w.im ≠ 0 → log w⁻¹ = -log w := fun {w} hw =>
    log_inv w fun e => hw (arg_eq_pi_iff.1 e).2
  refine ⟨inv hz.ne', inv (by simpa using hz.ne'), log_one_sub_inv hz, ?_⟩
  rw [show z / (z - 1) = (1 - z⁻¹)⁻¹ by field_simp, inv him, log_one_sub_inv hz]

/-- **The even orders of the vertices** of the flattening `(z; p, q)`, `z` in the upper half-plane,
give it or `(1 / (1 - z); q, -1 - p - q)` or `(1 - 1 / z; -1 - p - q, p)`. -/
theorem exists_isReordering_even_iff (hz : 0 < F.z.1.im) :
    (∃ σ, Equiv.Perm.sign σ = 1 ∧ IsReordering σ F G) ↔ G = F ∨
      (G.z.1 = 1 / (1 - F.z.1) ∧ G.p = F.q ∧ G.q = -1 - F.p - F.q) ∨
      (G.z.1 = 1 - 1 / F.z.1 ∧ G.p = -1 - F.p - F.q ∧ G.q = F.p) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_shape_of_im_pos hz
  have h₀ := F.z.2.1
  have h₁ := sub_ne_zero.2 F.z.2.2
  have h₁' := sub_ne_zero.2 F.z.2.2.symm
  have hs : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 ↔
      τ = 1 ∨ τ = (finRotate 3)⁻¹ ∨ τ = finRotate 3 := by decide
  have ha : 1 / (1 - F.z.1) ≠ 0 ∧ 1 / (1 - F.z.1) ≠ 1 := by
    refine ⟨one_div_ne_zero h₁', fun e => h₀ ?_⟩
    field_simp at e
    linear_combination e
  have hb : 1 - 1 / F.z.1 ≠ 0 ∧ 1 - 1 / F.z.1 ≠ 1 := by
    refine ⟨fun e => h₁ ?_, fun e => h₀ (by simpa using e)⟩
    field_simp at e
    linear_combination e
  have ea : 1 - (1 - F.z.1)⁻¹ = F.z.1 / (F.z.1 - 1) := by field_simp; ring
  have ka := forall_logParam_iff (F := F) (G := G) ha (p := F.q) (q := -1 - F.p - F.q)
    (finRotate 3)⁻¹ 1 fun i => by
      fin_cases i <;> simp [Flattening.logParam, h2, ea, h4] <;> ring
  have kb := forall_logParam_iff (F := F) (G := G) hb (p := -1 - F.p - F.q) (q := F.p)
    (finRotate 3) 1 fun i => by
      fin_cases i <;> simp [Flattening.logParam, h1, h3] <;> ring
  rw [exists_isReordering_iff, ← ka, ← kb]
  simp only [hs, or_and_right, exists_or, exists_eq_left, Units.val_one, Int.cast_one]
  refine or_congr ⟨fun h => logParam_injective (funext fun i => by simpa using h i), ?_⟩ Iff.rfl
  rintro rfl i
  simp

/-- **The odd orders of the vertices** of the flattening `(z; p, q)`, `z` in the upper half-plane,
give `(1 / z; -p, 1 + p + q)`, `(1 - z; -q, -p)` or `(z / (z - 1); 1 + p + q, -q)`. -/
theorem exists_isReordering_odd_iff (hz : 0 < F.z.1.im) :
    (∃ σ, Equiv.Perm.sign σ = -1 ∧ IsReordering σ F G) ↔
      (G.z.1 = 1 / F.z.1 ∧ G.p = -F.p ∧ G.q = 1 + F.p + F.q) ∨
      (G.z.1 = 1 - F.z.1 ∧ G.p = -F.q ∧ G.q = -F.p) ∨
      (G.z.1 = F.z.1 / (F.z.1 - 1) ∧ G.p = 1 + F.p + F.q ∧ G.q = -F.q) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_shape_of_im_pos hz
  have h₀ := F.z.2.1
  have h₁ := sub_ne_zero.2 F.z.2.2
  have h₁' := sub_ne_zero.2 F.z.2.2.symm
  have hs : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = -1 ↔
      τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 0 2 := by decide
  have ha : 1 / F.z.1 ≠ 0 ∧ 1 / F.z.1 ≠ 1 := by
    refine ⟨one_div_ne_zero h₀, fun e => h₁ ?_⟩
    field_simp at e
    linear_combination -e
  have hb : 1 - F.z.1 ≠ 0 ∧ 1 - F.z.1 ≠ 1 := ⟨h₁', fun e => h₀ (by linear_combination -e)⟩
  have hc : F.z.1 / (F.z.1 - 1) ≠ 0 ∧ F.z.1 / (F.z.1 - 1) ≠ 1 := by
    refine ⟨div_ne_zero h₀ h₁, fun e => one_ne_zero (α := ℂ) ?_⟩
    field_simp at e
    linear_combination e
  have ea : 1 - F.z.1 / (F.z.1 - 1) = (1 - F.z.1)⁻¹ := by field_simp; ring
  have s₀ : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s₁ : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have s₂ : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have ka := forall_logParam_iff (F := F) (G := G) ha (p := -F.p) (q := 1 + F.p + F.q)
    (Equiv.swap 1 2) (-1) fun i => by
      fin_cases i <;> simp [Flattening.logParam, h1, h3, s₀] <;> ring
  have kb := forall_logParam_iff (F := F) (G := G) hb (p := -F.q) (q := -F.p)
    (Equiv.swap 0 1) (-1) fun i => by
      fin_cases i <;> simp [Flattening.logParam, s₂] <;> ring
  have kc := forall_logParam_iff (F := F) (G := G) hc (p := 1 + F.p + F.q) (q := -F.q)
    (Equiv.swap 0 2) (-1) fun i => by
      fin_cases i <;> simp [Flattening.logParam, h2, ea, h4, s₁] <;> ring
  rw [exists_isReordering_iff, ← ka, ← kb, ← kc]
  simp [hs, or_and_right, exists_or]

end FurtherNotions

end
