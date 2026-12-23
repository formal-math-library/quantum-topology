/-
Singular value gaps along the orbits of a flow, and in the word length.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.GromovProjection

/-!
# Gaps along orbits

Let the singular values of a representation separate exponentially along the orbits of a cocompact
flow.  If for each element of the group there is an orbit that passes near `1` and later near the
element, after a time that is at least linear in the word length, then the representation is
Borel–Anosov.

## Main results

* `FurtherNotions.FlowSpace.isBorelAnosov_of_ratio_le`
* `FurtherNotions.FlowSpace.isBorelAnosov_of_finite`
-/

open FockGoncharov GarsideBaxter.Anosov FurtherNotions.Anosov SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace FurtherNotions.FlowSpace

variable {G X : Type*} [Group G] [TopologicalSpace X] {S : Set G} {m : ℕ} {ρ : G →* RealPGL m}
  {F : CocompactFlow G X}

/-- **From gaps along the orbits to gaps in the word length.** -/
theorem isBorelAnosov_of_ratio_le (hfin : S.Finite) (hS : Subgroup.closure S = ⊤) {a : ℝ}
    (ha : 0 ≤ a) (hspeed : ∀ x ∈ F.core, ∀ t γ, 0 ≤ t → F.flow t x ∈ F.tile γ →
      (wordLength S γ : ℝ) ≤ a * (t + 1))
    {E : Set G} (hE : E.Finite) (hmeet : ∀ g, ∃ h ∈ E, ∃ h' ∈ E, ∃ x ∈ F.core, ∃ t, 0 ≤ t ∧
      F.flow t x ∈ F.tile (h * g * h')) {c C : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ F.core, ∀ t, 0 ≤ t → ∀ γ, F.flow t x ∈ F.tile γ → ∀ A : GL (Fin m) ℝ,
      (A : RealPGL m) = ρ γ → ∀ p, p + 1 < m → ratio A p ≤ C * Real.exp (-c * t)) :
    IsBorelAnosov S ρ := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_mul_norm_inv_le ρ hE
  obtain ⟨K, hK⟩ := (hE.image fun h => wordLength S h).bddAbove
  have hlen (g h h' : G) (hh : h ∈ E) (hh' : h' ∈ E) :
      wordLength S g ≤ wordLength S (h * g * h') + 2 * K := by
    have hd := dist_one_eq_wordLength hS
    have hK1 := hK ⟨h, hh, rfl⟩
    have hK2 := hK ⟨h', hh', rfl⟩
    have h1 := dist_mulCayley_mul_left hS h 1 g
    have h2 := dist_mulCayley_mul_left hS (h * g) 1 h'
    have h3 := (connected_mulCayley hS).dist_triangle (u := h) (v := 1) (w := h * g)
    have h4 := (connected_mulCayley hS).dist_triangle (u := 1) (v := h * g * h') (w := h * g)
    rw [mul_one] at h1 h2
    rw [SimpleGraph.dist_comm (u := h) (v := 1)] at h3
    rw [SimpleGraph.dist_comm (u := h * g * h') (v := h * g)] at h4
    simp only [hd] at *
    omega
  set D := max (M * (M * C)) 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  refine ⟨hfin, hS, c / (a + 1), c + c / (a + 1) * (2 * K) + Real.log D, by positivity,
    add_nonneg (by positivity) (Real.log_nonneg hD1), fun g A hA p hp => ?_⟩
  obtain ⟨h₁, hh₁, h₂, hh₂, x, hx, t, ht, hγ⟩ := hmeet g
  obtain ⟨B₁, hB₁⟩ := QuotientGroup.mk_surjective (ρ h₁)
  obtain ⟨B₂, hB₂⟩ := QuotientGroup.mk_surjective (ρ h₂)
  have h1 : ratio A p ≤ D * Real.exp (-c * t) := by
    have h2 := h x hx t ht _ hγ (B₁ * A * B₂) (by
      rw [map_mul, map_mul, ← hA, ← hB₁, ← hB₂]; rfl) p hp
    have h3 := ratio_mul_le B₁⁻¹ (B₁ * A) (p := p) (by omega)
    have h4 := ratio_mul_le' (B₁ * A * B₂) B₂⁻¹ (p := p) (by omega)
    rw [inv_mul_cancel_left, inv_inv, mul_comm ‖_‖] at h3
    rw [mul_inv_cancel_right, inv_inv, mul_comm ‖_‖] at h4
    calc ratio A p ≤ M * (M * (C * Real.exp (-c * t))) :=
          h3.trans (mul_le_mul (hM h₁ hh₁ B₁ hB₁) (h4.trans (mul_le_mul (hM h₂ hh₂ B₂ hB₂) h2
            (ratio_nonneg _ _) hM0)) (ratio_nonneg _ _) hM0)
      _ = M * (M * C) * Real.exp (-c * t) := by ring
      _ ≤ D * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have h2 := hspeed x hx t _ ht hγ
  have h3 : (wordLength S g : ℝ) ≤ wordLength S (h₁ * g * h₂) + 2 * K := by
    exact_mod_cast hlen g h₁ h₂ hh₁ hh₂
  have hpos : 0 < ratio A p := div_pos (singularValue_pos _ hp) (singularValue_pos _ (by omega))
  have h4 : Real.log (singularValue A.val p / singularValue A.val (p + 1)) =
      -Real.log (ratio A p) := by
    rw [ratio, ← Real.log_inv, inv_div]
  have h5 := Real.log_le_log hpos h1
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h5
  rw [h4]
  have h6 : c / (a + 1) * wordLength S g ≤ c / (a + 1) * ((a + 1) * (t + 1) + 2 * K) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h7 : c / (a + 1) * ((a + 1) * (t + 1) + 2 * K) = c * (t + 1) + c / (a + 1) * (2 * K) := by
    field_simp
  linarith

/-- Each representation of a finite group is Borel–Anosov. -/
theorem isBorelAnosov_of_finite [Finite G] (hS : Subgroup.closure S = ⊤) : IsBorelAnosov S ρ := by
  obtain ⟨K, hK⟩ := (Set.finite_range (wordLength S)).bddAbove
  refine ⟨S.toFinite, hS, 1, K, one_pos, K.cast_nonneg, fun g A _ p hp => ?_⟩
  have h1 : (wordLength S g : ℝ) ≤ K := Nat.cast_le.2 (hK ⟨g, rfl⟩)
  have h2 : singularValue A.val (p + 1) ≤ singularValue A.val p :=
    (Matrix.toEuclideanLin A.val).singularValues_antitone p.le_succ
  have h3 := Real.log_nonneg ((one_le_div (singularValue_pos A hp)).2 h2)
  linarith

end FurtherNotions.FlowSpace
