/-
Lemmas only: filtered equivalent complexes have the same bigraded homology up to a shift.
-/
import Canon.FloerAnalysis.FilteredEquivalence
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.LevelPart

/-!
# Filtered equivalences and bigraded homology

Two relatively graded filtered complexes are filtered chain homotopy equivalent.  Any two generators
of the first have a relative degree, and integer gradings and levels are given on both.  Then the
homologies of the two associated graded complexes agree in all bidegrees, up to one shift, and so do
the homologies of the complexes in all degrees, up to the same shift of degrees.

## Main results

* `FurtherNotions.LinkKnotFloer.exists_shift_of_areFilteredHomotopyEquivalent`.
-/

open Finsupp FloerAnalysis

noncomputable section

namespace FurtherNotions.LinkKnotFloer

variable {G G' : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop}
  {B : G → ℤ} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop}
  {B' : G' → ℤ}

/-- **Filtered equivalent complexes have the same bigraded homology** up to a shift, when any two
generators of the first have a relative degree. -/
theorem exists_shift_of_areFilteredHomotopyEquivalent
    (e : AreFilteredHomotopyEquivalent d deg B d' deg' B') (hjoin : ∀ x y, ∃ m, deg x y m)
    {M A : G → ℤ} {M' A' : G' → ℤ} (hM : ∀ x y m, deg x y m → M x - M y = m)
    (hM' : ∀ x y m, deg' x y m → M' x - M' y = m)
    (hA : ∀ x y m, deg x y m → A x - A y = B x - B y)
    (hA' : ∀ x y m, deg' x y m → A' x - A' y = B' x - B' y) :
    ∃ c : ℤ × ℤ,
      (∀ m, Nonempty (supportedHomology d {x | M x = m} {x | M x = m + 1} ≃ₗ[ZMod 2]
        supportedHomology d' {x | M' x = m + c.1} {x | M' x = m + c.1 + 1})) ∧
      ∀ b : ℤ × ℤ, Nonempty (supportedHomology (levelPart A A d) {x | (M x, A x) = b}
          {x | (M x, A x) = b + (1, 0)} ≃ₗ[ZMod 2]
        supportedHomology (levelPart A' A' d') {x | (M' x, A' x) = b + c}
          {x | (M' x, A' x) = b + c + (1, 0)}) := by
  obtain ⟨h₁, h₂, f, g, h, h', R, hf, hg, hR, hh, hh', hfd, hgd, hgf, hfg⟩ := e
  -- the shift, read at any related pair
  obtain ⟨c, hc⟩ : ∃ c : ℤ × ℤ, ∀ x x', R x x' →
      M' x' = M x + c.1 ∧ (B' x' = B x → A' x' = A x + c.2) := by
    by_cases hne : ∃ x x', R x x'
    · obtain ⟨x₀, x₀', h₀⟩ := hne
      refine ⟨(M' x₀' - M x₀, A' x₀' - B' x₀' - (A x₀ - B x₀)), fun x x' hx => ?_⟩
      obtain ⟨m, hm⟩ := hjoin x x₀
      have hm' := (hR x x' x₀ x₀' m hx h₀).1 hm
      have e₁ := hM _ _ _ hm
      have e₂ := hM' _ _ _ hm'
      have e₃ := hA _ _ _ hm
      have e₄ := hA' _ _ _ hm'
      constructor
      · simp only
        omega
      · intro hB
        simp only
        omega
    · exact ⟨0, fun x x' hx => absurd ⟨x, x', hx⟩ hne⟩
  have hd : ∀ x, ∀ y ∈ (d (single x 1)).support, M y = M x - 1 ∧ (B y = B x ↔ A y = A x) :=
    fun x y hy => by
      have hxy := h₁.deg_of_mem_support x y hy
      have e₁ := hM _ _ _ hxy
      have e₂ := hA _ _ _ hxy
      omega
  have hd' : ∀ x, ∀ y ∈ (d' (single x 1)).support, M' y = M' x - 1 ∧ (B' y = B' x ↔ A' y = A' x) :=
    fun x y hy => by
      have hxy := h₂.deg_of_mem_support x y hy
      have e₁ := hM' _ _ _ hxy
      have e₂ := hA' _ _ _ hxy
      omega
  refine ⟨c, fun m => ?_, fun b => ?_⟩
  · refine FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_linearEquiv_of_homogeneous
      (f := f) (fun x y hy => (hd x y hy).1) (fun x y hy => (hd' x y hy).1)
      (fun x y hy => (hc x y (hf x y hy).1).1) hfd (fun a ha hfa => ?_) (fun b hb => ?_) m
    · obtain ⟨u, hu⟩ := hfa
      have h₀ := LinearMap.congr_fun hgf a
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, ha, map_zero, add_zero] at h₀
      refine ⟨g u - h a, ?_⟩
      have h₃ := LinearMap.congr_fun hgd u
      simp only [LinearMap.comp_apply] at h₃
      rw [map_sub, h₀, ← h₃, hu]
      abel
    · have h₃ := LinearMap.congr_fun hgd b
      simp only [LinearMap.comp_apply, hb, map_zero] at h₃
      refine ⟨g b, h₃.symm, -h' b, ?_⟩
      have h₀ := LinearMap.congr_fun hfg b
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, hb, map_zero, add_zero] at h₀
      rw [map_neg, h₀]
      abel
  · -- the parts of all maps that keep the levels
    have lf : ∀ x, ∀ y ∈ (f (single x 1)).support, B' y ≤ B x := fun x y hy => (hf x y hy).2
    have lg : ∀ x, ∀ y ∈ (g (single x 1)).support, B y ≤ B' x := fun x y hy => (hg x y hy).2
    have lh : ∀ x, ∀ y ∈ (h (single x 1)).support, B y ≤ B x := fun x y hy => (hh x y hy).2
    have lh' : ∀ x, ∀ y ∈ (h' (single x 1)).support, B' y ≤ B' x := fun x y hy => (hh' x y hy).2
    have ld := h₁.level_le_of_mem_support
    have ld' := h₂.level_le_of_mem_support
    have ed : levelPart A A d = levelPart B B d := levelPart_congr fun x y hy => (hd x y hy).2.symm
    have ed' : levelPart A' A' d' = levelPart B' B' d' :=
      levelPart_congr fun x y hy => (hd' x y hy).2.symm
    have hfd₀ : levelPart B B' f ∘ₗ levelPart B B d = levelPart B' B' d' ∘ₗ levelPart B B' f := by
      rw [← levelPart_comp ld lf, ← levelPart_comp lf ld', hfd]
    have hgd₀ : levelPart B' B g ∘ₗ levelPart B' B' d' = levelPart B B d ∘ₗ levelPart B' B g := by
      rw [← levelPart_comp ld' lg, ← levelPart_comp lg ld, hgd]
    have hgf₀ : levelPart B B d ∘ₗ levelPart B B h + levelPart B B h ∘ₗ levelPart B B d =
        levelPart B' B g ∘ₗ levelPart B B' f - LinearMap.id := by
      rw [← levelPart_comp lh ld, ← levelPart_comp ld lh, ← levelPart_comp lf lg,
        ← levelPart_id (k := ZMod 2) (A := B), ← levelPart_add, ← levelPart_sub, hgf]
    have hfg₀ : levelPart B' B' d' ∘ₗ levelPart B' B' h' +
        levelPart B' B' h' ∘ₗ levelPart B' B' d' =
          levelPart B B' f ∘ₗ levelPart B' B g - LinearMap.id := by
      rw [← levelPart_comp lh' ld', ← levelPart_comp ld' lh', ← levelPart_comp lg lf,
        ← levelPart_id (k := ZMod 2) (A := B'), ← levelPart_add, ← levelPart_sub, hfg]
    rw [ed, ed']
    refine FurtherNotions.SignedKnotFloer.nonempty_supportedHomology_linearEquiv_of_homogeneous
      (f := levelPart B B' f) (N := fun x => (M x, A x)) (N' := fun x => (M' x, A' x))
      (fun x y hy => ?_) (fun x y hy => ?_) (fun x y hy => ?_) hfd₀ (fun a ha hfa => ?_)
      (fun b hb => ?_) b
    · obtain ⟨hl, hy⟩ := mem_support_levelPart.1 (Finset.mem_coe.1 hy)
      obtain ⟨h₃, h₄⟩ := hd x y hy
      exact Prod.ext h₃ ((h₄.1 hl).trans (sub_zero _).symm)
    · obtain ⟨hl, hy⟩ := mem_support_levelPart.1 (Finset.mem_coe.1 hy)
      obtain ⟨h₃, h₄⟩ := hd' x y hy
      exact Prod.ext h₃ ((h₄.1 hl).trans (sub_zero _).symm)
    · obtain ⟨hl, hy⟩ := mem_support_levelPart.1 (Finset.mem_coe.1 hy)
      obtain ⟨h₃, h₄⟩ := hc x y (hf x y hy).1
      exact Prod.ext h₃ (h₄ hl)
    · obtain ⟨u, hu⟩ := hfa
      have h₀ := LinearMap.congr_fun hgf₀ a
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, ha, map_zero, add_zero] at h₀
      refine ⟨levelPart B' B g u - levelPart B B h a, ?_⟩
      have h₃ := LinearMap.congr_fun hgd₀ u
      simp only [LinearMap.comp_apply] at h₃
      rw [map_sub, h₀, ← h₃, hu]
      abel
    · have h₃ := LinearMap.congr_fun hgd₀ b
      simp only [LinearMap.comp_apply, hb, map_zero] at h₃
      refine ⟨levelPart B' B g b, h₃.symm, -levelPart B' B' h' b, ?_⟩
      have h₀ := LinearMap.congr_fun hfg₀ b
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply, hb, map_zero, add_zero] at h₀
      rw [map_neg, h₀]
      abel

end FurtherNotions.LinkKnotFloer

end
