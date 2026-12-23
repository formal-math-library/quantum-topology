/-
The cyclic order of the segments that cross a collar.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Collar
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Configurations
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Connectors

/-!
# The order of the segments in a collar

The angles of the segments in a collar are in cyclic order on every circle as they are on one.

## Main results

* `FloerLinks.MovePlacement.IsCollar.exists_curves`: angles in cyclic order at every radius.
-/

noncomputable section

open Real Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

/-- A continuous function that takes no multiple of `2π` as a value stays between two. -/
theorem mem_Ioo_two_pi {g : ℝ → ℝ} {s t : ℝ} (hg : ContinuousOn g (uIcc s t))
    (h : ∀ x ∈ uIcc s t, ∀ k : ℤ, g x ≠ k * (2 * π)) (hs : g s ∈ Ioo 0 (2 * π)) :
    g t ∈ Ioo 0 (2 * π) := by
  by_contra ht
  simp only [mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with ht | ht
  · obtain ⟨x, hx, e⟩ := intermediate_value_uIcc hg
      (mem_uIcc.2 (Or.inr ⟨ht, hs.1.le⟩) : (0 : ℝ) ∈ uIcc (g s) (g t))
    exact h x hx 0 (by simp [e])
  · obtain ⟨x, hx, e⟩ := intermediate_value_uIcc hg
      (mem_uIcc.2 (Or.inl ⟨hs.2.le, ht⟩) : 2 * π ∈ uIcc (g s) (g t))
    exact h x hx 1 (by simp [e])

variable {D : DrawnDiagram} {c : ℝ × ℝ} {R R₂ : ℝ} {a : ℕ} {L : Fin a → ℕ}
  {g : Fin a → ℕ → Fin D.numEdges} {h : IsArcIndex D (roundDisc c R) L g}
  {α : Fin a × Bool → ℝ → ℝ}

/-- **The order in a collar.**  Angles of the crossing segments on one circle in cyclic order
extend to continuous angles on all circles of the collar, in cyclic order on each. -/
theorem IsCollar.exists_curves (hcol : IsCollar D c R R₂ h α) (hR : 0 < R) {n : ℕ}
    (hn : 1 < n)
    {f : Fin n → Fin a × Bool} (hf : Function.Injective f) {R₁ : ℝ} (hR₁ : R₁ ∈ Icc R R₂)
    {θ : ℕ → ℝ} (hθ : IsKnots n θ)
    (hend : ∀ i : Fin n, polarPoint c R₁ (α (f i) R₁) = polarPoint c R₁ (θ i)) :
    ∃ b : ℕ → ℝ → ℝ, (∀ i, Continuous (b i)) ∧ (∀ σ, IsKnots n fun i => b i σ) ∧
      ∀ i : Fin n, ∀ σ ∈ Icc R R₂, polarPoint c σ (b i σ) = polarPoint c σ (α (f i) σ) := by
  have hRR : R ≤ R₂ := hR₁.1.trans hR₁.2
  choose k hk using fun i : Fin n =>
    angle_eq_of_polarPoint_eq (hR.trans_le hR₁.1) (hend i).symm
  -- the angles, moved into the collar and lifted
  set cl : ℝ → ℝ := fun σ => max R (min σ R₂) with hcl
  have hclmem : ∀ σ, cl σ ∈ Icc R R₂ := fun σ =>
    ⟨le_max_left _ _, max_le hRR (min_le_right _ _)⟩
  have hclid : ∀ σ ∈ Icc R R₂, cl σ = σ := fun σ hσ => by
    simp [hcl, min_eq_left hσ.2, max_eq_right hσ.1]
  have h0 : 0 < n := hθ.1
  set b : ℕ → ℝ → ℝ := fun i σ => if hi : i < n then α (f ⟨i, hi⟩) (cl σ) + k ⟨i, hi⟩ * (2 * π)
    else α (f ⟨0, h0⟩) (cl σ) + k ⟨0, h0⟩ * (2 * π) + 2 * π with hb
  have hbc : ∀ i, Continuous (b i) := fun i => by
    have := hcol.continuous
    simp only [hb]
    split_ifs <;> fun_prop
  have hval : ∀ i : Fin n, ∀ σ, b i σ = α (f i) (cl σ) + k i * (2 * π) := fun i σ =>
    dif_pos i.isLt
  have hlast : ∀ σ, b n σ = b 0 σ + 2 * π := fun σ => by
    simp only [hb, dif_neg (lt_irrefl n), dif_pos h0]
  have hpt : ∀ i : Fin n, ∀ σ ∈ Icc R R₂,
      polarPoint c σ (b i σ) = polarPoint c σ (α (f i) σ) := fun i σ hσ => by
    rw [hval, polarPoint_add_int, hclid σ hσ]
  have hstart : ∀ i ≤ n, b i R₁ = θ i := by
    have hlt : ∀ i : Fin n, b i R₁ = θ i := fun i => by rw [hval, hclid _ hR₁, hk i]
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hi'
    · rw [hlast, hθ.2.2, ← hlt ⟨0, h0⟩]
    · exact hlt ⟨i, hi'⟩
  have hgap : ∀ i < n, ∀ σ ∈ Icc R R₂, b (i + 1) σ - b i σ ∈ Ioo 0 (2 * π) := by
    intro i hi σ hσ
    have hwidth : θ (i + 1) - θ i < 2 * π := by
      have hper := hθ.2.2
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · linarith [hθ.2.1 1 hn, hθ.le (show 1 + 1 ≤ n from hn) le_rfl]
      · linarith [hθ.2.1 0 h0, hθ.le (show 0 + 1 ≤ i from hi0) hi.le,
          hθ.le (show i + 1 ≤ n from hi) le_rfl]
    refine mem_Ioo_two_pi (g := fun σ => b (i + 1) σ - b i σ) (s := R₁)
      ((hbc _).sub (hbc _)).continuousOn (fun x hx q e => ?_) ?_
    · have hx' : x ∈ Icc R R₂ := (uIcc_subset_Icc hR₁ hσ) hx
      obtain ⟨j, hne, q', e'⟩ : ∃ j : Fin n, j ≠ ⟨i, hi⟩ ∧ ∃ q' : ℤ,
          b j x = b i x + q' * (2 * π) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with e₀ | hlt
        · refine ⟨⟨0, h0⟩, fun e => by have := Fin.mk.inj_iff.1 e; omega, q - 1, ?_⟩
          rw [show i + 1 = n from e₀, hlast] at e
          push_cast
          linarith
        · exact ⟨⟨i + 1, hlt⟩, fun e => by have := Fin.mk.inj_iff.1 e; omega, q, by linarith⟩
      refine hcol.ne _ _ (hf.ne hne) x hx' ?_
      rw [← hpt _ x hx', ← hpt ⟨i, hi⟩ x hx', e', polarPoint_add_int]
    · rw [hstart _ (Nat.succ_le_of_lt hi), hstart _ hi.le]
      exact ⟨sub_pos.2 (hθ.2.1 i hi), hwidth⟩
  refine ⟨b, hbc, fun σ => ⟨h0, fun i hi => ?_, hlast σ⟩, hpt⟩
  have hcl' : ∀ j, b j (cl σ) = b j σ := fun j => by
    simp only [hb, hclid _ (hclmem σ)]
  have := (hgap i hi _ (hclmem σ)).1
  rw [hcl', hcl'] at this
  exact sub_pos.1 this

end FloerLinks.MovePlacement

end
