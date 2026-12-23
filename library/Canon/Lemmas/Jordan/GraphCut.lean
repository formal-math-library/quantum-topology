/-
Arcs cut along the graph of a function.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.CornerTools

/-!
# Arcs cut along the graph of a function

## Main results

* `Jordan.IsArc.inter_below`: an arc whose part above a graph is an arc from its end to the graph.
* `Jordan.IsArc.inter_above_eq_segment`: an arc which is vertical above a graph.
-/

open Set Complex

namespace Jordan

/-- The part of an arc below a graph is an arc when the part above it is an arc from the end of
the given arc to the graph. -/
theorem IsArc.inter_below {A τ : Set ℂ} {c k q : ℂ} {g : ℝ → ℝ} (hA : IsArc A c k)
    (hτ : IsArc τ k q) (hAτ : A ∩ {z | g z.re ≤ z.im} = τ) (hq : ∀ z ∈ τ, z.im = g z.re ↔ z = q)
    (hc : c ∉ τ) : IsArc (A ∩ {z | z.im ≤ g z.re}) c q := by
  have h := hA.symm.isArc_diff_union hτ (hAτ ▸ inter_subset_left) fun e => hc (e ▸ hτ.right_mem)
  convert h.symm using 1
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    by_cases hzτ : z ∈ τ
    · have h1 : g z.re ≤ z.im := (hAτ.symm.subset hzτ).2
      exact Or.inr ((hq z hzτ).1 (le_antisymm hz' h1))
    · exact Or.inl ⟨hz, hzτ⟩
  · rintro (⟨hz, hzτ⟩ | rfl)
    · exact ⟨hz, show z.im ≤ g z.re from le_of_not_ge fun h1 => hzτ (hAτ.subset ⟨hz, h1⟩)⟩
    · exact ⟨(hAτ.symm.subset hτ.right_mem).1, ((hq z hτ.right_mem).2 rfl).le⟩

/-- The points of a vertical segment below the real axis. -/
theorem mem_segment_vertical {k : ℂ} (hk : k.im = 0) {y : ℝ} (hy : y < 0) {z : ℂ} :
    z ∈ segment ℝ k ⟨k.re, y⟩ ↔ z.re = k.re ∧ y ≤ z.im ∧ z.im ≤ 0 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    refine ⟨by simp, ?_, ?_⟩ <;> simp only [add_im, smul_im, sub_im, smul_eq_mul, hk] <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨z.im / y, ⟨div_nonneg_of_nonpos h3 hy.le, (div_le_one_of_neg hy).2 h2⟩, ?_⟩
    refine Complex.ext (by simp [h1]) ?_
    simp only [add_im, smul_im, sub_im, smul_eq_mul, hk]
    rw [zero_add, sub_zero, div_mul_cancel₀ _ hy.ne]

/-- An arc that ends on the real axis and is vertical above a graph contains the vertical segment
from its end to the graph. -/
theorem IsArc.inter_above_eq_segment {A : Set ℂ} {c k : ℂ} {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ t, g t < 0) (hA : IsArc A c k) (hk : k.im = 0) (hc : c.im < g c.re)
    (hAk : ∀ z ∈ A, g z.re ≤ z.im → z.re = k.re ∧ z.im ≤ 0) :
    A ∩ {z | g z.re ≤ z.im} = segment ℝ k ⟨k.re, g k.re⟩ := by
  ext z
  rw [mem_segment_vertical hk (hg0 _)]
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨h1, h2⟩ := hAk z hz hz'
    exact ⟨h1, h1 ▸ hz', h2⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨w, hw, hwz⟩ := hA.isPreconnected.intermediate_value hA.left_mem hA.right_mem
      (f := fun w => w.im - g w.re) (by fun_prop) (show z.im - g k.re ∈ Icc _ _ from
        ⟨by linarith, by simp only [hk]; linarith⟩)
    simp only at hwz
    obtain ⟨h4, -⟩ := hAk w hw (by linarith)
    obtain rfl : w = z := Complex.ext (h4.trans h1.symm) (by rw [h4] at hwz; linarith)
    exact ⟨hw, show g w.re ≤ w.im from h1 ▸ h2⟩

end Jordan
