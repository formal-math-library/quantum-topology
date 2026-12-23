/-
A closed component in a window runs along vertical lines, which meet the disk.
-/
import Canon.Lemmas.Kirby.DiskValue.Threaded

/-!
# Closed components in windows

## Main results

* `Kirby.DiskValue.IsLoop.exists_line`: the vertical line through a point of a closed component.
-/

open CategoryTheory Set

universe v u

namespace Kirby.DiskValue

variable {V : Type u} [Category.{v} V] {T : RibbonGraphB.Figure V} {C Δ : Set (ℝ × ℝ × ℝ)}
  {Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : RibbonGraphB.Boundary V}

/-- **A closed component in a window**: the vertical line through each of its points belongs to the
component, and it meets the disk. -/
theorem IsLoop.exists_line (hC : IsLoop T C) (h : IsWindow T Δ Ω X) {p : ℝ × ℝ × ℝ} (hp : p ∈ C)
    (hpΩ : p ∈ Ω '' Icc 0 1) : ∃ b ∈ X.pts,
      (∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), p = Ω (1 / 2, b.1.2, 1 / 2 + v)) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, Ω (1 / 2, b.1.2, z) ∈ C) ∧ Ω (1 / 2, b.1.2, 1 / 2) ∈ Δ := by
  obtain ⟨x, hx, rfl⟩ := hpΩ
  obtain ⟨z, hz, e⟩ := hC.subset hp
  obtain ⟨b, hb, hxb, -⟩ := h.exists_line hz hx e
  have hx0 : 0 ≤ x.2.2 := hx.1.2.2
  have hx1 : x.2.2 ≤ 1 := hx.2.2.2
  obtain ⟨r, -, rfl, hr⟩ := h.disk
  refine ⟨b, hb, ⟨x.2.2 - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩, fun z hz => ?_, _, ⟨?_, rfl⟩, rfl⟩
  · rw [add_sub_cancel, ← hxb]
  · rw [hxb] at hp
    exact (hC.line_mem_iff h hb ⟨hx0, hx1⟩ hz).1 hp
  · rw [sub_self, zero_pow two_ne_zero, zero_add]
    exact sq_le_sq' (abs_lt.1 (hr b hb)).1.le (abs_lt.1 (hr b hb)).2.le

end Kirby.DiskValue
