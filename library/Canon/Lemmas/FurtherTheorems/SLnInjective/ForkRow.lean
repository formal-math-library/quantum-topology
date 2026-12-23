/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.StripFace

/-!
# The picture over a face near a port with a vertex beside it

When the last of the vertices over a face is beside the port of a side, the picture near this port
and close to the edge consists of the strands through the port and the legs of this vertex.

## Main results

* `FurtherTheorems.SLnInjective.mem_facePicture_fork_iff`: the picture near two of the strands.
-/

open scoped Manifold
open Set Skein Skein.WebPicture

namespace FurtherTheorems.SLnInjective

/-- **The picture over a face near a port** with a vertex beside it: two strands and the legs of the
vertex. -/
theorem mem_facePicture_fork_iff {n a c : ℕ} {A : FramedTangleB a c} {v : Fin 3 → List Bool}
    {Q : List (ℝ × Bool)} (hQ : ∀ p ∈ Q, p.1 ≤ -5) {k : Fin 3} {x : Bool} {j : ℕ}
    (hx : ∀ (i : Fin 2) (l : Fin (v k).length), (l : ℕ) = j + i → (v k).get l = !x)
    {y : TangentPair (𝓡 3) Space} (hy : y.1 0 < 1 / 8) (hy₁ : portPlace k - 5 / 4 < y.1 1)
    (hy₂ : y.1 1 < portPlace k + 3 / 8)
    -- the point is not on another strand
    (hy₃ : ∀ l : Fin (v k).length, (∀ i : Fin 2, (l : ℕ) ≠ j + i) →
      y.1 1 = strandPlace k (v k).length l → y.1 2 ≠ 0) :
    y ∈ facePicture n v ((portPlace k - 1, !x) :: Q) A ↔
      (∃ (i : Fin 2) (l : Fin (v k).length), (l : ℕ) = j + i ∧
        y ∈ upRay !₂[y.1 0, strandPlace k (v k).length l, 0] (dirSign (!x) • !₂[1, 0, 0])) ∨
      y ∈ oriented x (upFan n (portPlace k - 1)) := by
  have hfan : oriented (!!x) (upFan n (portPlace k - 1)) = oriented x (upFan n (portPlace k - 1)) :=
    by rw [Bool.not_not]
  constructor
  · rintro (⟨h | h, -⟩ | h)
    · obtain ⟨m, h⟩ := mem_iUnion.1 h
      obtain ⟨l, h⟩ := mem_iUnion.1 h
      rw [oriented_upLine] at h
      obtain ⟨t, ht⟩ := mem_iUnion.1 h
      have h0 := fst_of_mem_upRay ht
      have h1 : y.1 1 = strandPlace m (v m).length l := by rw [h0]; rfl
      have h2 := abs_lt.1 (abs_strandPlace_sub_lt m l)
      rw [← h1] at h2
      obtain rfl : m = k := by
        fin_cases m <;> fin_cases k <;>
          first | rfl | (norm_num [portPlace] at h2 hy₁ hy₂; linarith)
      by_cases hl : ∃ i : Fin 2, (l : ℕ) = j + i
      · obtain ⟨i, hi⟩ := hl
        have h3 : t = y.1 0 := by rw [h0]; rfl
        rw [h3, hx i l hi] at ht
        exact Or.inl ⟨i, l, hi, ht⟩
      · exact absurd (by rw [h0]; rfl) (hy₃ l (not_exists.1 hl) h1)
    · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 h
      rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inr (hfan ▸ h)
      · rw [oriented_upFan] at h
        obtain ⟨i, h⟩ := mem_iUnion.1 h
        obtain ⟨t, h⟩ := mem_iUnion.1 h
        have h1 : y.1 1 = p.1 + strandPos n i / 4 * fan (16 * t - 1) := by
          rw [fst_of_mem_upRay h]; rfl
        have h2 := le_of_abs_le (abs_strandPos_lt_one i).le
        have h3 := fan_le_one (16 * t - 1)
        have h4 : 0 ≤ fan (16 * (t : ℝ) - 1) := (WebPicture.fan_mem (by linarith [t.2.out])).1
        have h5 := hQ p hp
        have h6 : -2 ≤ portPlace k := by fin_cases k <;> norm_num [portPlace]
        nlinarith
    · exact absurd (le_of_mem_shiftPair_image h) (not_le.2 hy)
  · rintro (⟨i, l, hi, h⟩ | h)
    · refine Or.inl ⟨Or.inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨l, ?_⟩⟩), hy⟩
      rw [oriented_upLine, hx i l hi]
      exact mem_iUnion.2 ⟨_, h⟩
    · exact Or.inl ⟨Or.inr (mem_iUnion₂.2 ⟨_, List.mem_cons_self, hfan.symm ▸ h⟩), hy⟩

end FurtherTheorems.SLnInjective
