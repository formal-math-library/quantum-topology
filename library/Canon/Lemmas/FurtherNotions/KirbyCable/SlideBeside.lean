/-
The boxes along the core of a handle slide do not meet the other bands.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideArcs

/-!
# The bands beside the tube of a handle slide

The thin boxes along the core of the tube do not meet the other bands before the slide.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide}

/-- The other bands do not meet the tube of a handle slide. -/
theorem beside_ne_tube (i : Fin (S.count + 1)) (x : ℝ) {q : ℝ × ℝ × ℝ} (h1 : |q.1| < 2)
    (h2 : |3 / 4 - q.2.1| < 1) : S.beside i (x, 0) ≠ S.tube q := by
  have hq : (slideTube (q.2.2, 3 / 4 - q.2.1), q.1) ∈ wideThick slideRegion :=
    mem_wideThick.2 ⟨slideTube_mem _, h1⟩
  refine Fin.addCases (fun i h => ?_) (fun i h => ?_) i
  · rw [beside, Fin.append_left] at h
    refine Set.disjoint_left.1 S.isPiece.disjoint ?_ ⟨_, hq, h.symm⟩
    rw [S.others_eq]
    exact ⟨i, x, 0, by simp, rfl⟩
  · rw [beside, Fin.append_right] at h
    exact slideStrand_ne x (p := (q.2.2, 3 / 4 - q.2.1)) (abs_lt.1 h2).2 (congrArg Prod.fst
      (S.isPiece.injOn (mem_wideThick.2 ⟨slideStrand_mem x, by simp [Skein.widthClamp]⟩) hq h))

namespace Crossings

variable {C : S.Crossings} {L : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ} {ε : ℝ}
  {Ψ : Fin (C.count + 1) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The thin boxes do not meet the other bands. -/
theorem IsThin.beside_notMem (h : C.IsThin L ε Ψ) (k : Fin (C.count + 1)) {p τ ν : Space}
    (hp : V.region.IsFrame id S.beside p τ ν) : toCube V.height p ∉ Ψ k '' Icc 0 1 := by
  rintro ⟨q, hq, hqp⟩
  obtain ⟨i, x, c, -, hc, rfl, -, -⟩ := hp
  obtain ⟨h1, h2, -⟩ := h.mem_free k q hq
  have h3 := drawn_mem_trace (h.mem_free k q hq)
  rw [show S.drawn (thin L k ε q) = c (x, 0) from LeftInverse.injective
    (fromCube_toCube V.height_pos) ((h.eq k q hq).self_of_nhds.symm.trans hqp)] at h3
  exact beside_ne_tube i x (h1.trans one_lt_two) h2 (hc.self_of_nhds.2.symm.trans h3.2)

end Crossings

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

end
