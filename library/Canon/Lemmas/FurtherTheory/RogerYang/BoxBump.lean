/-
A smooth function of a surface supported in a small box of a chart.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Ends

/-!
# Bumps in a box

A smooth function of the plane that vanishes outside a small box of a chart is a smooth function of
the surface.

## Main result

* `FurtherTheory.RogerYang.exists_boxBump`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein.RogerYang Skein.RogerYang.Straighten

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [T2Space Sbar] {V : Set Sbar} {χ : OpenPartialHomeomorph Sbar ℂ} {x : Sbar} {ε : ℝ}

/-- **Functions with support in a box of a chart.** -/
theorem exists_boxBump (hχ : IsEndChart V χ x)
    (hbox : ∀ z : ℂ, |z.re| ≤ ε → |z.im| ≤ ε → z ∈ χ.target) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ z, g z ≠ 0 → |z.re| ≤ ε ∧ |z.im| ≤ ε) :
    ∃ f : Sbar → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ z ∈ χ.target, f (χ.symm z) = g z) ∧
      ∀ q, f q ≠ 0 → ∃ z : ℂ, |z.re| ≤ ε ∧ |z.im| ≤ ε ∧ q = χ.symm z := by
  classical
  let f : Sbar → ℝ := fun q => if q ∈ χ.source then g (χ q) else 0
  have hf0 : ∀ q, f q ≠ 0 → ∃ z : ℂ, |z.re| ≤ ε ∧ |z.im| ≤ ε ∧ q = χ.symm z := fun q hq => by
    by_cases hs : q ∈ χ.source
    · have h := hg0 (χ q) (by simpa [f, hs] using hq)
      exact ⟨χ q, h.1, h.2, (χ.left_inv hs).symm⟩
    · exact absurd (if_neg hs) hq
  refine ⟨f, fun q => ?_, fun z hz => ?_, hf0⟩
  · by_cases hs : q ∈ χ.source
    · refine ((hg.contMDiff.contMDiffAt).comp q
        (hχ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hs))).congr_of_eventuallyEq ?_
      filter_upwards [χ.open_source.mem_nhds hs] with y hy using if_pos hy
    · have hB : IsCompact {z : ℂ | |z.re| ≤ ε ∧ |z.im| ≤ ε} := by
        refine Metric.isCompact_of_isClosed_isBounded
          ((isClosed_le Complex.continuous_re.abs continuous_const).inter
            (isClosed_le Complex.continuous_im.abs continuous_const)) ?_
        refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 * ε)).subset fun z hz => ?_
        rw [mem_closedBall_zero_iff]
        exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1, hz.2])
      have hC : IsClosed (χ.symm '' {z : ℂ | |z.re| ≤ ε ∧ |z.im| ≤ ε}) :=
        (hB.image_of_continuousOn (χ.continuousOn_symm.mono fun z hz => hbox z hz.1 hz.2)).isClosed
      refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      have hq : q ∉ χ.symm '' {z : ℂ | |z.re| ≤ ε ∧ |z.im| ≤ ε} := by
        rintro ⟨z, hz, rfl⟩
        exact hs (χ.map_target (hbox z hz.1 hz.2))
      filter_upwards [hC.isOpen_compl.mem_nhds hq] with y hy
      by_contra hne
      obtain ⟨z, h1, h2, rfl⟩ := hf0 y hne
      exact hy ⟨z, ⟨h1, h2⟩, rfl⟩
  · simp only [f, if_pos (χ.map_target hz), χ.right_inv hz]

end FurtherTheory.RogerYang
