/-
The coordinates of a torus with a hole and two marked points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.DoubleTorus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The coordinates of a torus with a hole and two marked points

## Main definitions

* `FurtherProofs.PropertyP.markedPlane`: the domain of the coordinates.
* `FurtherProofs.PropertyP.sineDisc`: a disc in the plane, to be placed at a marked point.
* `FurtherProofs.PropertyP.saddleBand`: a band which passes a marked point on one side.
-/

noncomputable section

namespace FurtherProofs.PropertyP

/-- The holed plane without the points `1 / 2` and `i / 2` modulo the Gaussian integers. -/
def markedPlane : Set ℂ :=
  {z | z ∈ holedPlane ∧ ∀ m n : ℤ, z ≠ ⟨m + 1 / 2, n⟩ ∧ z ≠ ⟨m, n + 1 / 2⟩}

theorem isOpen_markedPlane : IsOpen markedPlane := by
  have hZ : IsClosed (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  have h1 : ∀ x y : ℝ, IsOpen {z : ℂ | ¬(z.re - x ∈ Set.range ((↑) : ℤ → ℝ) ∧
      z.im - y ∈ Set.range ((↑) : ℤ → ℝ))} := fun x y =>
    ((hZ.preimage (Complex.continuous_re.sub continuous_const)).inter
      (hZ.preimage (Complex.continuous_im.sub continuous_const))).isOpen_compl
  convert isOpen_holedPlane.inter ((h1 (1 / 2) 0).inter (h1 0 (1 / 2))) using 1
  ext z
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h m n => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    exact (h m n).1 (Complex.ext (by simp [hm]) (by simp [hn]))
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    exact (h m n).2 (Complex.ext (by simp [hm]) (by simp [hn]))
  · rintro rfl
    exact h.1 ⟨⟨m, by simp⟩, n, by simp⟩
  · rintro rfl
    exact h.2 ⟨⟨m, by simp⟩, n, by simp⟩

/-- A small disc in the plane: the point `w = (8 sin (π x), 8 sin (π y))` has the coordinates
`(x, y)`. -/
def sineDisc (w : ℂ) : ℂ := ⟨Real.arcsin (w.re / 8) / Real.pi, Real.arcsin (w.im / 8) / Real.pi⟩

/-- A band through the point `(1 + i) / 2`, which passes the marked point `1 / 2` on its right. -/
def saddleBand (w : ℂ) : ℂ :=
  ⟨1 / 2 + Real.smoothTransition (-2 * Real.cos w.im) / 8 + w.re / 40,
    1 / 2 + w.im / (2 * Real.pi)⟩

end FurtherProofs.PropertyP
