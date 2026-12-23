/-
Heights of critical points in monopole Floer theory.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.LostFlow

/-!
# Heights

The functional of a slice is not a function of the classes of critical points, nor is the flow
between them.  Gauge transformations change both together.  So for trajectories of a given dimension
the functional falls by the difference of two heights.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsHeight D h`: the heights `h`.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isHeight`: heights exist.
-/

open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Between critical points of the classes `a` and `b` with flow zero the functional falls by
`h a - h b`. -/
def IsHeight (D : SliceDatum) (h : D.CriticalClass → ℝ) : Prop :=
  ∀ ⦃a b x y⦄, a.IsRepresentedBy x → b.IsRepresentedBy y →
      D.functional x - D.functional y + 2 * Real.pi ^ 2 * D.flow x y = h a - h b

variable (D) in
/-- **Heights exist.** -/
theorem exists_isHeight : ∃ h, D.IsHeight h := by
  rcases isEmpty_or_nonempty D.CriticalClass with h | ⟨⟨c⟩⟩
  · exact ⟨fun _ => 0, fun a => isEmptyElim a⟩
  choose x₀ hx₀ using fun a : D.CriticalClass => a.exists_isRepresentedBy
  have hs (a : D.CriticalClass) := (hx₀ a).isMonopole.smooth
  refine ⟨fun a => D.functional (x₀ a) - D.functional (x₀ c) +
    2 * Real.pi ^ 2 * D.flow (x₀ a) (x₀ c), fun a b x y hx hy => ?_⟩
  -- the flow between monopoles of one class
  have h0 {a : D.CriticalClass} {x : MonopoleFloer.Field D.Slice}
      (hx : a.IsRepresentedBy x) :
      2 * Real.pi ^ 2 * D.flow (x₀ a) x = D.functional x - D.functional (x₀ a) := by
    obtain ⟨g, hg, rfl⟩ := (hx₀ a).iff.1 hx
    exact flow_gaugeField hg (hs a)
  have hx' := hx.isMonopole.smooth
  have hy' := hy.isMonopole.smooth
  have h1 := congrArg (Int.cast : ℤ → ℝ) (flow_add (D := D) (hs a) hx' hy')
  have h2 := congrArg (Int.cast : ℤ → ℝ) (flow_add (D := D) (hs a) (hs b) hy')
  have h3 := congrArg (Int.cast : ℤ → ℝ) (flow_add (D := D) (hs a) (hs b) (hs c))
  push_cast at h1 h2 h3
  linear_combination 2 * Real.pi ^ 2 * (h1 - h2 + h3) - h0 hx + h0 hy

end FurtherProofs.MonopoleKnot.SliceDatum
