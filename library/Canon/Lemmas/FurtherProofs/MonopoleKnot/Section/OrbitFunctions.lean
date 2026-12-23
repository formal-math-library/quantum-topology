/-
Invariant functions of the pairs on a slice that vanish on given gauge orbits only.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PhaseInvariants
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Equivariant
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.OrbitFunction

/-!
# Invariant functions and gauge orbits

Gauge invariant functions of the pairs on a slice separate the gauge orbits.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isEquivariantFunction_eq_zero_iff`: functions that
  vanish on given gauge orbits only.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_eq_gaugeField_of_forall`: separation.
-/

open scoped Manifold ContDiff
open Manifold MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- **Invariant functions that vanish on given gauge orbits only.** -/
theorem exists_isEquivariantFunction_eq_zero_iff (R : Finset (MonopoleFloer.Field D.Slice))
    (hR : ∀ x ∈ R, IsSmoothField x) : ∃ H : MonopoleFloer.Field D.Slice → ℝ,
      D.IsEquivariantFunction (fun _ => 1) (fun x => (H x : ℂ)) ∧ ∀ x, IsSmoothField x →
        0 ≤ H x ∧ (H x = 0 ↔ ∃ r ∈ R, ∃ g ∈ gaugeGroup D.Slice,
          x = gaugeField D.isLocalFrameOn D.field g r) := by
  obtain ⟨H, hH, hg, h0⟩ := exists_orbitFunction D.isLocalFrameOn
    ⟨D.contMDiff_field, D.field_ne_zero⟩ R hR
  refine ⟨H, ⟨fun {x g} hx hg' => ?_, ?_, fun {k z} hz => ?_⟩, h0⟩
  · rw [hg g hg' x hx, one_mul]
  · obtain ⟨c, hc, h⟩ := hH.exists_contDiff 0
    exact ⟨_, Complex.ofRealCLM.contDiff.comp hc, fun x hx w hw =>
      congrArg Complex.ofReal (h x hx w hw)⟩
  · exact Complex.ofRealCLM.contDiff.comp
      (hH.contDiff D.isLocalFrameOn (s := fun _ => 0) contDiff_const hz)

/-- **Gauge invariant functions separate the gauge orbits.** -/
theorem exists_eq_gaugeField_of_forall {x x' : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (hx' : IsSmoothField x')
    (h : ∀ F : MonopoleFloer.Field D.Slice → ℝ,
      D.IsEquivariantFunction (fun _ => 1) (fun x => (F x : ℂ)) → F x' = F x) :
    ∃ g ∈ gaugeGroup D.Slice, x' = gaugeField D.isLocalFrameOn D.field g x := by
  obtain ⟨H, hH, h0⟩ := exists_isEquivariantFunction_eq_zero_iff {x} (by simpa using hx)
  simpa using (h0 _ hx').2.1 ((h H hH).trans ((h0 _ hx).2.2
    ⟨x, by simp, _, const_mem_gaugeGroup norm_one, (gaugeField_one x).symm⟩))

end FurtherProofs.MonopoleKnot.SliceDatum
