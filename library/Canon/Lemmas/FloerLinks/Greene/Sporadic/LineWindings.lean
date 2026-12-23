/-
The windings of a closed line of the chart.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Framing
import Canon.Lemmas.FloerLinks.Greene.Sporadic.SideOne
import Canon.Lemmas.FloerLinks.Greene.Sporadic.SideTwo

/-!
# The windings of a line

A closed curve of the surface along a chart path that gains `m` turns of the angle winds `m` times
by both phases of the first side.  Its windings around the two inner circles are the exponent sums
of the word of the path on the second side.

## Main results

* `hasWindings_chartLine`: the four windings.
* `hasWindings_lineIX`, `hasWindings_lineX`: their values for the lines of types IX and X.
-/

open Set Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped Manifold unitInterval

noncomputable section

namespace FloerLinks.Greene.Sporadic

open Knot.SphereTunnel (S3)
open SolidTorusBraid

/-- The winding around a missing point of a closed curve along a path with equal ends. -/
theorem hasWinding_puncturePhase_path (i : Fin 2) {α : Type*} [TopologicalSpace α]
    (f : C(α, ↥twicePuncturedPlane)) {P Q : α} (γ : Path P Q) {z : C(ℝ, ↥twicePuncturedPlane)}
    (hper : z (2 * Real.pi) = z 0) (hz : ∀ s : I, z (2 * Real.pi * s) = f (γ s)) :
    HasWinding (fun t => puncturePhase i (z t))
      (phaseWeight i (reading (γ.map f.continuous))).toAdd := by
  have he : f P = f Q := by
    have h0 := hz 0
    have h1 := hz 1
    simp only [Set.Icc.coe_zero, mul_zero, Path.source] at h0
    simp only [Set.Icc.coe_one, mul_one, Path.target] at h1
    rw [← h0, ← h1, hper]
  rw [← reading_cast (γ.map f.continuous) rfl he]
  exact hasWinding_puncturePhase_reading i _ hz

/-- **The four windings of a closed line of the chart.** -/
theorem hasWindings_chartLine {P Q : ↥chartDomain} (γ : Path P Q) {m d : ℤ}
    (hQ : Q.1 = (P.1.1 + 2 * Real.pi * m, P.1.2 + d)) {c : C(ℝ, ↥(sideOne ∩ sideTwo))}
    (hper : c (2 * Real.pi) = c 0) (hc : ∀ s : I, (c (2 * Real.pi * s) : S3) = chartMap (γ s)) :
    (∀ i, HasWinding (fun t => sidePhase i ⟨c t, (c t).2.1⟩) m) ∧
      HasWinding (fun t => lineAngle 2 ⟨c t, notMem_lineCircle_two (c t).2.2⟩)
        (phaseWeight 0 (chartReading γ)).toAdd ∧
      HasWinding (fun t => roundAngle ⟨c t, notMem_roundCircle (c t).2.2⟩)
        (phaseWeight 1 (chartReading γ)).toAdd := by
  let c₁ : C(ℝ, ↥sideOne) := ⟨fun t => ⟨c t, (c t).2.1⟩, by fun_prop⟩
  let c₂ : C(ℝ, ↥sideTwo) := ⟨fun t => ⟨c t, (c t).2.2⟩, by fun_prop⟩
  have hper₁ : c₁ (2 * Real.pi) = c₁ 0 :=
    Subtype.ext (congrArg (fun z : ↥(sideOne ∩ sideTwo) => z.1) hper)
  have hper₂ : c₂ (2 * Real.pi) = c₂ 0 :=
    Subtype.ext (congrArg (fun z : ↥(sideOne ∩ sideTwo) => z.1) hper)
  have houter : ∀ i, HasWinding (fun t => puncturePhase i (outerMap (c₂ t)))
      (phaseWeight i (chartReading γ)).toAdd := fun i =>
    hasWinding_puncturePhase_path i (outerMap.comp chartTwo) γ (z := outerMap.comp c₂)
      (by simp only [ContinuousMap.comp_apply, hper₂]) fun s => by
        simp only [ContinuousMap.comp_apply]
        exact congrArg (fun y => outerMap y) (Subtype.ext (hc s))
  have hl := hasWinding_lineAngle_of_outer (κ := c₂) hper₂ (houter 0)
  have hr := hasWinding_roundAngle_of_outer (κ := c₂) hper₂ (houter 1)
  refine ⟨fun i => ?_, hl, hr⟩
  have h := hasWinding_puncturePhase_path i innerView γ (z := sideOneMap.comp c₁)
    (by simp only [ContinuousMap.comp_apply, hper₁]) fun s => by
      simp only [innerView, ContinuousMap.comp_apply]
      exact congrArg (fun y => sideOneMap y) (Subtype.ext (hc s))
  rw [reading_innerView, angleWord_add_turn P Q m d hQ] at h
  have hw : (phaseWeight i ((angleWord P)⁻¹ * (FreeGroup.of 1 ^ m * angleWord P))).toAdd = m := by
    fin_cases i <;> simp [phaseWeight]
  rw [hw] at h
  simpa only [sidePhase, ContinuousMap.comp_apply, ContinuousMap.coe_mk, c₁] using h

variable {P Q : ↥chartDomain} {γ : Path P Q} {d : ℤ}
  (hQ : Q.1 = (P.1.1 + 2 * Real.pi, P.1.2 + d)) {c : C(ℝ, ↥(sideOne ∩ sideTwo))}
  (hper : c (2 * Real.pi) = c 0) (hc : ∀ s : I, (c (2 * Real.pi * s) : S3) = chartMap (γ s))

include hQ hper hc

/-- The windings of the line of type IX. -/
theorem hasWindings_lineIX (hγ : chartReading γ = FreeGroup.of 0) :
    HasWinding (fun t => sidePhase 0 ⟨c t, (c t).2.1⟩) 1 ∧
      HasWinding (fun t => sidePhase 1 ⟨c t, (c t).2.1⟩) 1 ∧
      HasWinding (fun t => lineAngle 2 ⟨c t, notMem_lineCircle_two (c t).2.2⟩) 1 ∧
      HasWinding (fun t => roundAngle ⟨c t, notMem_roundCircle (c t).2.2⟩) 0 := by
  obtain ⟨h, hl, hr⟩ := hasWindings_chartLine γ (m := 1) (by simpa using hQ) hper hc
  exact ⟨h 0, h 1, by simpa [hγ, phaseWeight] using hl, by simpa [hγ, phaseWeight] using hr⟩

/-- The windings of the line of type X. -/
theorem hasWindings_lineX (hγ : chartReading γ = FreeGroup.of 0 * FreeGroup.of 1) :
    HasWinding (fun t => sidePhase 0 ⟨c t, (c t).2.1⟩) 1 ∧
      HasWinding (fun t => sidePhase 1 ⟨c t, (c t).2.1⟩) 1 ∧
      HasWinding (fun t => lineAngle 2 ⟨c t, notMem_lineCircle_two (c t).2.2⟩) 2 ∧
      HasWinding (fun t => roundAngle ⟨c t, notMem_roundCircle (c t).2.2⟩) 1 := by
  obtain ⟨h, hl, hr⟩ := hasWindings_chartLine γ (m := 1) (by simpa using hQ) hper hc
  exact ⟨h 0, h 1, by simpa [hγ, phaseWeight] using hl, by simpa [hγ, phaseWeight] using hr⟩

end FloerLinks.Greene.Sporadic

end
