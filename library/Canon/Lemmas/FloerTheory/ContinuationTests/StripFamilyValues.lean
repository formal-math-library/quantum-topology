/-
Families over the strip on the torus that jump, and families that leave their set in the middle.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FloerAnalysis.Triangle.ShearFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Families over the strip: smoothness, the middle piece, larger sets

A family over the strip is smooth in the time and lies in its set at every time, not only near
the two ends.  On the torus, with the sheared complex structures, a family that jumps from one
structure to another is none, and neither is a smooth excursion from the complex structure to a
sheared one and back, in the set of the complex structure alone.

## Main results

* `FloerTheory.ContinuationTests.not_isStripFamily_jump`: the jump is no family.
* `FloerTheory.ContinuationTests.isStripFamily_excursion`: the excursion is a family in the set of
  all sheared structures.
* `FloerTheory.ContinuationTests.not_isStripFamily_excursion`: it is none in the set of the complex
  structure alone, although both of its ends are there.
* `FloerTheory.ContinuationTests.isContinuationMap_mono`: a continuation map for a set is one for
  every larger set.
-/

noncomputable section

namespace FloerTheory.ContinuationTests

open scoped Manifold ContDiff Polynomial Topology
open Set Filter FloerAnalysis FloerAnalysis.ShearFamily HeegaardFloer HeegaardFloer.TorusShear

/-- The jump from the complex structure to the sheared one at time zero is no family. -/
theorem not_isStripFamily_jump (T : ℝ)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))) :
    ¬ IsStripFamily (fun _ : Fin 1 => TorusTriangle.meridian) (fun _ => TorusTriangle.longitude)
      markedPoint cornerSet AngleTorus.flatMetric U (fun _ => shearField 0) (fun _ => shearField 1)
      T fun _ t => shearField (if t ≤ 0 then 0 else 1) := by
  rintro ⟨⟨-, hsm⟩, -⟩
  have hv : ∀ v : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) crossing,
      shearField 0 crossing v = shearField 1 crossing v := by
    intro v
    have hcont : Continuous fun t : ℝ =>
        (⟨crossing, shearField (if t ≤ 0 then 0 else 1) crossing v⟩ :
          TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)) :=
      hsm.continuousOn.comp_continuous
        (f := fun t : ℝ => (((0 : ℝ), t),
          (⟨crossing, v⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))))
        (by fun_prop) fun t => ⟨⟨⟨le_rfl, zero_le_one⟩, trivial⟩, trivial⟩
    have hfib : Continuous fun t : ℝ =>
        (shearField (if t ≤ 0 then 0 else 1) crossing v : Fin 1 → ℂ) :=
      ((trivializationAt (Fin 1 → ℂ) (TangentSpace 𝓘(ℝ, Fin 1 → ℂ)) crossing).continuousOn
        |>.comp_continuous hcont fun t => by simp).snd.congr fun t => by
          exact (tangentBundleCore 𝓘(ℝ, Fin 1 → ℂ)
            (SymmetricProductSpace AngleTorus 1)).coordChange_self
            (achart _ crossing) crossing (mem_chart_source _ _) _
    have hr := hfib.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    have hev : (fun t : ℝ => (shearField (if t ≤ 0 then 0 else 1) crossing v : Fin 1 → ℂ))
        =ᶠ[𝓝[>] (0 : ℝ)] fun _ => shearField 1 crossing v :=
      eventually_nhdsWithin_of_forall fun t ht => by simp [not_le.2 (mem_Ioi.1 ht)]
    have := tendsto_nhds_unique (X := Fin 1 → ℂ) hr (tendsto_const_nhds.congr' hev.symm)
    simp only [if_pos le_rfl] at this
    exact this
  exact zero_ne_one (shearField_crossing_injective (ContinuousLinearMap.ext hv))

/-- The parameter of the excursion: zero for `t ≤ -1` and for `t ≥ 1`, one at `t = 0`. -/
def excursion (t : ℝ) : ℝ :=
  Real.smoothTransition (t + 1) - Real.smoothTransition t

/-- The excursion is a family from the complex structure to itself among the sheared ones. -/
theorem isStripFamily_excursion :
    IsStripFamily (fun _ : Fin 1 => TorusTriangle.meridian) (fun _ => TorusTriangle.longitude)
      markedPoint cornerSet AngleTorus.flatMetric (range shearField) (fun _ => shearField 0)
      (fun _ => shearField 0) 1 fun _ t => shearField (excursion t) := by
  have hs : ContDiff ℝ ∞ excursion :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      Real.smoothTransition.contDiff
  refine ⟨⟨fun s _ t p v => (isNearlySymmetric_shearField _).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ p v,
    (contMDiff_shearField.comp (((hs.comp contDiff_snd).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)).contMDiffOn⟩, fun s _ t => ⟨⟨(isNearlySymmetric_shearField _).1, _, rfl⟩,
        fun ht => ?_, fun ht => ?_⟩⟩
  · simp [excursion, Real.smoothTransition.zero_of_nonpos (show t + 1 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show t ≤ 0 by linarith)]
    rfl
  · simp [excursion, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ t + 1 by linarith),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ t by linarith)]
    rfl

/-- Both ends lie in the set of the complex structure alone, the middle does not. -/
theorem not_isStripFamily_excursion (T : ℝ) :
    ¬ IsStripFamily (fun _ : Fin 1 => TorusTriangle.meridian) (fun _ => TorusTriangle.longitude)
      markedPoint cornerSet AngleTorus.flatMetric {shearField 0} (fun _ => shearField 0)
      (fun _ => shearField 0) T fun _ t => shearField (excursion t) := fun h => by
  have h0 : shearField (excursion 0) = shearField 0 := (h.2 0 ⟨le_rfl, zero_le_one⟩ 0).1.2
  rw [excursion, zero_add, Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero] at h0
  exact one_ne_zero (shearField_crossing_injective (congrFun h0 crossing))

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {U U' : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
    (SymmetricProductSpace D.Surface (D.genus + 1 - 1)))}
  {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) Y} {J J' : D.StructurePath}
  {m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]] D.homology J' f (D.spinGenerators s)}

omit [CompactSpace Y] in
/-- A continuation map for a set of structures is one for every larger set. -/
theorem isContinuationMap_mono (h : IsContinuationMap D U f s J J' m) (hU : U ⊆ U') :
    IsContinuationMap D U' f s J J' m := by
  obtain ⟨T, K, ⟨hK, h'⟩, hr, hm⟩ := h
  exact ⟨T, K, ⟨hK, fun r hr' t => ⟨⟨(h' r hr' t).1.1, hU (h' r hr' t).1.2⟩, (h' r hr' t).2⟩⟩,
    hr, hm⟩

end FloerTheory.ContinuationTests

end
