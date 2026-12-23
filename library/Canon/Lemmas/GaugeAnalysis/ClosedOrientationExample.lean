/-
Orientation data of the closed instanton complex of the Poincaré sphere.
-/
import Canon.Lemmas.GaugeAnalysis.BinaryIcosahedralQuotient
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.EndFraming

/-!
# Orientation data on the Poincaré sphere

On the orbit space of the binary icosahedral group with constant cylinder functions there is an
irreducible non-degenerate class, its operator has a framing on the sections of the orientations,
and these sections do not all vanish.  So orientation data exist there and are not vacuous.

* `GaugeAnalysis.InstantonClosed.exists_ne_zero_mem_orientationSections`: a section that does not
  vanish, over every non-empty closed manifold.
* `GaugeAnalysis.InstantonClosed.exists_binaryIcosahedral_orientationData`: the orientation data.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold3 InstantonFloer.Closed FarTopology.InstantonClosed
  FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace GaugeAnalysis.InstantonClosed

/-- Over a non-empty closed manifold some section of the orientations does not vanish. -/
theorem exists_ne_zero_mem_orientationSections {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) [CompactSpace M] [Nonempty M] :
    ∃ u ∈ orientationSections e, u ≠ 0 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : PairPath M := fun t => (fun _ => φ t • SingularInstanton.imUnit 0, 0)
  have hu : u ∈ sections e := by
    refine mem_sections_of_eq_zero (R := 2) ⟨⟨?_, fun a => contMDiff_const⟩, fun t x =>
      ⟨by simp [u, SingularInstanton.re_imUnit], fun a => by simp [u]⟩⟩ fun t ht => ?_
    · exact ((φ.contDiff.smul contDiff_const).contMDiff).comp contMDiff_fst
    · have : φ t = 0 := φ.zero_of_le_dist (by simpa [Real.dist_eq] using ht.le)
      ext <;> simp [u, this]
  obtain ⟨δ, hδ, hs⟩ := hu.2.2.2
  refine ⟨u, ⟨hu.1, hu.2.1, hu.2.2.1, ⟨δ, hδ, fun j w => ?_⟩, fun η hη j w => ?_⟩, fun h => ?_⟩
  · exact (hs j w).imp fun C hC t _ => hC t (mem_univ t)
  · obtain ⟨C, hC⟩ := hs j w
    refine ⟨|C|, fun t _ x => ?_⟩
    have hle : C * Real.exp (-δ * |t|) ≤ |C| * Real.exp (η * |t|) :=
      mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
        (Real.exp_pos _).le (abs_nonneg C)
    exact ⟨(hC t (mem_univ t) x).1.trans hle, fun a => ((hC t (mem_univ t) x).2 a).trans hle⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have h1 : φ 0 • SingularInstanton.imUnit 0 = (0 : ℍ[ℝ]) := congrFun (congrArg Prod.fst (congrFun h 0)) x
  rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_smul] at h1
  exact SingularInstanton.imUnit_ne_zero 0 h1

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- **The Poincaré sphere has orientation data with a generator**: in some frame, for every
constant cylinder function, orientation data exist and there is a class to orient. -/
theorem exists_binaryIcosahedral_orientationData
    [MeasurableSpace (SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ e : OrientedFrame (SphereQuotient.orientation Quaternion.binaryIcosahedral),
      ∀ π : (loopFreeFamily e).Element,
        Nonempty (OrientationData (loopFreeFamily e) π) ∧
          Nonempty (IrreducibleCriticalClass (loopFreeFamily e) π) := by
  obtain ⟨-, e, he⟩ := GaugeAnalysis.exists_binaryIcosahedral_example
  exact ⟨e, fun π => ⟨nonempty_orientationData_of_nondegenerate fun A hA _ => (he π).2.1 A hA,
    (he π).2.2⟩⟩

end GaugeAnalysis.InstantonClosed

end
