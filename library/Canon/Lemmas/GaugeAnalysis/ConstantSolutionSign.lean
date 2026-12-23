/-
The continuation map of constant data at a non-degenerate generator.
-/
import Canon.Lemmas.GaugeAnalysis.BinaryIcosahedralQuotient
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantOperator
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.EndFraming
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GluedFramingSigns
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianSwitchModel
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.LocallyFramed

/-!
# The constant solution counts one

Where the representative of an irreducible class is non-degenerate, the constant line there is a
solution of index zero of the constant interpolating data, its only sign is `1`, and the
continuation map of these data fixes the generator.  The Poincaré sphere with constant cylinder
functions has such a class.

## Main results

* `GaugeAnalysis.isSolutionSign_constantData_eq_one_iff`: the sign of the constant line.
* `GaugeAnalysis.continuationMap_constantData_single`: the continuation map fixes the generator.
* `GaugeAnalysis.exists_continuationMap_single_binaryIcosahedral`: on the Poincaré sphere.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed
  FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {H : Homotopy P π P π}

/-- **The constant line at a non-degenerate representative has the sign `1` and no other.** -/
theorem isSolutionSign_constantData_eq_one_iff (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    (d : OrientationData P π) (a : IrreducibleCriticalClass P π)
    (hnd : IsNondegenerate P π (d.rep a)) (σ : ℤ) :
    H.IsSolutionSign d d a a (fun _ => d.rep a) σ ↔ σ = 1 := by
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hcrit : d.rep a ∈ criticalSet P π := (show B.1 = d.rep a from hB) ▸ B.2.1
  have hα := hcrit.1
  have hinj : Function.Injective (hessianEnd P π hα) :=
    (injective_iff_map_eq_zero _).2 fun u hu => toPair_injective (by
      rw [map_zero]
      refine eq_zero_of_isNondegenerate P π (isIrreducible_rep d a) hnd (isSmoothPair_toPair u) ?_
      rw [← toPair_hessianEnd P π hα, hu, map_zero])
  have hL := isLocallyFramed_const hα hinj
  obtain ⟨g, hg, hmodel⟩ := exists_isSwitchModel_hessian P π hα hα hinj hinj
  have hm : HasSwitchModels e (fun _ => hessian P π (d.rep a)) (endOperator P π (d.rep a))
      (endOperator P π (d.rep a)) := fun n hn => by
    filter_upwards [Ioc_mem_nhdsGT hg] with r hr
    obtain ⟨X, Xm, Xp, hX⟩ := hmodel r hr n hn (fun _ => d.rep a)
      (isEndPath_of_isFlowLine (FarTopology.InstantonClosed.isFlowLine_const P π hcrit))
    exact ⟨_, _, X, Xm, Xp, hX⟩
  refine isSolutionSign_constantData_iff hf hc d a (existsUnique_linearizedOperator_const hα)
    (existsUnique_complexOperator_const hα) hL (fun c hcc => ?_) σ
  set c₀ : Border (PairPath M) (PairPath M) := Border.ofComplex (fun u t => pairI (u t)) 0 0
    Fin.elim0 (fun _ => Fin.elim0) 0
  have hc₀ : IsPathComplexFraming e (fun _ => hessian P π (d.rep a)) c₀ := by
    rw [IsPathComplexFraming, coe_orientationSubmodule]
    exact ⟨0, 0, _, _, _, rfl, fun _ _ i => i.elim0,
      isFraming_of_level_zero rfl rfl (existsUnique_complexOperator_const hα)⟩
  have hc' : IsPathComplexFraming e (fun _ => hessian P π (d.rep a)) c := by
    rw [IsPathComplexFraming, coe_orientationSubmodule]
    exact hcc
  have hβ : (d.framing a).IsFraming (endOperator P π (d.rep a))
      (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) := by
    rw [coe_orientationSubmodule]
    exact (d.orientation a).2
  filter_upwards [eventually_relSign_late_of_models hL hm hβ hc' hc₀] with T hT
  rwa [show gluedBorder c₀ (d.framing a) (-T, T) =
      (d.framing a).transport (shift T) (shift (-T)) from append_eq_of_level_zero rfl rfl _] at hT

/-- **The continuation map of constant data fixes a non-degenerate generator.** -/
theorem continuationMap_constantData_single (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    (d : OrientationData P π) (a : IrreducibleCriticalClass P π)
    (hnd : IsNondegenerate P π (d.rep a)) :
    H.continuationMap d d (Finsupp.single a 1) = Finsupp.single a 1 := by
  classical
  have hval : ∀ b, signedSum (Prod.fst '' H.indexZeroSolutions d d a b)
      (H.IsSolutionSign d d a b) = if a = b then 1 else 0 := fun b => by
    rw [fst_indexZeroSolutions_constantData hf hc]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, signedSum_eq_finsum (s := fun _ => (1 : ℤ)) fun A hA => ?_]
      · simp
      · obtain ⟨-, rfl⟩ := hA
        exact ⟨(isSolutionSign_constantData_eq_one_iff hf hc d a hnd 1).2 rfl,
          fun σ hσ => (isSolutionSign_constantData_eq_one_iff hf hc d a hnd σ).1 hσ⟩
    · rw [if_neg hab, show {A : ℝ → Form M | a = b ∧ A = fun _ => d.rep a} = ∅ by simp [hab]]
      simp [signedSum]
  simp only [Homotopy.continuationMap, matrixMap, Finsupp.linearCombination_single, one_smul]
  rw [finsum_eq_single _ a fun b hb => by rw [hval, if_neg (Ne.symm hb), Finsupp.single_zero],
    hval, if_pos rfl]

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- **A non-zero continuation map on the Poincaré sphere**: with constant cylinder functions some
orientation data have a generator which is the value of the constant data on itself, by a solution
of sign `1`. -/
theorem exists_continuationMap_single_binaryIcosahedral
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral))
      (π : (loopFreeFamily e).Element) (d : OrientationData (loopFreeFamily e) π)
      (a : IrreducibleCriticalClass (loopFreeFamily e) π)
      (H : Homotopy (loopFreeFamily e) π (loopFreeFamily e) π),
      (∀ σ, H.IsSolutionSign d d a a (fun _ => d.rep a) σ ↔ σ = 1) ∧
        H.continuationMap d d (Finsupp.single a 1) = Finsupp.single a 1 := by
  obtain ⟨-, e, he⟩ := exists_binaryIcosahedral_example
  obtain ⟨-, hnd, ⟨a⟩⟩ := he (loopFreeFamily e).zero
  obtain ⟨d⟩ := nonempty_orientationData_of_nondegenerate fun A hA _ => hnd A hA
  obtain ⟨H, hf, hc⟩ := exists_constantData (loopFreeFamily e) (loopFreeFamily e).zero
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hnd' := hnd (d.rep a) ((show B.1 = d.rep a from hB) ▸ B.2.1)
  exact ⟨e, _, d, a, H, isSolutionSign_constantData_eq_one_iff hf hc d a hnd',
    continuationMap_constantData_single hf hc d a hnd'⟩

end GaugeAnalysis

end
