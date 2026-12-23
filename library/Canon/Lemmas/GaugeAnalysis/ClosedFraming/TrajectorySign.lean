/-
The sign of one regular trajectory of index one, from the pieces at its two ends alone.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.AuxiliaryPair
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GluedFramingSigns
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GluedFramings
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianSwitchModel
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.LocallyFramed
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.IndexOneOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TrajectorySign

/-!
# The sign of one trajectory

A regular trajectory of index one between irreducible non-degenerate critical points has a sign for
framings of its two ends, whatever the other critical points of the perturbation are: its switch
square has models, so it is framed and its pieces glue, and any two auxiliary pairs are positive on
the velocity, which spans the kernel.  The orbit then has this sign as well.

## Main results

* `GaugeAnalysis.exists_forall_isTrajectorySign`: the sign, the same at all translates.
* `GaugeAnalysis.gluesWithSign_of_isTrajectorySign`: every auxiliary pair glues with it.
* `GaugeAnalysis.isOrbitSign_of_forall_translate`: the sign of the orbit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed
  FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border relSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}
  {fα fβ : Border (PairPath M) (PairPath M)}

/-- The switch square of a path between non-degenerate irreducible points is framed and has
models. -/
theorem isLocallyFramed_and_hasSwitchModels (hα : IsEndFraming P π α fα)
    (hβ : IsEndFraming P π β fβ) (hndα : IsNondegenerate P π α) (hndβ : IsNondegenerate P π β)
    (h : IsFlowLine P π α β A) :
    IsLocallyFramed e (fun t => hessian P π (A t)) ∧
      HasSwitchModels e (fun t => hessian P π (A t)) (endOperator P π α) (endOperator P π β) := by
  have hinjα := injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 hndα
  have hinjβ := injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 hndβ
  have hpath := isEndPath_of_isFlowLine h
  refine ⟨isLocallyFramed_of_isEndPath hpath hα.1.1 hβ.1.1 hinjβ, fun n hn => ?_⟩
  obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_hessian P π hα.1.1 hβ.1.1 hinjα hinjβ
  filter_upwards [Ioc_mem_nhdsGT hg] with d hd
  obtain ⟨B, Xm, Xp, hB⟩ := hmod d hd n hn A hpath
  exact ⟨_, _, B, Xm, Xp, hB⟩

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- An auxiliary pair frames the two operators along the path. -/
theorem isPathFraming_of_isAuxiliaryPair {bA c : Border (PairPath M) (PairPath M)}
    (hp : IsAuxiliaryPair P π bA c A) :
    IsPathFraming e (fun t => hessian P π (A t)) bA ∧
      IsPathComplexFraming e (fun t => hessian P π (A t)) c := by
  obtain ⟨hm0, -, hf, -, hc⟩ := hp
  refine ⟨⟨by simp [hm0], ?_⟩, ?_⟩
  · rw [pathOperator_hessian_zero, coe_orientationSubmodule]
    exact hf
  · rw [IsPathComplexFraming, coe_orientationSubmodule]
    exact hc

/-- **A trajectory has a sign, all translates the same**, for framings of its two ends. -/
theorem exists_forall_isTrajectorySign (hα : IsEndFraming P π α fα) (hβ : IsEndFraming P π β fβ)
    (hndα : IsNondegenerate P π α) (hndβ : IsNondegenerate P π β) (h : IsFlowLine P π α β A)
    (hreg : IsRegular P π A) (hone : HasIndexOne P π A) :
    ∃ σ, ∀ τ, IsTrajectorySign P π fα fβ (fun t => A (t + τ)) σ := by
  obtain ⟨hL, hm⟩ := isLocallyFramed_and_hasSwitchModels hα hβ hndα hndβ h
  have hb : ∀ {bA c}, IsAuxiliaryPair P π bA c A →
      IsPathFraming e (fun t => hessian P π (A t)) bA ∧
        IsPathComplexFraming e (fun t => hessian P π (A t)) c := isPathFraming_of_isAuxiliaryPair
  have hv : velocity A ∈ orientationSubmodule e := by
    refine sectionsSubmodule_le_orientationSubmodule ?_
    rw [← SetLike.mem_coe, coe_sectionsSubmodule]
    exact velocity_mem_sections h
  refine exists_isTrajectorySign_translate hL
    (exists_isAuxiliaryPair hα.1 hβ.1 hα.2.1 hβ.2.1 hndα hndβ h hreg hone)
    (fun bA c hp => exists_isGluedFraming_of_models hL hm hα.2.2 hβ.2.2 (hb hp).1 (hb hp).2)
    fun bA c bA' c' hp hp' => ?_
  have h1 := relSign_eq_one_of_pos_of_mem_ker (isLinearMap_pathOperator_of_locallyFramed hL).1 hv
    (by rw [pathOperator_hessian_zero]; exact linearizedOperator_velocity h)
    hp'.1 hp'.2.1 hp.1 hp.2.1 (hb hp').1.2 (hb hp).1.2 hp'.2.2.2.1 hp.2.2.2.1
  exact ((eventually_relSign_early_of_models hL hm hα.2.2 (hb hp).1 (hb hp').1).and
    (eventually_relSign_late_of_models hL hm hβ.2.2 (hb hp).2 (hb hp').2)).mono
      fun T hT => ⟨hT.1.trans h1, hT.2⟩

/-- **Every auxiliary pair glues with the sign**, not only one of them. -/
theorem gluesWithSign_of_isTrajectorySign (hα : IsEndFraming P π α fα)
    (hβ : IsEndFraming P π β fβ) (hndα : IsNondegenerate P π α) (hndβ : IsNondegenerate P π β)
    (h : IsFlowLine P π α β A) {σ : ℤ} (hσ : IsTrajectorySign P π fα fβ A σ)
    {bA c : Border (PairPath M) (PairPath M)} (hp : IsAuxiliaryPair P π bA c A) :
    GluesWithSign P π bA c fα fβ A σ := by
  obtain ⟨hL, hm⟩ := isLocallyFramed_and_hasSwitchModels hα hβ hndα hndβ h
  obtain ⟨R, hE, hT⟩ := exists_isGluedFraming_of_models hL hm hα.2.2 hβ.2.2
    (isPathFraming_of_isAuxiliaryPair hp).1 (isPathFraming_of_isAuxiliaryPair hp).2
  obtain ⟨s, hsu, hs⟩ := exists_transportSign_switchTime hL hE hT
  have hglue : GluesWithSign P π bA c fα fβ A s := ⟨R / 2, fun T hT' => by
    simpa [sub_eq_add_neg, add_comm] using hs 0 T (by rw [abs_zero]; linarith)⟩
  rwa [← hσ.2.2 bA c hp s hsu hglue]

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- A framing in the orientation data is a framing of an end. -/
theorem isEndFraming_framing (d : OrientationData P π) (a : IrreducibleCriticalClass P π) :
    IsEndFraming P π (d.rep a) (d.framing a) := by
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hB' : B.1 = d.rep a := hB
  refine ⟨hB' ▸ B.2.1, hB' ▸ B.2.2, ?_⟩
  rw [coe_orientationSubmodule]
  exact (d.orientation a).2

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- **The orbit of a trajectory has the sign that all its translates have.** -/
theorem isOrbitSign_of_forall_translate {d : OrientationData P π}
    {a b : IrreducibleCriticalClass P π} {p : (ℝ → Form M) × (M → ℍ[ℝ])}
    (hp : p ∈ indexOneTrajectories d a b) {σ : ℤ}
    (hσ : ∀ τ, IsTrajectorySign P π (d.framing a)
      ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) (fun t => p.1 (t + τ)) σ) :
    IsOrbitSign d a b (translationOrbit p.1) σ := by
  refine ⟨⟨p, hp, rfl⟩, fun q hq hqO => ?_⟩
  obtain ⟨c, hc⟩ : q.1 ∈ translationOrbit p.1 := hqO ▸ ⟨0, by simp⟩
  have hend : gaugeTransform e p.2 (d.rep b) = gaugeTransform e q.2 (d.rep b) := by
    refine eq_of_isExpSmall_sub (c := c) hp.2.1.2.2.2.2 ?_
    have h := hq.2.1.2.2.2.2
    rwa [hc] at h
  rw [hc, ← transport_gaugeConj_eq (isIrreducible_rep d b) hp.1 hq.1 hend]
  exact hσ c

end GaugeAnalysis

end
