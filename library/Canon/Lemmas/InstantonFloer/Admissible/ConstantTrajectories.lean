/-
Trajectories of index zero of the instanton complex.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.InstantonFloer.Admissible.DetOrientations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.ConstantPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Isomorphisms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Operator

/-!
# Trajectories of index zero

The velocity of a trajectory solves the linearised equation.  For good data this equation has no
solution but zero along a trajectory of index zero, so such a trajectory is constant.  The moduli
space of constant paths is a point, and its sign is one.

## Main results

* `FurtherProofs.InstantonKnot.Official.hasIndex_zero_iff`: a trajectory has the index zero if and
  only if it is constant.
* `InstantonFloer.Admissible.OrientationData.mem_trajectories_zero_iff`: **the trajectories of index
  zero** are the constant paths at the representatives of the generators.
* `InstantonFloer.Admissible.OrientationData.isFrameSign_const`: **the constant paths** have the
  sign one.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Function Manifold Module InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- A trajectory is constant if the linearised equation has no solution but zero. -/
theorem eq_of_injective_operator (hE : finrank ℝ E = 3) (h : N.term.IsTrajectory X Y a)
    (h0 : Injective (N.operator (pathForm a))) (t : ℝ) : a t = X := by
  obtain ⟨j, hj, hj0⟩ := exists_isJet_velocity hE h
  exact eq_of_jetValue_eq_zero h hj (h0 (hj0.trans (map_zero _).symm) ▸ map_zero _) t

end SliceDatum

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [SecondCountableTopology M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- **A trajectory of good data** has the index zero if and only if it is constant. -/
theorem hasIndex_zero_iff {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A}
    {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {w : Set M}
    {π : InstantonWeb.Perturbation A univ w} {c : MarkedConnection A univ w}
    {S : SliceTerm (quaternionBundle (I := I) g ho hA c.isConnection)}
    (hS : IsTermOf g ho hA π c.spin c.isConnection S) (hS' : S.IsRegular) (hg : IsGoodUpTo g π 0)
    {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsTrajectory X Y a) :
    HasIndex g π c.spin (fun t => c.form + ofForm (I := I) g ho hA c.bundle (a t)) 0 ↔
      ∀ t, a t = X := by
  let N : SliceDatum I :=
    { Slice := M
      frame := (frameCover (I := I) g ho hA).toMetricFrame
      bundle := quaternionBundle (I := I) g ho hA c.isConnection
      term := S }
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hz := SliceDatum.isField_pathForm (N := N) hE h
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have hF := h.isInstanton.isFredholm_sliceDeriv hS' hz.2 hC
  have h1 := hasIndex_of_realises (realises_of_isTrajectory g ho hA c.isConnection hS h hS'
    hz.1 hz.2 hC) hF
  have h2 : N.operator (pathForm a) = S.line.sliceDeriv hz.1 hz.2 hC 0 :=
    SliceDatum.operator_eq hz hC
  refine ⟨fun h3 => SliceDatum.eq_of_injective_operator (N := N) hE h ?_, fun h3 => ?_⟩
  · have h4 := hasIndex_unique_of_isConnection g π c.spin (fun t => isConnection_add_ofForm g ho hA
      c.isConnection (h.isFlowLine.isConnectionPath.isConnection t)) h1 h3
    have h5 := LinearMap.index_of_surjective
      (surjective_sliceDeriv hS hS' hg h hz.1 hz.2 hC h4.le)
    have := hF.finite_ker
    rw [h2]
    exact LinearMap.ker_eq_bot.1
      (Submodule.finrank_eq_zero.1 (Nat.cast_eq_zero.1 (h5.symm.trans h4)))
  · have h4 := SliceDatum.isInvertible_operator (N := N) hE hS' h h3
    rw [h2] at h4
    have h5 := LinearMap.index_of_surjective h4.surjective
    have h6 : (S.line.sliceDeriv hz.1 hz.2 hC 0).ker = ⊥ := LinearMap.ker_eq_bot.2 h4.injective
    rw [h6, finrank_bot] at h5
    rwa [h5, Nat.cast_zero] at h1

end Official

end FurtherProofs.InstantonKnot

namespace InstantonFloer.Admissible.OrientationData

open FurtherProofs.InstantonKnot

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} {d : OrientationData a}
  {x y : a.CriticalClass} {B : ℝ → FrameOneForm a.atlas}

/-- **The trajectories of index zero** are the constant paths at the representatives. -/
theorem mem_trajectories_zero_iff :
    B ∈ d.trajectories x y 0 ↔ x = y ∧ B = fun _ => (d.rep x).form := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hA i := (a.isPositive i).1
  obtain ⟨S, -, hS⟩ := Official.exists_isSmoothTerm a.metric a.isOriented hA a.perturbation
    (d.rep x).spin (d.rep x).isConnection
  have hS' : S.IsRegular := Official.isRegular a.toWebData hA (d.rep x) hS
  have hg : IsGoodUpTo a.metric a.perturbation 0 := isGoodUpTo_mono (by norm_num) a.isGood
  have hcrit := (d.representative x).1.2
  have hα := (d.rep x).isConnection
  have h0 {β : FrameOneForm a.atlas} (hβ : (d.rep x).bundle.IsConnection β) :
      (d.rep x).form + Official.ofForm (I := I) a.metric a.isOriented hA (d.rep x).bundle
        (Official.toForm (I := I) a.metric a.isOriented hA (β - (d.rep x).form)) = β := by
    rw [Official.ofForm_toForm _ _ _ hα (isOneForm_sub hβ hα), add_sub_cancel]
  have h1 {β : FrameOneForm a.atlas} (h : IsFlowLine a.metric a.perturbation (d.rep x).spin
      (d.rep x).form β B) (hβ : (d.rep x).bundle.IsConnection β) :
      HasIndex a.metric a.perturbation (d.rep x).spin B 0 ↔ B = fun _ => (d.rep x).form := by
    have h2 := Official.hasIndex_zero_iff hS hS' hg
      (Official.isTrajectory_of_isFlowLine a.metric a.isOriented hA hα hS hα hβ h)
    simp only [h0 (h.1 _)] at h2
    refine h2.trans ⟨fun h3 => funext fun t => ?_, fun h3 t => by rw [h3]⟩
    rw [← h0 (h.1 t), h3, h0 hα]
  refine ⟨fun ⟨τ, β, hτ, h, hk⟩ => ?_, ?_⟩
  · obtain rfl := (h1 h hτ.1).1 hk
    obtain ⟨-, -, rfl⟩ := (isFlowLine_const_iff hα hτ.1).1 h
    exact ⟨(d.representative x).2.symm.trans ((Quot.sound ⟨τ, hτ.2⟩ : (Quot.mk _
      (d.representative y).1 : a.CriticalClass) = Quot.mk _ (d.representative x).1).symm.trans
        (d.representative y).2), rfl⟩
  · rintro ⟨rfl, rfl⟩
    have h := (isFlowLine_const_iff hα hα).2 ⟨hcrit, rfl, rfl⟩
    exact ⟨_, _, ⟨hα, BifoldConnection.isIso_refl (d.rep x)⟩, h, (h1 h hα).2 rfl⟩

/-- **The constant path has the sign one.** -/
theorem isFrameSign_const {v : Fin 0 → FramePairPath a.atlas} :
    d.IsFrameSign x x (fun _ => (d.rep x).form) v 1 := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  have hA i := (a.isPositive i).1
  have hα := (d.rep x).isConnection
  have hcrit := (d.representative x).1.2
  have h0 := Official.isFraming_noBorder_const (ξ := d.field) (π := a.perturbation)
    (L := (d.rep x).spin) (ho := a.isOriented) (hA := hA) hα
  have hc := Official.isComplexFraming_noBorder_const (ξ := d.field) (π := a.perturbation)
    (L := (d.rep x).spin) (ho := a.isOriented) (hA := hA) hα
  obtain ⟨b, hb⟩ := (d.orientation x).exists_isGivenBy
  obtain ⟨K, hK, -⟩ := Official.exists_isSlidingFamily_const a.isOriented hA d.field a.perturbation
    (d.rep x).spin hα
  have h1 := Official.switchedOperator_top_zero (ξ := d.field) (π := a.perturbation)
    (L := (d.rep x).spin) (C := fun _ => (d.rep x).form) ▸ hK.eventually_isLinearOn ⊤ 0
  have h2 := Official.switchedOperator_zero_zero d.field a.perturbation (d.rep x).spin ▸
    hK.eventually_isLinearOn 0 0
  have h3 := Official.transport_conjugate_one b
  refine ⟨Quot.mk _ ⟨_, h0⟩, ⟨fun j => j.elim0, _, ⟨h0, rfl⟩, rfl, rfl, ?_⟩, isUnit_one, _, _,
    ⟨hα, BifoldConnection.isIso_refl (d.rep x)⟩, (isFlowLine_const_iff hα hα).2 ⟨hcrit, rfl, rfl⟩,
    _, b, b, _, ⟨h0, rfl⟩, Even.zero, hb, hb, hc, ?_⟩
  · rw [Matrix.det_isEmpty]
    exact one_pos
  · exact (Official.isTransportSign_const_iff (ho := a.isOriented) (hA := hA) hcrit h0 Even.zero hc
      hb.1 (h3.symm ▸ hb.1) (h0.hasRelSign_self h1) (h3.symm ▸ hb.1.hasRelSign_self h2)).2
        (one_mul 1).symm

end InstantonFloer.Admissible.OrientationData
