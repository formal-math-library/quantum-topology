/-
Official signs count the trajectories as the instanton complex does.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Representatives
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SliceClock
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.BasisSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Clocks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.FiniteOrbits

/-!
# Official numbers

In the instanton complex each trajectory of index one has a sign, that of its velocity.  If signs on
the cylinder give these signs and are coherent, then the numbers of trajectories with clocks are the
entries of the differential.

## Main results

* `FurtherProofs.InstantonKnot.index_sliceDeriv_eq_iff`: the index of a trajectory.
* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.isOfficial`: **the numbers**.
* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.exists_isTrajectorySign`: each
  trajectory of index one has a sign.
* `FurtherProofs.InstantonKnot.FloerSlice.HasOfficialSigns.finite_orbits`: there are finitely many
  up to translation.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Module InstantonWeb InstantonFloer.Admissible
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.InstantonKnot

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- The trajectories of index one, in terms of the linearised equation. -/
private theorem SliceDatum.mem_rigidTrajectories_iff (hE : finrank ℝ E = 3)
    {X : {B // N.term.IsCritical B}} {t : N.CriticalClass}
    {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {p : Prop}
    (h : ∀ {Y}, N.term.IsTrajectory X.1 Y a → ∀ (hA : N.bundle.cylinder.IsConnection (pathForm a))
      (hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K) {C : ℝ≥0}
      (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C),
        (N.term.line.sliceDeriv hA hb hC 0).toLinearMap.index = 1 ↔ p) :
    a ∈ N.rigidTrajectories X t ↔
      p ∧ ∃ Y : {B // N.term.IsCritical B}, ⟦Y⟧ = t ∧ N.term.IsTrajectory X.1 Y.1 a := by
  refine and_congr_left fun ⟨Y, _, ha⟩ => ?_
  have hA := isField_pathForm hE ha
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  rw [← h ha hA.1 hA.2 hC, operator_eq hA hC]
  rfl

private theorem toForm_pathVelocity {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : N.bundle.IsConnectionPath a) :
    (fun p => toForm (imaginaryPart (pathForm (pathVelocity a) p))) = pathForm (pathVelocity a) :=
  funext fun p => toForm_imaginaryPart (ha.velocity.isConnection_pathForm.2 p)

end

/-- **The index of a trajectory** is that of its linearised equation. -/
theorem index_sliceDeriv_eq_iff {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [I.Boundaryless] {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A} {ho : A.IsOriented}
    {hA : ∀ i, Convex ℝ (A.domain i)} {w : Set M} {π : InstantonWeb.Perturbation A univ w}
    {c : MarkedConnection A univ w}
    {S : SliceTerm (Official.quaternionBundle (I := I) g ho hA c.isConnection)}
    (hS : Official.IsTermOf g ho hA π c.spin c.isConnection S) (hS' : S.IsRegular)
    {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsTrajectory X Y a)
    (ha : (Official.quaternionBundle (I := I) g ho hA c.isConnection).cylinder.IsConnection
      (pathForm a)) (hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K) {C : ℝ≥0}
    (hC : (Official.quaternionBundle (I := I) g ho hA
      c.isConnection).cylinder.imaginaryForms.IsEmbedded C) {k : ℤ} :
    (S.line.sliceDeriv ha hb hC 0).toLinearMap.index = k ↔ HasIndex g π c.spin
      (fun t => c.form + Official.ofForm (I := I) g ho hA c.bundle (a t)) k := by
  have h1 := Official.hasIndex_of_realises
    (Official.realises_of_isTrajectory g ho hA c.isConnection hS h hS' ha hb hC)
    (h.isInstanton.isFredholm_sliceDeriv hS' hb hC)
  refine ⟨fun h2 => h2 ▸ h1, fun h2 => GaugeAnalysis.hasIndex_unique_of_isConnection g π c.spin
    (fun t => ?_) h1 h2⟩
  exact Official.isConnection_add_ofForm g ho hA c.isConnection
    (h.isFlowLine.isConnectionPath.isConnection t)

/-- **The trajectories** on one marked bundle are paths of forms. -/
private theorem image_trajectories {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation I M} {w : Set M}
    {a : InstantonFloer.Admissible.FloerData o w} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
    {θ : M → ℂ} {hw : IsTransverseCurve I θ w} {c : MarkedConnection a.atlas univ w}
    {S : SliceTerm (Official.quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection)}
    {hS : Official.IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S}
    {d : OrientationData a} (hd : Official.IsOnBundle d c) {x y : a.CriticalClass}
    {X : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hX : X = Official.toForm (I := I) a.metric a.isOriented hA ((d.rep x).form - c.form)) {n : ℤ} :
    (fun b t => c.form + Official.ofForm (I := I) a.metric a.isOriented hA c.bundle (b t)) ''
      {b | HasIndex a.metric a.perturbation c.spin
        (fun t => c.form + Official.ofForm (I := I) a.metric a.isOriented hA c.bundle (b t)) n ∧
          ∃ Y : {B // S.IsCritical B}, Official.classEquiv a.toWebData hA hw c hS ⟦Y⟧ = y ∧
            S.IsTrajectory X Y b} = d.trajectories x y n := by
  subst hX
  refine Subset.antisymm ?_ fun B hB => ?_
  · rintro _ ⟨b, ⟨h1, Y, hY, h2⟩, rfl⟩
    have h3 := h2.isFlowLine.isConnectionPath.isConnection
    refine (hd.mem_trajectories_iff hA hw hS).2 ⟨h1, fun t =>
      Official.isConnection_add_ofForm a.metric a.isOriented hA c.isConnection (h3 t), Y, hY, ?_⟩
    simpa only [Official.toForm_ofForm_add a.metric a.isOriented hA c.isConnection (h3 _)] using h2
  · obtain ⟨h1, h2, Y, hY, h3⟩ := (hd.mem_trajectories_iff hA hw hS).1 hB
    have h4 (t : ℝ) : c.form + Official.ofForm (I := I) a.metric a.isOriented hA c.bundle
        (Official.toForm (I := I) a.metric a.isOriented hA (B t - c.form)) = B t := by
      rw [Official.ofForm_toForm a.metric a.isOriented hA c.isConnection
        (GaugeAnalysis.isOneForm_sub (h2 t) c.isConnection), add_sub_cancel]
    exact ⟨_, ⟨by simpa only [h4] using h1, Y, hY, h3⟩, funext h4⟩

namespace FloerSlice

variable {N : FloerSlice} {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {X : {B // N.datum.term.IsCritical B}} {t : N.datum.CriticalClass}

/-- **The trajectories of index one.** -/
private theorem mem_rigidTrajectories_iff : a ∈ N.datum.rigidTrajectories X t ↔
    HasIndex N.data.metric N.data.perturbation N.reference.spin (fun t => N.connection (a t)) 1 ∧
      ∃ Y : {B // N.datum.term.IsCritical B}, ⟦Y⟧ = t ∧ N.datum.term.IsTrajectory X.1 Y.1 a :=
  letI := borel N.Space
  haveI : BorelSpace N.Space := ⟨rfl⟩
  haveI : SecondCountableTopology N.Space := inferInstanceAs (SecondCountableTopology N.datum.Slice)
  SliceDatum.mem_rigidTrajectories_iff (by simp) fun h hA hb _ hC =>
    index_sliceDeriv_eq_iff N.exists_term.choose_spec.2 N.isRegular h hA hb hC

/-- **The velocity of a trajectory.** -/
private theorem velocity_connection (ha : N.datum.bundle.IsConnectionPath a) :
    OrientationData.velocity (fun t => N.connection (a t)) =
      N.pairPath (pathForm (pathVelocity a)) := by
  refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · refine Eq.symm (Eq.trans (b := Official.ofSection (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) N.reference.bundle (fun _ => 0) i x) rfl ?_)
    unfold Official.ofSection
    split_ifs
    · rw [map_zero, map_zero]
      rfl
    · rfl
  · exact ((Official.hasDerivAt_ofForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) (fun p => (MetricBundle.hasDerivAt_cylinder
        (ha.isSmooth.isDiffAt (t, p))).differentiableAt.hasDerivAt) i x μ).const_add _).deriv

variable {d : OrientationData N.data}

/-- **The trajectories of the complex** are those of the slice. -/
private theorem image_rigidTrajectories (hd : Official.IsOnBundle d N.reference)
    {s : N.datum.CriticalClass} (hX : X.1 = Official.toForm (I := 𝓡 3) N.data.metric
      N.data.isOriented (fun i => (N.data.isPositive i).1)
        ((d.rep (N.classEquiv s)).form - N.reference.form)) :
    (fun a r => N.connection (a r)) '' N.datum.rigidTrajectories X t =
      d.trajectories (N.classEquiv s) (N.classEquiv t) 1 := by
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  refine Eq.trans (congrArg _ (Set.ext fun a => mem_rigidTrajectories_iff.trans
    (and_congr_right' (exists_congr fun Y => and_congr_left' ?_)))) (image_trajectories
      (hA := fun i => (N.data.isPositive i).1) (hw := N.marked.isTransverseCurve)
      (hS := N.exists_term.choose_spec.2) hd hX)
  exact N.classEquiv.apply_eq_iff_eq.symm

/-- **The official sign of a trajectory of index one** is that of its velocity. -/
private theorem isTrajectorySign_of_isVelocitySign {η : ℤ} {o : N.datum.Signs}
    (ho : N.HasOfficialSigns η d o) {s : N.datum.CriticalClass} (hX : X.1 =
      Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented (fun i => (N.data.isPositive i).1)
        ((d.rep (N.classEquiv s)).form - N.reference.form))
    (ha : a ∈ N.datum.rigidTrajectories X t) {σ : ℤ}
    (hσ : SliceDatum.IsVelocitySign (o (SliceDatum.limits s t)) a σ) (c : ℝ) :
    d.IsTrajectorySign (N.classEquiv s) (N.classEquiv t) (fun r => N.connection (a (r + c)))
      (η * σ) := by
  have h1 := SliceDatum.mem_rigidTrajectories_translate (by simp) N.isMorse ha c
  obtain ⟨j, S, hS, h2, rfl⟩ := hσ c
  have h3 := h1.2.choose_spec.2.isFlowLine.isConnectionPath
  have h5 := (congrArg N.pairPath (toForm_pathVelocity h3)).trans (velocity_connection h3).symm
  have h6 : (fun r => N.connection (a (r + c))) ∈
      d.trajectories (N.classEquiv s) (N.classEquiv t) 1 :=
    image_rigidTrajectories ho.isOnBundle hX ▸ ⟨_, h1, rfl⟩
  have h4 := ho.isFrameSign (k := 1) h6 h2 (J := fun _ => j) (fun _ => hS.isJet) hS.corner_eq hS.isInvertible (fun _ => hS.apply_eq_zero)
    (by simpa using hS.pos)
  exact ⟨h6, (congrArg₂ (d.IsFrameSign (N.classEquiv s) (N.classEquiv t) fun r =>
    N.connection (a (r + c))) (funext fun _ => h5) (congrArg (· * _) (pow_one η))).mp h4⟩

/-- Trajectories with the same translates. -/
private theorem translationOrbit_eq_iff {a a' : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : N.datum.bundle.IsConnectionPath a) (ha' : N.datum.bundle.IsConnectionPath a') :
    OrientationData.translationOrbit (fun r => N.connection (a r)) =
      OrientationData.translationOrbit (fun r => N.connection (a' r)) ↔
        ∃ τ : ℝ, a' = fun θ => a (θ + τ) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨τ, hτ⟩ := h.symm.subset
      ⟨0, funext fun t => congrArg (fun r => N.connection (a' r)) (add_zero t)⟩
    refine ⟨τ, funext fun θ => ?_⟩
    have h1 {b : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
        (hb : N.datum.bundle.IsConnection b) :=
      Official.toForm_ofForm_add (I := 𝓡 3) N.data.metric N.data.isOriented
        (fun i => (N.data.isPositive i).1) N.reference.isConnection hb
    refine (h1 (ha'.isConnection θ)).symm.trans (Eq.trans ?_ (h1 (ha.isConnection (θ + τ))))
    exact congrArg (fun B => Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) (B - N.reference.form)) (congrFun hτ θ).symm
  · rintro ⟨τ, rfl⟩
    refine ((Equiv.addRight τ).surjective.range_comp _).symm.trans
      (congrArg range (funext fun c => funext fun t => ?_))
    exact congrArg (fun r => N.connection (a r)) (add_assoc t c τ).symm

private theorem isCount_count (e : OrientedFrame N.marked.orientation) {o : N.datum.Signs}
    (ho : N.HasOfficialSigns (-lineSign) d o) (hi : ∀ x, (o x).IsInvariant) :
    SliceDatum.IsCount (N := N.datum) o fun s t =>
      (d.count (N.classEquiv s) (N.classEquiv t) : ℂ) := by
  choose X hX hX' using exists_representative ho.isOnBundle
  have h1 := SliceDatum.isCount (N := N.datum) (by simp) (N.isRegularUpTo.mono (by norm_num))
    (N.exists_isClock e) hi hX
    (e := fun a => OrientationData.translationOrbit fun r => N.connection (a r))
    (R := fun s t O σ => ∀ B ∈ O, d.IsTrajectorySign (N.classEquiv s) (N.classEquiv t) B σ)
    (fun s t a ha a' ha' => translationOrbit_eq_iff ha.2.choose_spec.2.isFlowLine.isConnectionPath
      ha'.2.choose_spec.2.isFlowLine.isConnectionPath)
    fun s t a ha σ hσ σ' => ?_
  · refine (congrArg (SliceDatum.IsCount o) (funext fun s => funext fun t => ?_)).mp h1
    rw [OrientationData.count, OrientationData.signedCount,
      ← image_rigidTrajectories ho.isOnBundle (hX' s), image_image]
  · refine ⟨fun h => Official.eq_of_isFrameSign (h _ ⟨0, rfl⟩).2
      (isTrajectorySign_of_isVelocitySign ho (hX' s) ha hσ 0).2, ?_⟩
    rintro rfl _ ⟨c, rfl⟩
    exact isTrajectorySign_of_isVelocitySign ho (hX' s) ha hσ c

/-- **Official signs count the trajectories** as the instanton complex does. -/
theorem HasOfficialSigns.isOfficial {o : N.datum.Signs} (ho : N.HasOfficialSigns (-lineSign) d o)
    (e : OrientedFrame N.marked.orientation) {τ : N.data.CriticalClass → FrameZeroForm N.data.atlas}
    (hd : Official.IsCarried N.orientation d τ)
    (hc : SliceDatum.IsCoherent (N := N.datum) N.degree o) : N.IsOfficial o := by
  have h1 (s t : N.Generator) : (d.count s t : ℂ) = N.differential s t := by
    rw [differential, matrix, OrientationData.differential,
      AdmissibleFloer.operatorOfMatrix_single_apply, one_mul, hd.count_eq]
  refine ⟨?_, hc⟩
  simpa only [h1] using isCount_count e ho hc.isInvariant

/-- **Every trajectory of index one has a sign**, which it shares with its translates. -/
theorem HasOfficialSigns.exists_isTrajectorySign {η : ℤ} {o : N.datum.Signs}
    (ho : N.HasOfficialSigns η d o) {x y : N.data.CriticalClass}
    {B : ℝ → FrameOneForm N.data.atlas} (hB : B ∈ d.trajectories x y 1) :
    ∃ σ, ∀ C ∈ OrientationData.translationOrbit B, d.IsTrajectorySign x y C σ := by
  obtain ⟨s, rfl⟩ := N.classEquiv.surjective x
  obtain ⟨t, rfl⟩ := N.classEquiv.surjective y
  obtain ⟨X, rfl, hX⟩ := exists_representative ho.isOnBundle s
  rw [← image_rigidTrajectories ho.isOnBundle hX] at hB
  obtain ⟨a, ha, rfl⟩ := hB
  obtain ⟨σ, hσ⟩ := SliceDatum.exists_isVelocitySign_of_mem (by simp)
    (N.isRegularUpTo.mono (by norm_num)) ha o
  refine ⟨η * σ, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact isTrajectorySign_of_isVelocitySign ho hX ha hσ c

/-- **There are finitely many trajectories of index one** up to translation. -/
theorem HasOfficialSigns.finite_orbits {η : ℤ} {o : N.datum.Signs} (ho : N.HasOfficialSigns η d o)
    (h : N.IsOfficial o) (x y : N.data.CriticalClass) :
    (OrientationData.translationOrbit '' d.trajectories x y 1).Finite := by
  obtain ⟨s, rfl⟩ := N.classEquiv.surjective x
  obtain ⟨t, rfl⟩ := N.classEquiv.surjective y
  obtain ⟨X, rfl, hX⟩ := exists_representative ho.isOnBundle s
  obtain ⟨e⟩ := N.nonempty_orientedFrame
  rw [← image_rigidTrajectories ho.isOnBundle hX, image_image]
  exact h.toIsCount.finite_image_rigidTrajectories (by simp) (N.isRegularUpTo.mono (by norm_num))
    (N.exists_isClock e) h.isCoherent.isInvariant fun a ha a' ha' =>
      translationOrbit_eq_iff ha.2.choose_spec.2.isFlowLine.isConnectionPath
        ha'.2.choose_spec.2.isFlowLine.isConnectionPath

end FloerSlice

end FurtherProofs.InstantonKnot
