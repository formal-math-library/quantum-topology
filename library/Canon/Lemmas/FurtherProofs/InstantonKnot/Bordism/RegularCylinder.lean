/-
The trajectories of good data are regular solutions over the cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.RegularFlowLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TrajectoryOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Regular

/-!
# Regular cylinders

The data of the instanton homology of a closed three-manifold are good: the linearised equation is
onto along the trajectories up to the index four.  So the solutions over the cylinder are regular up
to the dimension four.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.isCylindrical_family`: far out the equation on a
  cylinder is that of its slices.
* `FurtherProofs.InstantonKnot.Official.surjective_sliceDeriv`: the linearised equation is onto.
* `FurtherProofs.InstantonKnot.FloerSlice.isMorse`: the slice of an end is regular.
* `FurtherProofs.InstantonKnot.FloerSlice.isRegularUpTo`: so is the cylinder over it.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Function Manifold Module InstantonWeb GaugeAnalysis
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem exists_abs_iteratedDeriv_one_le (k : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, |iteratedDeriv k (fun _ : ℝ => (1 : ℝ)) t| ≤ C :=
  ⟨1, fun t => by rw [iteratedDeriv_const]; split_ifs <;> simp⟩

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] (N : SliceDatum J)

omit [J.Boundaryless] in
private theorem time_cylinder_eq {p q : ℝ × N.Slice} (h : q.1 = p.1)
    (hp : 0 < N.cylinder.time p) : N.cylinder.time q = N.cylinder.time p := by
  obtain ⟨k, r, hr, rfl⟩ := N.cylinder.isEndSystem.exists_map_eq hp
  rcases k with k | k
  · have h1 := N.cylinder.isEndSystem.apply_map (.inl k) (r.1, q.2)
      (((N.cylinder.endAt (.inl k)).mem_source_map (r.1, q.2)).2
        (((N.cylinder.endAt (.inl k)).mem_source_map r).1 hr))
    refine Eq.trans ?_ (h1.trans (N.cylinder.isEndSystem.apply_map (.inl k) r hr).symm)
    exact congrArg N.cylinder.time (Prod.ext h rfl)
  · have h1 := N.cylinder.isEndSystem.apply_map (.inr k) (r.1, q.2)
      (((N.cylinder.endAt (.inr k)).mem_source_map (r.1, q.2)).2
        (((N.cylinder.endAt (.inr k)).mem_source_map r).1 hr))
    refine Eq.trans ?_ (h1.trans (N.cylinder.isEndSystem.apply_map (.inr k) r hr).symm)
    exact congrArg N.cylinder.time (Prod.ext h rfl)

/-- **The equation on a cylinder** is that of its slices. -/
theorem isCylindrical_family (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
    (N.family Λ).IsCylindrical N.cylinder where
  posDef _ _ := Matrix.PosDef.one
  isAdapted := N.isAdapted_family Λ
  exists_isLocalOver := by
    refine ⟨0, fun f h p hfh => N.term.majorant_perturbation_congr contDiff_const
      exists_abs_iteratedDeriv_one_le fun _ y => hfh (p.1, y) ?_, fun m => m.elim⟩
    rcases le_or_gt (N.cylinder.time p) 0 with h1 | h1
    · refine (max_eq_left (le_of_not_gt fun h2 => ?_)).trans (max_eq_left h1).symm
      exact h1.not_gt ((N.time_cylinder_eq (p := (p.1, y)) (q := p) rfl h2).symm ▸ h2)
    · exact congrArg (max 0) (N.time_cylinder_eq rfl h1)

end SliceDatum

/-- **The linearised equation along a trajectory** is onto up to the index up to which the
perturbation is good. -/
theorem Official.surjective_sliceDeriv {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [I.Boundaryless] {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A} {ho : A.IsOriented}
    {hA : ∀ i, Convex ℝ (A.domain i)} {w : Set M} {π : InstantonWeb.Perturbation A univ w}
    {c : MarkedConnection A univ w}
    {S : SliceTerm (quaternionBundle (I := I) g ho hA c.isConnection)}
    (hS : IsTermOf g ho hA π c.spin c.isConnection S) (hS' : S.IsRegular) {k : ℤ}
    (hg : IsGoodUpTo g π k) {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y a)
    (ha : (quaternionBundle (I := I) g ho hA c.isConnection).cylinder.IsConnection (pathForm a))
    (hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K) {C : ℝ≥0}
    (hC : (quaternionBundle (I := I) g ho hA c.isConnection).cylinder.imaginaryForms.IsEmbedded C)
    (hk : (S.line.sliceDeriv ha hb hC 0).toLinearMap.index ≤ k) :
    Surjective (S.line.sliceDeriv ha hb hC 0) := by
  have hcrit {b : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : S.IsCritical b) :
      c.form + ofForm (I := I) g ho hA c.bundle b ∈ criticalForms g π c.spin :=
    (isCritical_toForm_iff g ho hA c.isConnection hS
      (isConnection_add_ofForm g ho hA c.isConnection hb.1)).1
        ((toForm_ofForm_add g ho hA c.isConnection hb.1).symm ▸ hb)
  have hX := (h.exists_orderSize_left_le (by simp)).1
  have hY := (h.exists_orderSize_right_le (by simp)).1
  let α : MarkedConnection A univ w :=
    ⟨c.bundle, _, isConnection_add_ofForm g ho hA c.isConnection hX.1, c.spin, c.isMarking⟩
  have h1 := isFlowLine_of_isTrajectory g ho hA c.isConnection hS h
  have h2 := realises_of_isTrajectory g ho hA c.isConnection hS h hS' ha hb hC
  have h3 := h.isInstanton.isFredholm_sliceDeriv hS' hb hC
  refine (h2.surjective_iff h3).1 fun f => ?_
  obtain ⟨u, hu, hf⟩ := (Supplements.isGoodOver hg α (hcrit hX)).2 _ (hcrit hY) _ h1 _ hk
    (hasIndex_of_realises h2 h3) f.1 f.2
  exact ⟨⟨u, hu⟩, (agreeOnCharts_iff_restrictPair f.2.1).1 hf⟩

namespace FloerSlice

variable (N : FloerSlice)

private theorem isRegularTo {d : ℤ} (hd : IsGoodUpTo N.data.metric N.data.perturbation d)
    (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N.datum) (fun _ : Fin 1 => N.datum) k).CriticalClass) :
    N.datum.perturbation.problem.IsRegularTo {z | z.2 ∈ N.datum.cylinder.withLimits x} d :=
  letI := borel N.Space
  haveI : BorelSpace N.Space := ⟨rfl⟩
  haveI : SecondCountableTopology N.Space := inferInstanceAs (SecondCountableTopology N.datum.Slice)
  SliceDatum.isRegularTo (by simp) N.isRegular (fun h hA hb _ hC hk =>
    Official.surjective_sliceDeriv N.exists_term.choose_spec.2 N.isRegular hd h hA hb hC hk) x

/-- **The slice of an end** is regular. -/
theorem isMorse : N.datum.IsMorse where
  connectedSpace := inferInstance
  finite := N.finite_criticalClass
  isRegular := N.isRegular
  isRegularTo s t z hz L hL hF hk :=
    N.isRegularTo N.data.isGood _ z hz L hL hF (hk.trans (by norm_num))

/-- **The cylinder over the slice of an end** is regular up to the index up to which the
perturbation is good. -/
theorem isRegularUpTo_of_isGoodUpTo {d : ℤ} (hd : IsGoodUpTo N.data.metric N.data.perturbation d) :
    N.datum.cylinder.IsRegularUpTo N.datum.perturbation d where
  isMorse k := by rcases k with k | k <;> exact N.isMorse
  isCylindrical := N.datum.isCylindrical_family Unit
  isRegularTo := N.isRegularTo hd
  isRegularTo_perturbation k s t := by rcases k with k | k <;> exact N.isRegularTo hd _

/-- **The cylinder over the slice of an end** is regular up to the dimension four. -/
theorem isRegularUpTo : N.datum.cylinder.IsRegularUpTo N.datum.perturbation 4 :=
  N.isRegularUpTo_of_isGoodUpTo (isGoodUpTo_mono (by norm_num) N.data.isGood)

end FloerSlice

end FurtherProofs.InstantonKnot
