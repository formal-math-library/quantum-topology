/-
Good perturbations are those for which the instantons of small index are regular.
-/
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.IndexEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.InstantonTrajectory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Invariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.Marked
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.RegularFlowLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Perturbation

/-!
# Good perturbations and instantons

A perturbation is `k`-good if and only if its critical connections are non-degenerate and the
linearised equation is onto at all instantons of index at most `k` over the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.isRegularWith_of_surjective`: regular instantons.
* `FurtherProofs.InstantonKnot.SliceTerm.IsInstanton.index_sliceDeriv_eq`: gauge transforms have
  the same index.
* `FurtherProofs.InstantonKnot.Official.isGoodUpTo_iff`: good perturbations.
-/

open scoped Manifold ContDiff Quaternion NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (IsTransverseCurve)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

section General

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A : ℝ × N → PropertyP.FormSpace}

/-- **Regular instantons**: there are no obstructions if the linearised equation is onto. -/
theorem isRegularWith_of_surjective (hA : F.cylinder.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C)
    (h : Function.Surjective (S.line.sliceDeriv hA hb hC 0)) (𝓢 : Set (SliceTerm F)) :
    S.IsRegularWith 𝓢 A := by
  intro ψ hψ _
  have h1 : MemLp (fun x => imaginaryPart (ψ x)) 2 T.cylinder.volume :=
    imaginaryPart.comp_memLp' hψ.memLp
  have h2 : ∀ᵐ x ∂T.cylinder.volume, toForm (h1.toLp _ x) = ψ x := h1.coeFn_toLp.mono fun x hx => by
    rw [hx, toForm_imaginaryPart (hψ.re_eq_zero x)]
  obtain ⟨J, hJ⟩ := h (h1.toLp _)
  have h3 := inner_sliceDeriv_eq_zero hA hb hC hψ h2 J
  rw [hJ, inner_self_eq_zero] at h3
  have h4 : (fun x => ‖ψ x‖) =ᵐ[T.cylinder.volume] fun _ => 0 := by
    filter_upwards [h2, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h2 h4
    rw [← h2, h3, h4, Pi.zero_apply, map_zero, norm_zero]
  exact funext fun x => norm_eq_zero.1 (congrFun ((hψ.isSmooth.continuous_norm.ae_eq_iff_eq
    T.cylinder.volume continuous_const).1 h4) x)

end General

variable {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N] [ConnectedSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A B : ℝ × N → PropertyP.FormSpace}

/-- **Gauge transforms have the same index.** -/
theorem IsInstanton.index_sliceDeriv_eq (hS : S.IsRegular) (hA : S.IsInstanton A)
    (hB : S.IsInstanton B) (h : F.cylinder.IsGaugeEquivalent A B) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hb' : ∃ K, ∀ x, ‖B x‖ ≤ K) {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C) :
    (S.line.sliceDeriv hA.isConnection hb hC 0).toLinearMap.index =
      (S.line.sliceDeriv hB.isConnection hb' hC 0).toLinearMap.index := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  let : MeasurableSpace N := borel N
  let M : SliceDatum I := ⟨N, T, F, S⟩
  have : ConnectedSpace M.Slice := ‹ConnectedSpace N›
  obtain ⟨s, s', A₀, R, hA₀, hn, hs⟩ := IsInstanton.exists_mem_withLimits (N := M) hS hA
  have hb₀ := M.cylinder.exists_norm_le hA₀ hs
  exact (SliceDatum.index_sliceDeriv_eq (N := M) hS hA hb hC hA₀ hb₀ hn hs).trans
    (SliceDatum.index_sliceDeriv_eq (N := M) hS hB hb' hC hA₀ hb₀
      (hn.of_isGaugeEquivalent h) hs).symm

end SliceTerm

namespace Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [ConnectedSpace M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {w : Set M} {θ : M → ℂ}
  {π : InstantonWeb.Perturbation A univ w} {c : MarkedConnection A univ w}
  {S : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection)} {K : ℝ≥0}

omit [CompactSpace M] [ConnectedSpace M] in
/-- Critical connections for a slice term are critical connections of the marked bundle. -/
theorem add_ofForm_mem_criticalSet {P : BifoldBundle A} {B : FrameOneForm A} {hB : P.IsConnection B}
    {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)}
    (hS : IsTermOf g ho hA π L hB S) {X : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : S.IsCritical X) :
    B + ofForm (I := 𝓡 3) g ho hA P X ∈ criticalForms g π L := by
  rwa [← isCritical_toForm_iff g ho hA hB hS
    (isConnection_add hB (isOneForm_ofForm g ho hA hB hX.1.1)), add_sub_cancel_left,
    toForm_ofForm g ho hA P hX.1.2]

variable (hS : IsTermOf g ho hA π c.spin c.isConnection S)
  (hK : (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).cylinder.imaginaryForms.IsEmbedded K)
  {k : ℤ}
include hS

/-- The instantons of small index are regular if the perturbation is good. -/
private theorem isRegularWith_of_isGoodUpTo (hr : S.IsRegular) (hg : IsGoodUpTo g π k)
    {A' : ℝ × M → PropertyP.FormSpace} (h : A' ∈ S.smallInstantons hK k) :
    S.IsRegularWith ∅ A' := by
  obtain ⟨hA', hb, hi⟩ := h
  obtain ⟨X, Y, a, ha, u, hu, h1⟩ := hA'.exists_isTrajectory finrank_euclideanSpace_fin hr
  have hX := add_ofForm_mem_criticalSet hS
    (ha.exists_orderSize_left_le finrank_euclideanSpace_fin).1
  have hY := add_ofForm_mem_criticalSet hS
    (ha.exists_orderSize_right_le finrank_euclideanSpace_fin).1
  have hn := (isRegular_iff g ho hA c.isConnection hS).1 hr
  have hC := isFlowLine_of_isTrajectory g ho hA c.isConnection hS ha
  have h2 : pathForm (fun t => toForm (I := 𝓡 3) g ho hA
      (c.form + ofForm (I := 𝓡 3) g ho hA c.bundle (a t) - c.form)) = pathForm a :=
    congrArg pathForm <| funext fun t => by
      rw [add_sub_cancel_left,
        toForm_ofForm g ho hA c.bundle (ha.isFlowLine.isConnectionPath.isConnection t).2]
  obtain ⟨h3, hb', h4⟩ := exists_realises_of_isFlowLine hS hK hX.1 hY.1 (hn _ hX) (hn _ hY) hC
  have h5 := h3.isFredholm_sliceDeriv hr hb' hK
  have h6 := hA'.index_sliceDeriv_eq hr h3 ⟨u, hu, h1.trans h2.symm⟩ hb hb' hK
  have h7 := (Supplements.isGoodOver hg { c with form := _, isConnection := hX.1 } hX).2 _ hY _ hC
    _ (h6.symm.trans_le hi) (hasIndex_of_realises h4 h5)
  rw [← SliceTerm.isRegularWith_gaugeTransform_iff hA'.isConnection hu, h1, ← h2]
  exact SliceTerm.isRegularWith_of_surjective h3.isConnection hb' hK
    ((isRegular_iff_surjective h4 h5).1 h7) ∅

/-- **Good perturbations**: the critical connections are non-degenerate, and the instantons of small
index are regular. -/
theorem isGoodUpTo_iff (hw : IsTransverseCurve (𝓡 3) θ w) : IsGoodUpTo g π k ↔
    S.IsRegular ∧ ∀ A' ∈ S.smallInstantons hK k, S.IsRegularWith ∅ A' := by
  refine ⟨fun hg => ?_, fun ⟨hr, h⟩ => ?_⟩
  · have hr := (isRegular_iff g ho hA c.isConnection hS).2 fun α hα =>
      (Supplements.isGoodOver hg { c with form := α, isConnection := hα.1 } hα).1
    exact ⟨hr, fun A' => isRegularWith_of_isGoodUpTo hS hK hr hg⟩
  · have hn := (isRegular_iff g ho hA c.isConnection hS).1 hr
    exact isGoodUpTo_of_marked ho hA hw c hn fun α hα β hβ C hC =>
      regularUpTo_of_isRegularWith hS hK hα.1 hβ.1 (hn α hα) (hn β hβ) hC hr h

end Official

end FurtherProofs.InstantonKnot
