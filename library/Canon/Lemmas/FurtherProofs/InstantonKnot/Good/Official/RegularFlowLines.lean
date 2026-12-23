/-
Gradient lines are regular if the solutions over the cylinder are.
-/
import Canon.Lemmas.GaugeAnalysis.WebGradientPlane
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.NearTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Trajectory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EndOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathRealises
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Trajectory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KernelCokernel

/-!
# Regular gradient lines

The linearised flow equation along a gradient line between non-degenerate critical connections has
on decaying sections the index of the linearised anti-self-duality equation, and is onto if that
equation is.  So the gradient lines up to some index are regular if the solutions over the cylinder
are so.

## Main results

* `FurtherProofs.InstantonKnot.Official.hasIndex_of_realises`: the index.
* `FurtherProofs.InstantonKnot.Official.regularUpTo_of_isRegularWith`: regular gradient lines.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Filter Manifold MeasureTheory Module InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open ContinuousLinearMap (IsFredholm)
open InstantonFloer.Admissible (restrictPair FramePairPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A}

/-- Equality on the charts with a path of pairs of forms. -/
theorem agreeOnCharts_iff_restrictPair {u v : FramePairPath A} (hv : ∀ t, v t ∈ pairForms P) :
    AgreeOnCharts u v ↔ (fun t => restrictPair (u t)) = v := by
  have h1 (t : ℝ) : restrictPair (v t) = v t := restrictPair_eq_self (hv t)
  constructor
  · intro h
    funext t
    rw [← h1]
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    by_cases hx : x ∈ A.domain i
    · simp [restrictPair, hx, (h t i x hx).1]
    · simp [restrictPair, hx]
    · simp [restrictPair, hx, (h t i x hx).2]
    · simp [restrictPair, hx]
  · rintro rfl t i x hx
    exact ⟨by simp [restrictPair, hx], funext fun μ => by simp [restrictPair, hx]⟩

/-- Equality on the charts up to a path of pairs of forms. -/
theorem agreeOnCharts_add_iff {u v y : FramePairPath A} (hv : ∀ t, v t ∈ pairForms P)
    (hy : ∀ t, y t ∈ pairForms P) :
    AgreeOnCharts (u + v) y ↔ (fun t => restrictPair (u t)) + v = y := by
  have h1 : (fun t => restrictPair (u t)) + v = fun t => restrictPair ((u + v) t) :=
    funext fun t => ((isLinearMap_restrictPair.map_add (u t) (v t)).trans
      (congrArg (restrictPair (u t) + ·) (restrictPair_eq_self (hv t)))).symm
  rw [h1]
  exact agreeOnCharts_iff_restrictPair hy

variable [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {B α β : FrameOneForm A} {hB : P.IsConnection B} {w : Set M}
  {π : InstantonWeb.Perturbation A univ w} {L : SpinLift P (univ \ (∅ ∪ w))}
  {C : ℝ → FrameOneForm A}

section Realised

variable {T : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 (frameCover (I := I) g ho hA).toMetricFrame.cylinder.volume}
  (h : (decayingSpaces g ho hA hB).Realises
    (fun u t => restrictPair (linearizedOperator g π L C u t)) T) (hT : IsFredholm T)

include h hT

/-- **The index of the linearised flow equation** is that of the operator which realises it. -/
theorem hasIndex_of_realises : HasIndex g π L C T.toLinearMap.index := by
  obtain ⟨k, m, v, z, hk, hv, hv0, hs, hz, hy⟩ := h.exists_mem_kernel_cokernel hT
  refine ⟨k, m, v, z, hk, hv, fun j => ⟨(hv0 j).1, ?_⟩, fun u hu h0 => hs u hu ?_, hz,
    fun y hyP => (existsUnique_congr fun c => exists_congr fun u => and_congr_right fun hu =>
      ?_).1 (hy y hyP)⟩
  · exact (agreeOnCharts_iff_restrictPair (P := P) fun _ => (pairForms P).zero_mem).2 (hv0 j).2
  · exact (agreeOnCharts_iff_restrictPair (P := P) fun _ => (pairForms P).zero_mem).1 h0
  · have h1 : ∑ j, c j • z j ∈ decayingSections P :=
      (decayingSections P).sum_mem fun j _ => (decayingSections P).smul_mem _ (hz j)
    exact (agreeOnCharts_add_iff h1.1 hyP.1).symm

/-- **The linearised flow equation is onto** if and only if the operator which realises it is. -/
theorem isRegular_iff_surjective : IsRegular g π L C ↔ Function.Surjective T := by
  refine Iff.trans ⟨fun hC v => ?_, fun hs v hv => ?_⟩ (h.surjective_iff hT)
  · obtain ⟨u, hu, h1⟩ := hC v v.2
    exact ⟨⟨u, hu⟩, (agreeOnCharts_iff_restrictPair (P := P) v.2.1).1 h1⟩
  · obtain ⟨u, hu⟩ := hs ⟨v, hv⟩
    exact ⟨u, u.2, (agreeOnCharts_iff_restrictPair (P := P) hv.1).2 hu⟩

end Realised

section FlowLine

variable [SecondCountableTopology M] {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}
  (hS : IsTermOf g ho hA π L hB S) {K : ℝ≥0}
  (hK : (quaternionBundle (I := I) g ho hA hB).cylinder.imaginaryForms.IsEmbedded K)
  (hα : P.IsConnection α) (hβ : P.IsConnection β) (hnα : IsNondegenerate g π L α)
  (hnβ : IsNondegenerate g π L β) (hC : InstantonWeb.IsFlowLine g π L α β C)

include hS hα hβ hnα hnβ hC

/-- **Gradient lines are instantons**, with the same linearised equation. -/
theorem exists_realises_of_isFlowLine :
    ∃ (h : S.IsInstanton (pathForm fun t => toForm (I := I) g ho hA (C t - B)))
      (hb : ∃ K, ∀ p, ‖pathForm (fun t => toForm (I := I) g ho hA (C t - B)) p‖ ≤ K),
      (decayingSpaces g ho hA hB).Realises
        (fun u t => restrictPair (linearizedOperator g π L C u t))
        (S.line.sliceDeriv h.isConnection hb hK 0) := by
  have h1 := (isTrajectory_of_isFlowLine g ho hA hB hS hα hβ hC).isInstanton
  have hp := isPathBetween_of_isFlowLine hC
  obtain ⟨b, hb⟩ := hp.exists_orderSize_le g ho hA hB hα hβ 0
  exact ⟨h1, ⟨b, fun p => (norm_pathForm _ _).trans_le (enorm_le_coe.1 (hb p))⟩,
    hp.realises g ho hA hB hS hα hβ hnα hnβ h1.isConnection _ hK (fun _ => rfl) fun _ => rfl⟩

/-- Gradient lines of small index are instantons of small index. -/
theorem mem_smallInstantons_of_isFlowLine [ConnectedSpace M] (hS' : S.IsRegular) {d k : ℤ}
    (hi : HasIndex g π L C d) (hd : d ≤ k) :
    pathForm (fun t => toForm (I := I) g ho hA (C t - B)) ∈ S.smallInstantons hK k := by
  obtain ⟨h1, hb, h3⟩ := exists_realises_of_isFlowLine hS hK hα hβ hnα hnβ hC
  have h4 := h1.isFredholm_sliceDeriv hS' hb hK
  exact ⟨h1, hb, hasIndex_unique_of_isConnection g π L hC.1 hi (hasIndex_of_realises h3 h4) ▸ hd⟩

/-- **Gradient lines up to an index are regular** if the solutions over the cylinder are so. -/
theorem regularUpTo_of_isRegularWith [ConnectedSpace M] (hS' : S.IsRegular) {k : ℤ}
    (h : ∀ A' ∈ S.smallInstantons hK k, S.IsRegularWith ∅ A') :
    RegularUpTo k (HasIndex g π L C) (IsRegular g π L C) := by
  intro d hd hi
  obtain ⟨h1, hb, h2⟩ := exists_realises_of_isFlowLine hS hK hα hβ hnα hnβ hC
  exact (isRegular_iff_surjective h2 (h1.isFredholm_sliceDeriv hS' hb hK)).2
    (h1.surjective_sliceDeriv hS' hb hK (h _
      (mem_smallInstantons_of_isFlowLine hS hK hα hβ hnα hnβ hC hS' hi hd)))

end FlowLine

end FurtherProofs.InstantonKnot.Official
