/-
Trajectories over bifolds with a contact form of length one.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.ContactIndex
import Canon.Lemmas.GaugeAnalysis.WebGradientPlane
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PositiveTerm

/-!
# The index of trajectories over bifolds with a contact form

Over a closed three-dimensional bifold with a contact form of length one the trajectories of the
Chern-Simons function between non-degenerate flat connections have even index.

## Main result

* `FurtherProofs.Orbifold.Official.even_of_hasIndex`
-/

open scoped Manifold ContDiff Topology Quaternion NNReal
open Filter Module MeasureTheory InstantonWeb GaugeAnalysis
open FurtherProofs.InstantonKnot (hessianSymbol isDirac_neg pathForm)
open FurtherProofs.InstantonKnot.QuaternionBundle (hessianSymbol_mem)

noncomputable section

namespace FurtherProofs.Orbifold

section Trajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N] [T2Space N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [T2Space N] in
/-- The Hessian without a perturbation. -/
private theorem hessian_zero {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) :
    (0 : SliceTerm F).hessian hA = F.hessian hA.1 := by
  have h : (0 : SliceTerm F).hessianTerm hA = 0 := rfl
  rw [SliceTerm.hessian, h, add_zero]

set_option maxSynthPendingDepth 3 in
/-- **The index of the linearised equation along a trajectory** over an orbifold with a contact form
of length one is even. -/
theorem SliceTerm.IsTrajectory.even_index_sliceDeriv [SecondCountableTopology N] [Nonempty N]
    {v : N → PiLp 2 fun _ : Fin 3 => ℝ} {s : N → ℝ} (hT : IsContactForm T v s)
    (h : (0 : SliceTerm F).IsTrajectory X Y a) (hE : finrank ℝ E = 3)
    (hS : (0 : SliceTerm F).IsRegular) (ha : F.cylinder.IsConnection (pathForm a))
    (hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K) {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C) :
    Even ((0 : SliceTerm F).line.sliceDeriv ha hb hC 0).toLinearMap.index := by
  have h0 : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩
  obtain ⟨_, _, hd⟩ := QuaternionBundle.exists_isDirac_hessian h0.1
  have hp := h.isFlowLine.isConnectionPath
  have hX := (h.exists_orderSize_left_le hE).1
  have hY := (h.exists_orderSize_right_le hE).1
  obtain ⟨B, hB⟩ := (0 : SliceTerm F).exists_isOrderZero_hessian h0 hp
    (h.exists_orderSize_path_le hE) (isDirac_neg hd)
  obtain ⟨P, hP⟩ := (0 : SliceTerm F).exists_coe_hessian_sub hX.1 h0
  obtain ⟨P', hP'⟩ := (0 : SliceTerm F).exists_coe_hessian_sub hY.1 h0
  have hl := SliceTerm.tendsto_hessian_sub hp hX.1 hB.apply_coe hP (h.tendstoUniformly_ends hE).1
  have hl' := SliceTerm.tendsto_hessian_sub hp hY.1 hB.apply_coe hP' (h.tendstoUniformly_ends hE).2
  have hf {Z : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hZ : (0 : SliceTerm F).IsCritical Z) (i : Fin 3)
      (x : N) : F.curvature Z (i + 1) (i + 2) x = 0 := (add_zero _).symm.trans (hZ.2 i x)
  have h1 := hT.even_index_evolution (fun t => (hp.isConnection t).1) h0.1
    (fun t u => (hB.apply_coe t u).trans (by rw [hessian_zero])) hX.1.1 hY.1.1 (hf hX) (hf hY)
    (fun u hu => hS X hX u (by rwa [hessian_zero])) (fun u hu => hS Y hY u (by rwa [hessian_zero]))
    (fun u => (hP u).trans (by rw [hessian_zero])) (fun u => (hP' u).trans (by rw [hessian_zero]))
    hl hl'
  have h2 : (toPairs T).toContinuousLinearMap ∘L (0 : SliceTerm F).line.sliceDeriv ha hb hC 0 ∘L
      F.toPairJets.symm.toContinuousLinearMap = F.imaginaryPairs.evolution
        (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i)) B := by
    ext1 J
    refine (SliceTerm.toPairs_sliceDeriv hp ha (fun _ => rfl) (fun _ => rfl) hb hC hB.apply_coe
      (F.toPairJets.symm J)).trans ?_
    rw [F.toPairJets.apply_symm_apply]
  rw [← h2] at h1
  have h3 := FloerAnalysis.isFredholm_equiv_comp (h.isFredholm_sliceDeriv hE hS ha hb hC)
    F.toPairJets.symm (toPairs T)
  exact (congrArg Even h3.2).mp h1

end Trajectory

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [SecondCountableTopology M] {K : Set M} {A : BifoldAtlas 3 I M K} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {U w : Set M}
  {L : SpinLift P (U \ (K ∪ w))}

/-- **Trajectories have even index** over a bifold with a contact form of length one. -/
theorem even_of_hasIndex [Nonempty M] {v : Bifold A → PiLp 2 fun _ : Fin 3 => ℝ} {s : Bifold A → ℝ}
    (hT : IsContactForm (metricFrame g ho hA) v s)
    (hn : ∀ B' ∈ criticalForms g ([] : InstantonWeb.Perturbation A U w) L,
      IsNondegenerate g ([] : InstantonWeb.Perturbation A U w) L B')
    {α β : FrameOneForm A} {C : ℝ → FrameOneForm A} (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (h : InstantonWeb.IsFlowLine g ([] : InstantonWeb.Perturbation A U w) L α β C) {d : ℤ}
    (hd : HasIndex g ([] : InstantonWeb.Perturbation A U w) L C d) : Even d := by
  borelize M
  have : Nonempty (Bifold A) := ‹Nonempty M›
  have : SecondCountableTopology (Bifold A) := ‹SecondCountableTopology M›
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hS := isTermOf_nil g ho hA L hα
  have hS' := isRegular_of_forall_isNondegenerate g ho hA hα hS hn
  have ht := isTrajectory_of_isFlowLine g ho hA hα hS hα hβ h
  have ha := ht.isFlowLine.isConnectionPath.isConnection_pathForm
  have hb := ht.exists_norm_le hE
  obtain ⟨D, hD⟩ := (metricFrame g ho hA).exists_isSobolevPiece_cylinder
  have hC := (quaternionBundle g ho hA hα).cylinder.imaginaryForms.isEmbedded hD
  have hr := realises_of_isTrajectory g ho hA hα hS ht hS' ha hb hC
  have h1 : (fun t => α + ofForm g hA P (Official.toForm g hA (C t - α))) = C := funext fun t => by
    rw [ofForm_toForm g hA (isOneForm_sub (h.1 t) hα), add_sub_cancel]
  rw [h1] at hr
  rw [hasIndex_unique_of_isConnection g _ L h.1 hd
    (hasIndex_of_realises hr (ht.isFredholm_sliceDeriv hE hS' ha hb hC))]
  exact ht.even_index_sliceDeriv hT hE hS' ha hb hC

end Official

end FurtherProofs.Orbifold

end
