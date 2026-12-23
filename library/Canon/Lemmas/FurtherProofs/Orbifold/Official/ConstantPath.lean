/-
The linearised flow equation at a constant path of connections over a marked bifold.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LineSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PositiveTerm

/-!
# Constant paths of connections

A non-degenerate critical connection of a perturbed Chern-Simons function is a trajectory which does
not depend on the time.  There the linearised flow equation has the form `d/dt + H` with an
invertible Hessian `H`.  So it is an isomorphism, and its index is zero.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.isInvertible_sliceDeriv_const`: the linearised equation.
* `FurtherProofs.Orbifold.Official.hasIndex_const`: its index.
* `FurtherProofs.Orbifold.Official.hasIndex_const_nil`: the index without a perturbation.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal BoundedContinuousFunction
open Set Filter MeasureTheory UniformSpace InstantonWeb GaugeAnalysis
open FarTopology.Excision (restrictToCharts)
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (IsHyperbolic hasSmoothCore_of_isDirac hessianMap_hessianMap
  hessianSymbol inner_hessianMap isDirac_neg isHyperbolic_of_isSymmetric norm_pathForm pathForm)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Bundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N] [T2Space N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F}

/-- **The linearised equation at a constant path** is an isomorphism if the connection is
non-degenerate. -/
theorem SliceTerm.isInvertible_sliceDeriv_const [SecondCountableTopology N] [Nonempty N]
    {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b)
    (hn : ∀ u, S.hessian hb u = 0 → u = 0) {A : ℝ × N → FormSpace} (hA : F.cylinder.IsConnection A)
    (hAb : ∀ p, A p = liftForm (b p.2)) {φ : ℝ → ℝ} {hφ : ContDiff ℝ ∞ φ}
    {hφ' : ∀ k, ∃ C, ∀ t, ‖iteratedDeriv k φ t‖ ≤ C} (hφ1 : ∀ t, φ t = 1)
    (hA' : ∃ K, ∀ p, ‖A p‖ ≤ K) {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C) :
    ((S.perturbation φ hφ hφ').sliceDeriv hA hA' hC 0).IsInvertible := by
  have h0 : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩
  obtain ⟨P, hP⟩ := S.exists_coe_hessian_sub hb h0
  obtain ⟨c, hc, h⟩ := SliceTerm.exists_isSliceOperator_hessian hb hn
  have h1 : IsHyperbolic F.isParallelSymbol_imaginaryPairs.operator P c := by
    refine isHyperbolic_of_isSymmetric hP
      ((S.isSymmetric_hessian hb).sub (QuaternionBundle.isSymmetric_hessian h0.1)) ?_
    rw [← QuaternionBundle.hessian_eq_operator h0.1, add_sub_cancel]
    exact h.toIsPathBounded
  have h2 := F.isParallelSymbol_imaginaryPairs.isInvertible_evolution
    (fun i p q => inner_hessianMap i p.1 q.1)
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1)) hc h1
  have h3 : (S.perturbation φ hφ hφ').sliceDeriv hA hA' hC 0 =
      (toPairs T).symm.toContinuousLinearMap ∘L F.imaginaryPairs.evolution (fun i =>
        (hessianSymbol ℍ[ℝ] i).restrict (InstantonKnot.QuaternionBundle.hessianSymbol_mem i))
          (.const ℝ P) ∘L F.toPairJets.toContinuousLinearMap := by
    ext1 J
    exact (toPairs T).injective ((SliceTerm.toPairs_sliceDeriv (a := fun _ => b) hb.path hA hAb hφ1
      hA' hC (fun _ => hP) J).trans ((toPairs T).apply_symm_apply _).symm)
  rw [h3]
  exact ContinuousLinearMap.IsInvertible.comp (ContinuousLinearMap.isInvertible_equiv
    (f := (toPairs T).symm)) (h2.comp (ContinuousLinearMap.isInvertible_equiv (f := F.toPairJets)))

end Bundle

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {K : Set M} {A : BifoldAtlas 3 I M K} {g : BifoldMetric A} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {P : BifoldBundle A} {U w : Set M} {B : FrameOneForm A}

/-- **The index of a constant path** at a non-degenerate connection is zero. -/
theorem hasIndex_const [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (K ∪ w))} {hB : P.IsConnection B}
    {S : SliceTerm (quaternionBundle g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    (hn : IsNondegenerate g π L B) : HasIndex g π L (fun _ => B) 0 := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology (Bifold A) := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : Nonempty (Bifold A) := ‹Nonempty M›
  let F := quaternionBundle g ho hA hB
  set b := toForm g hA (B - B)
  have hb : F.IsConnection b := isConnection_toForm g ho hA hB (isOneForm_sub hB hB)
  have h0 : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩
  have hn' (u) (hu : S.hessian hb u = 0) : u = 0 :=
    (isNondegenerate_iff g ho hA hB hS hB).1 hn u fun p =>
      congrArg Subtype.val (DFunLike.congr_fun hu p)
  obtain ⟨_, _, hd⟩ := QuaternionBundle.exists_isDirac_hessian h0.1
  have hd := isDirac_neg hd
  obtain ⟨Q, hQ⟩ := S.exists_isOrderZero_hessian h0 hb.path (fun m =>
    (hb.1.exists_orderSize_le_of_isCompact isCompact_univ m).imp fun D hD p =>
      (MetricBundle.orderSize_cylinder F.forms m hb.1 p).trans_le (hD _ trivial)) hd
  have hD := isPathOperator_linearizedOperator g ho hA hB hS hd (C := fun _ => B) hb.path
    fun _ => hB
  simp only [← sub_eq_add_neg] at hD
  obtain ⟨D, hD'⟩ := (metricFrame g ho hA).exists_isSobolevPiece_cylinder
  have hC := F.cylinder.imaginaryForms.isEmbedded hD'
  have ha : F.cylinder.IsConnection (pathForm fun _ => b) := hb.path.isConnection_pathForm
  obtain ⟨k, hk⟩ := (isCompact_range hb.1.continuous_norm).bddAbove
  have hA' : ∃ K, ∀ p, ‖pathForm (fun _ => b) p‖ ≤ K :=
    ⟨k, fun p => (norm_pathForm _ p).trans_le (hk ⟨p.2, rfl⟩)⟩
  have hl (l : Filter ℝ) : TendstoUniformly (fun _ => b) b l := fun _ hu =>
    .of_forall fun _ _ => refl_mem_uniformity hu
  have hr : (decayingSpaces g ho hA hB).Realises (fun u t => restrictToCharts
      (linearizedOperator g π L (fun _ => B) u t)) (S.line.sliceDeriv ha hA' hC 0) :=
    (isPathSpace_decayingSections g ho hA hB hd).realises_sliceDeriv (hasSmoothCore_of_isDirac hd)
      hb.path hQ hD hb hb (hl _) (hl _) hn' hn' ha (fun _ => rfl) (fun _ => rfl) hA' hC
  obtain ⟨e, he⟩ : (S.line.sliceDeriv ha hA' hC 0).IsInvertible :=
    S.isInvertible_sliceDeriv_const hb hn' ha (fun _ => rfl) (fun _ => rfl) hA' hC
  rw [← he] at hr
  have h1 := hasIndex_of_realises (π := π) (L := L) (C := fun _ => B) hr
    (FloerAnalysis.isFredholm_equiv e)
  rwa [show e.toContinuousLinearMap.toLinearMap.index = 0 from
    LinearEquiv.index_eq_zero (e := e.toLinearEquiv)] at h1

/-- **The index of a constant path** for the empty perturbation. -/
theorem hasIndex_const_nil (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {L : SpinLift P (U \ (K ∪ w))} (hB : P.IsConnection B)
    (hn : IsNondegenerate g ([] : InstantonWeb.Perturbation A U w) L B) :
    HasIndex g ([] : InstantonWeb.Perturbation A U w) L (fun _ => B) 0 := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  borelize M
  cases isEmpty_or_nonempty M
  · have : IsEmpty A.Index := ⟨fun i => IsEmpty.false (A.chart i 0)⟩
    have : Subsingleton (ℝ → FramePair A) :=
      inferInstanceAs (Subsingleton (ℝ → (A.Index → _) × (A.Index → _)))
    exact ⟨0, 0, Fin.elim0, Fin.elim0, by simp, linearIndependent_empty_type, fun j => j.elim0,
      fun u _ _ => Subsingleton.elim 0 u ▸ Submodule.zero_mem _, fun j => j.elim0, fun y hy =>
        ⟨0, ⟨y, hy, fun _ i => isEmptyElim i⟩, fun _ _ => Subsingleton.elim _ _⟩⟩
  · exact hasIndex_const (isTermOf_nil g ho hA L hB) hn

end Official

end FurtherProofs.Orbifold
