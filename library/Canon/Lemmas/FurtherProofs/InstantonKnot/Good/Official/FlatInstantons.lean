/-
The instantons over a flat manifold with a parallel frame are regular.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.OddEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.GoodInstantons

/-!
# Instantons over flat manifolds

Let a complete four-manifold of infinite volume be locally the product of a flat plane and a surface
whose curvature is not negative.  Then the linearised equation at an anti-self-dual connection is
onto: an element of its cokernel is parallel and square-integrable.  So all instantons over a flat
three-manifold with a parallel frame are regular, if there is no perturbation.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.eq_zero_of_volume_eq_top`: the cokernel
  is zero.
* `FurtherProofs.InstantonKnot.SliceTerm.IsInstanton.isRegularWith_of_isParallel`: instantons.
* `FurtherProofs.InstantonKnot.Official.isGoodUpTo_of_isParallel`: good perturbations.
-/

open scoped Manifold ContDiff Quaternion NNReal RealInnerProductSpace
open Set Manifold MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (IsTransverseCurve)
open FurtherProofs.PropertyP (FormSpace IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Cokernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace} {κ τ : M → ℝ}

/-- **The cokernel on a manifold of infinite volume** which is locally the product of a flat plane
and a surface of curvature `κ ≥ 0`. -/
theorem MetricFrame.HasPlaneFactor.eq_zero_of_volume_eq_top (hT : T.HasPlaneFactor κ)
    (hκ : ∀ x, 0 ≤ κ x) (hτ : IsExhaustion T.frame τ) (hv : T.volume univ = ⊤)
    (hA : F.IsSolution 0 A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {q : Lp (ImaginaryForm 4) 2 T.volume}
    (hq : ∀ J, ⟪q, F.deformationOperator hA.isConnection hb J⟫ = 0) : q = 0 := by
  obtain ⟨w, hw, -, hqw, h0⟩ :=
    QuaternionBundle.exists_isSmooth_of_inner_deformationOperator hA.isConnection hb hq
  have hw2 : MemLp w 2 T.volume :=
    (memLp_congr_ae hqw).1 (toForm.toContinuousLinearMap.comp_memLp' (Lp.memLp q))
  have h1 := MetricBundle.gradient_eq_zero_of_inner_divergence
    (F := (F.recentre hA.isConnection.1).values) hτ hw hw2 fun x => by
      rw [hT.divergence_gradient hA hw h0, real_inner_smul_right]
      refine mul_nonneg (hκ x) ?_
      simp only [PiLp.inner_apply, Fin.sum_univ_four, Matrix.cons_val, inner_zero_right, zero_add]
      exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  refine Lp.ext ?_
  filter_upwards [hqw, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h3 h4
  rw [h4]
  refine toForm.injective (h3.trans (Eq.trans ?_ (map_zero _).symm))
  have h5 (y : M) : ‖w y‖ = ‖w x‖ :=
    MetricBundle.norm_eq_of_deriv_eq_zero (F := (F.recentre hA.isConnection.1).values) isOpen_univ
      isPreconnected_univ (fun y _ => MetricBundle.IsSmooth.isDiffAt hw y)
      (fun y _ i => congrArg (fun a => a i) (congrFun h1 y)) (mem_univ y) (mem_univ x)
  have h6 := hw2.norm
  simp only [h5] at h6
  exact norm_eq_zero.1 (((memLp_const_iff two_ne_zero ENNReal.ofNat_ne_top).1 h6).resolve_right
    fun h => h.ne hv)

end Cokernel

section Instantons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A : ℝ × N → FormSpace}

/-- **Instantons without perturbation are regular** over a flat manifold with a parallel frame. -/
theorem SliceTerm.IsInstanton.isRegularWith_of_isParallel (hA : S.IsInstanton A)
    (hT : T.IsParallel) (hS : S.IsRegular) (h0 : ∀ B, F.IsConnection B → S.toFun B = 0)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C)
    (𝓢 : Set (SliceTerm F)) : S.IsRegularWith 𝓢 A := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  let : MeasurableSpace N := borel N
  let M : SliceDatum I := ⟨N, T, F, S⟩
  have hL (B : ℝ × N → FormSpace) (hB : F.cylinder.IsConnection B) : S.line.toFun B = 0 :=
    funext fun p => by
      rw [line_toFun, h0 _ (hB.isConnectionPath_timeSlice.isConnection p.1), Pi.zero_apply,
        map_zero, Pi.zero_apply]
  have hA' : F.cylinder.IsSolution 0 A := ⟨hA.isConnection, fun i p => by
    have h1 := hA.selfDualCurvature_add p.1 (mem_univ _) p.2 i
    rwa [h0 _ (hA.isConnection.isConnectionPath_timeSlice.isConnection p.1)] at h1⟩
  have hv : T.cylinder.volume univ = ⊤ := by
    rw [T.volume_cylinder, ← univ_prod_univ, Measure.prod_prod, Real.volume_univ]
    exact ENNReal.top_mul (isOpen_univ.measure_ne_zero _ univ_nonempty)
  have hF := hA.isFredholm_sliceDeriv hS hb hC
  refine isRegularWith_of_surjective hA.isConnection hb hC ?_ 𝓢
  rw [Perturbation.sliceDeriv_eq_deformationOperator hL hC hA.isConnection hb] at hF ⊢
  have := hF.isClosed_range.completeSpace_coe
  refine LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2
    fun q hq => ?_))
  exact hT.cylinder.hasPlaneFactor.eq_zero_of_volume_eq_top (fun _ => le_rfl)
    M.cylinder.isEndSystem.isExhaustion hv hA' hb fun J =>
      (real_inner_comm _ _).trans (hq _ ⟨J, rfl⟩)

end Instantons

namespace Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {g : BifoldMetric A} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {w : Set M}

variable (g ho hA) in
omit [T2Space M] in
/-- The empty perturbation has no gradient. -/
theorem isTermOf_nil {U : Set M} {P : BifoldBundle A} (L : SpinLift P (U \ (∅ ∪ w)))
    {B : FrameOneForm A} (hB : P.IsConnection B) :
    IsTermOf g ho hA ([] : InstantonWeb.Perturbation A U w) L hB
      (0 : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)) := fun B' _ => by
  have h : Official.toForm (I := 𝓡 3) g ho hA 0 = 0 := by
    simpa using toForm_add (I := 𝓡 3) g ho hA 0 0
  rw [FlatModel.gradient_nil_eq, h]
  rfl

variable [SecondCountableTopology M] [ConnectedSpace M]

/-- **The empty perturbation is good** over a flat manifold with a parallel frame, if all critical
connections are non-degenerate. -/
theorem isGoodUpTo_of_isParallel {θ : M → ℂ} (hw : IsTransverseCurve (𝓡 3) θ w)
    (hT : (frameCover (I := 𝓡 3) g ho hA).toMetricFrame.IsParallel) (c : MarkedConnection A univ w)
    (hn : ∀ α ∈ criticalForms g ([] : InstantonWeb.Perturbation A univ w) c.spin,
      IsNondegenerate g ([] : InstantonWeb.Perturbation A univ w) c.spin α) (k : ℤ) :
    IsGoodUpTo g ([] : InstantonWeb.Perturbation A univ w) k := by
  have hS := isTermOf_nil g ho hA c.spin c.isConnection
  have hr := (isRegular_iff g ho hA c.isConnection hS).2 hn
  obtain ⟨K, hK⟩ := (frameCover (I := 𝓡 3) g ho hA).toMetricFrame.exists_isSobolevPiece_cylinder
  have hC := (quaternionBundle (I := 𝓡 3) g ho hA
    c.isConnection).cylinder.imaginaryForms.isEmbedded hK
  refine (isGoodUpTo_iff hS hC hw).2 ⟨hr, fun A' hA' => ?_⟩
  obtain ⟨h, hb, -⟩ := hA'
  exact h.isRegularWith_of_isParallel hT hr (fun _ _ => rfl) hb hC ∅

end Official

end FurtherProofs.InstantonKnot
