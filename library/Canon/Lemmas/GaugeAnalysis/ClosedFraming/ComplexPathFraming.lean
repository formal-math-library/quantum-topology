/-
The complex linear operator along a path of connections has a complex framing.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.OrientationFredholm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathOperatorTerm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathTerms
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.ComplexFraming

/-!
# Complex framings along paths of connections

Along a path of connections whose Hessians converge exponentially to those of two connections, the
complex linear operator `d/dt - C L + I`, `C L` the complex linear part of the Hessian, has ends
with gaps of weights beside zero, also where `C L` has a kernel.  So it is Fredholm on the
sections of the orientations, and as it commutes with the complex structure it has a complex
framing: the second border of an auxiliary pair.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isComplexFraming_pathOperator`: the framing.
-/

open Set Module UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The complex structure commutes with the derivative in time. -/
theorem timeDeriv_pairI (u : PairPath M) (t : ℝ) :
    timeDeriv (fun t => pairI (u t)) t = pairI (timeDeriv u t) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact deriv.fun_neg
  · fin_cases a
    exacts [rfl, rfl, deriv.fun_neg]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element) {A₀ : Form M} (hA₀ : IsConnection A₀) {A : ℝ → Form M}
  (hA : ∀ t, IsConnection (A t))

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The complex structure keeps the smooth paths. -/
theorem pairI_mem_smoothPaths {u : PairPath M} (hu : u ∈ smoothPaths M) :
    (fun t => pairI (u t)) ∈ smoothPaths M := by
  refine ⟨⟨(hu.1.2 0).neg, fun a => ?_⟩, fun t x => ⟨?_, fun a => ?_⟩⟩
  · fin_cases a
    exacts [hu.1.1, hu.1.2 2, (hu.1.2 1).neg]
  · simp [pairI, (hu.2 t x).2 0]
  · fin_cases a <;> simp [pairI, (hu.2 t x).1, (hu.2 t x).2 1, (hu.2 t x).2 2]

include hA₀ in
/-- The complex structure keeps the sections of the orientations. -/
theorem pairI_mem_orientationSubmodule [ConnectedSpace M] {u : PairPath M}
    (hu : u ∈ orientationSubmodule e) : (fun t => pairI (u t)) ∈ orientationSubmodule e := by
  rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff] at hu ⊢
  obtain ⟨r, hr, h⟩ := hu
  obtain ⟨_, hJ⟩ := (isJetBounded_pairIEnd (e := e)).exists_isZeroOrderPath hA₀
  refine ⟨r, hr, fun η hη => ?_⟩
  have h' := isBddPairPath_toPair hA₀
    (hJ.isBddFieldPath hA₀ ((h η hη).isBddFieldPath_fieldPath hA₀))
  simpa only [toPair_pairIEnd, IsBddPairPath.toPair_fieldPath, pairI_smul] using h'

omit [T2Space M] in
include hA in
/-- The complex linear operator commutes with the complex structure. -/
theorem pathOperator_pairI {u : PairPath M} (hu : u ∈ smoothPaths M) :
    pathOperator (fun t => hessian P π (A t)) (fun _ => 1) (fun t => pairI (u t)) =
      fun t => pairI (pathOperator (fun t => hessian P π (A t)) (fun _ => 1) u t) := funext fun t => by
  have h : toPair (smoothField e ⟨u, hu⟩ t) = u t := toPair_smoothField _ t
  rw [pathOperator, pathOperator, timeDeriv_pairI, pairI_add, ← h, ← toPair_pairIEnd,
    deformedOperator_toPair P π (hA t), deformedOperator_toPair P π (hA t), ← toPair_pairIEnd]
  generalize smoothField e ⟨u, hu⟩ t = v
  refine congrArg (fun z => pairI (timeDeriv u t) + toPair z) ?_
  rw [complexPart_comm (T := hessianEnd P π (hA t)) (pairIEnd_pairIEnd (e := e))]
  simp only [one_smul, map_add, map_sub, map_neg]
  abel

variable {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β) {κ C : ℝ}

/-- **The second border of an auxiliary pair.**  The complex linear operator along a path of
connections whose Hessians converge exponentially has a complex framing on the sections of the
orientations. -/
theorem exists_isComplexFraming_pathOperator [ConnectedSpace M]
    (hdiff : ∃ B, IsZeroOrderPath hA₀ (fun t => hessianEnd P π (hA t) - hessianEnd P π hA₀) B)
    (hκ : 0 < κ)
    (hp : ∀ t, 0 ≤ t → ∀ u : PairFields e,
      ‖hessianEnd P π (hA t) u - hessianEnd P π hβ u‖ ≤ C * Real.exp (-κ * t) * ‖u‖)
    (hm : ∀ t, t ≤ 0 → ∀ u : PairFields e,
      ‖hessianEnd P π (hA t) u - hessianEnd P π hα u‖ ≤ C * Real.exp (κ * t) * ‖u‖) :
    ∃ c : Border (PairPath M) (PairPath M),
      c.IsComplexFraming (pathOperator (fun t => hessian P π (A t)) fun _ => 1)
        (fun u t => pairI (u t)) (fun u t => pairI (u t)) (orientationSections e)
        (orientationSections e) (evalForms M) := by
  set J := pairIEnd e
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_deformed P π hA hdiff (s := fun _ => (1 : ℝ))
    (isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) fun _ _ => rfl)
  have hD := pathOperator_eq_deformedTerm P π hA₀ hA fun _ => (1 : ℝ)
  obtain ⟨γp, hγp, hlp⟩ := exists_gap_eigenvalues
    (solvableOperator_complexPart_hessianEnd P π hβ).toRegularOperator
  obtain ⟨γm, hγm, hlm⟩ := exists_gap_eigenvalues
    (solvableOperator_complexPart_hessianEnd P π hα).toRegularOperator
  obtain ⟨Bp, -, -, hBp, hgapp⟩ := exists_isEndGap_complexEnd P π hβ hA₀
  obtain ⟨Bm, -, -, hBm, hgapm⟩ := exists_isEndGap_complexEnd P π hα hA₀
  have hconv : ∀ t (γ : Form M) (hγ : IsConnection γ) (B₀ : Completion (PairFields e) →L[ℝ] _),
      (∀ u : PairFields e, B₀ u = ((extendedHessianEnd hA₀ u -
        complexPart J (hessianEnd P π hγ) u + J u : PairFields e) : Completion (PairFields e))) →
      ∀ R, 0 ≤ R → (∀ u : PairFields e,
        ‖hessianEnd P π (hA t) u - hessianEnd P π hγ u‖ ≤ R * ‖u‖) → ‖B t - B₀‖ ≤ R := by
    intro t γ hγ B₀ hB₀ R hR h
    refine norm_le_of_forall_coe hR fun u => ?_
    rw [sub_apply, hB.apply_coe, hB₀, ← Completion.coe_sub, Completion.norm_coe]
    refine (le_of_eq ?_).trans (norm_deformedTerm_sub_le P π (hA := hA₀) (hA t) hγ
      (right_mem_Icc.2 zero_le_one) h u)
    congr 2
    simp only [deformedTerm, LinearMap.add_apply, LinearMap.sub_apply, one_smul, J]
    module
  have hU := orientationSubmodule_le_smoothPaths (e := e)
  obtain ⟨hmaps, hker, hcok⟩ := hB.exists_finite_orientation (C := |C|) hD hκ
    (fun t ht => hconv t β hβ Bp hBp _ (by positivity) fun u => (hp t ht u).trans (by
      gcongr; exact le_abs_self C))
    (fun t ht => hconv t α hα Bm hBm _ (by positivity) fun u => (hm t ht u).trans (by
      gcongr; exact le_abs_self C))
    (hgapp γp γp hγp fun ν u h h0 => by
      rw [show -ν - γp = -(ν + γp) by ring, abs_neg]
      exact (hlp ν u h h0).2)
    (hgapm γm γm hγm fun ν u h h0 => by
      rw [show -ν - γm = -(ν + γm) by ring, abs_neg]
      exact (hlm ν u h h0).2)
  have hlin : IsLinearMap ℝ fun u : orientationSubmodule e => fun t => pairI ((u : PairPath M) t) :=
    ⟨fun u v => funext fun t => pairI_add _ _, fun c u => funext fun t => pairI_smul c _⟩
  have hJJ : ∀ u ∈ orientationSubmodule e, (fun t => pairI (pairI (u t))) = -u :=
    fun u hu => funext fun t => by
      have h := toPair_smoothField (e := e) (⟨u, hU hu⟩ : smoothPaths M) t
      simp only at h
      simp only [Pi.neg_apply]
      rw [← h, ← toPair_pairIEnd, ← toPair_pairIEnd, pairIEnd_pairIEnd, map_neg]
  have hcomm : ∀ u ∈ orientationSubmodule e,
      pathOperator (fun t => hessian P π (A t)) (fun _ => 1) (fun t => pairI (u t)) =
        fun t => pairI (pathOperator (fun t => hessian P π (A t)) (fun _ => 1) u t) :=
    fun u hu => pathOperator_pairI P π hA (hU hu)
  obtain ⟨c, hc⟩ := exists_isComplexFraming
    (JT := fun u t => pairI (u t)) (J := fun u t => pairI (u t))
    (isLinearMap_pathOperator hA _ orientationSubmodule_le_smoothPaths) hmaps hker hcok
    hlin (fun u hu => pairI_mem_orientationSubmodule hA₀ hu) hJJ
    hlin (fun u hu => pairI_mem_orientationSubmodule hA₀ hu) hJJ hcomm
    (fun q hq => isLinearMap_evalForms _ hq) (fun u _ hq => eq_zero_of_evalForms hq)
    fun q hq => neg_evalForms_pairI hq
  exact ⟨c, by rwa [coe_orientationSubmodule] at hc⟩

end FarTopology.InstantonClosed.Cylinder

end
