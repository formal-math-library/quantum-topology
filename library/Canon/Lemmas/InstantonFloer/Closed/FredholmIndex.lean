/-
The index of a trajectory is the Fredholm index of its linearised equation between Sobolev spaces.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.AuxiliaryPair
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Completion
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Dense
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Equation

/-!
# The Fredholm index of a trajectory

The index of a trajectory is defined by the kernel and the cokernel of its linearised equation on
smooth sections which decay exponentially.  Between irreducible non-degenerate critical points it is
the index of a Fredholm operator between Sobolev spaces.

## Main result

* `InstantonFloer.Closed.exists_isFredholm_hasIndexOne_iff`: **the Fredholm operator** and its
  index.
-/

open Module
open FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (WeakSpaces hasRates_mul)
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}
  {α β : Form M} {A : ℝ → Form M}

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

section Realised

variable {Q : WeakSpaces (sectionsSubmodule e) E F} {L : E →L[ℝ] F}

/-- The linearised equation is a linear map on decaying sections, and the index of a trajectory is
that of an operator which realises it. -/
private theorem exists_hasIndexOne_iff (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hL : L.IsFredholm) (hR : Q.Realises (linearizedOperator P π A) L) :
    ∃ f : sectionsSubmodule e →ₗ[ℝ] sectionsSubmodule e,
      (∀ u, (f u : PairPath M) = linearizedOperator P π A u) ∧
        (HasIndexOne P π A ↔ L.toLinearMap.index = 1) := by
  obtain ⟨K, B, hK, hD⟩ := exists_isZeroOrderPath_linearizedOperator (P := P) (π := π) h hα hβ
  have hlin := isLinearMap_linearizedOperator (P := P) (π := π) h.1
    (sectionsSubmodule_le_smoothPaths (e := e))
  have hmaps := hK.maps_sections hα hD
  obtain ⟨h1, h2, h3⟩ := hR.index_map_eq hL (f := restrictMap hlin hmaps) fun u => rfl
  refine ⟨restrictMap hlin hmaps, fun u => rfl, ?_⟩
  rw [hasIndexOne_iff coe_sectionsSubmodule hlin hmaps, h3]
  exact ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩

/-- A trajectory is regular if and only if an operator which realises its linearised equation is
onto. -/
private theorem isRegular_iff_of_realises (h : IsFlowLine P π α β A) {hα : IsConnection α}
    {hβ : IsConnection β} (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) (hL : L.IsFredholm)
    (hR : Q.Realises (linearizedOperator P π A) L) :
    IsRegular P π A ↔ Function.Surjective L := by
  have hS := coe_sectionsSubmodule (e := e)
  rw [← hR.surjective_iff hL]
  constructor
  · rintro hreg ⟨w, hw⟩
    obtain ⟨u, hu, hu'⟩ := exists_linearizedOperator_eq h hreg hinjα hinjβ w (hS.subset hw)
    exact ⟨⟨u, hS.superset hu⟩, hu'⟩
  · intro hs w hw
    obtain ⟨u, hu⟩ := hs ⟨w, hS.superset hw⟩
    exact ⟨u, hS.subset u.2, fun t => congrArg Prod.snd (congrFun hu t)⟩

end Realised

variable {J : compactSections e →ₗ[ℝ] E} {J' : compactSections e →ₗ[ℝ] F}

/-- The norm of class `L²` of a section with compact support. -/
private theorem norm_value_eq (hF : ∀ w, ‖J' w‖ ^ 2 = l2Sq e 0 0 w) (w : compactSections e) :
    ‖J' w‖ = ‖((isSquareSpace_sections e).weakSpaces contDiff_const).value
      (Submodule.inclusion compactSections_le w)‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have h1 : (fun t => Real.exp ((0 : ℝ → ℝ) t) • (w : PairPath M) t) = w := by
    simp
  rw [hF, norm_value_sq (hu := by exact h1.symm ▸ w.2.1)]
  exact congrArg (l2Sq e 0 0) h1.symm

/-- The norm of class `L²_1` is that of the graph. -/
private theorem exists_norm_graph_bounds (hα : IsConnection α) (hβ : IsConnection β)
    (h : IsFlowLine P π α β A) (hE : ∀ u, ‖J u‖ ^ 2 = sobolevSq e 0 0 u)
    (hF : ∀ w, ‖J' w‖ ^ 2 = l2Sq e 0 0 w)
    (hV : ∀ u ∈ compactSections e, linearizedOperator P π A u ∈ compactSections e) :
    ∃ C, 0 ≤ C ∧ ∀ u : compactSections e,
      ‖J u‖ ≤ C * (‖J' ⟨linearizedOperator P π A u, hV u u.2⟩‖ + ‖J' u‖) ∧
        ‖J' ⟨linearizedOperator P π A u, hV u u.2⟩‖ + ‖J' u‖ ≤ C * ‖J u‖ := by
  obtain ⟨K, B, hK, hD⟩ := exists_isZeroOrderPath_linearizedOperator (P := P) (π := π) h hα hβ
  obtain ⟨C, hC, hb⟩ := exists_weighted_graph_bounds hα (hasRates_mul 0) hK hD
  simp only [zero_mul, Real.exp_zero, one_smul] at hb
  refine ⟨√C + 1, by positivity, fun u => ?_⟩
  obtain ⟨h1, h2⟩ := hb u ⟨⟨u.2.1.1, u.2.1.2.1⟩, u.2.1.2.2.1⟩ u.2.1 (hV u u.2).1
  have h3 := l2Sq_le_sobolevSq (isBddPairPath_of_mem u.2.1)
  rw [← hE, ← hF u, ← hF ⟨_, hV u u.2⟩] at h1
  rw [← hE, ← hF ⟨_, hV u u.2⟩] at h2
  rw [← hE, ← hF u] at h3
  have h4 : ‖J u‖ ≤ √C * (‖J' ⟨_, hV u u.2⟩‖ + ‖J' u‖) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hC]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
    nlinarith [mul_nonneg (norm_nonneg (J' ⟨_, hV u u.2⟩)) (norm_nonneg (J' u))]
  have h5 : ‖J' ⟨_, hV u u.2⟩‖ ≤ √C * ‖J u‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rwa [mul_pow, Real.sq_sqrt hC]
  have h6 := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
  constructor <;> nlinarith [norm_nonneg (J' ⟨_, hV u u.2⟩), norm_nonneg (J' u)]

/-- **The index of a trajectory is the Fredholm index of its linearised equation.**  Let `α` and `β`
be irreducible non-degenerate critical points.  Let `E` and `F` be the completions of the smooth
sections with compact support in the norms of class `L²_1` and `L²`, which exist by
`InstantonFloer.Closed.exists_sobolevSpaces`.  Along a trajectory from `α` to `β` the linearised
operator extends to a Fredholm operator from `E` to `F`.  The trajectory has index one if and only
if this operator has index one, and it is regular if and only if this operator is onto. -/
theorem exists_isFredholm_hasIndexOne_iff [CompleteSpace E] [CompleteSpace F]
    (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π) (hα' : IsIrreducible e α)
    (hβ' : IsIrreducible e β) (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β)
    (h : IsFlowLine P π α β A) (hJ : DenseRange J) (hJ' : DenseRange J')
    (hE : ∀ u, ‖J u‖ ^ 2 = sobolevSq e 0 0 u) (hF : ∀ w, ‖J' w‖ ^ 2 = l2Sq e 0 0 w) :
    ∃ T : E →L[ℝ] F, T.IsFredholm ∧
      (∀ u w : compactSections e, linearizedOperator P π A u = w → T (J u) = J' w) ∧
        (HasIndexOne P π A ↔ T.toLinearMap.index = 1) ∧
          (IsRegular P π A ↔ Function.Surjective T) := by
  have hinjα := injective_hessianEnd_of_isNondegenerate hα.1 hα' hαn
  have hinjβ := injective_hessianEnd_of_isNondegenerate hβ.1 hβ' hβn
  have h1 := exists_realises_linearizedOperator h hinjα hinjβ
  obtain ⟨L, hL, hR⟩ := h1
  obtain ⟨f, hf, h1⟩ := exists_hasIndexOne_iff h hα.1 hβ.1 hL hR
  have hV (u) (hu : u ∈ compactSections e) : linearizedOperator P π A u ∈ compactSections e :=
    linearizedOperator_mem_compactSections h hα.1 hβ.1 ⟨u, hu⟩
  obtain ⟨T, hT, h3, h4, h5⟩ := hR.exists_isFredholm_completion hL hf compactSections_le hV
    (dense_compactSections _ _ _) (denseRange_compactSections _ _ _) hJ hJ' (norm_value_eq hF)
      (exists_norm_graph_bounds hα.1 hβ.1 h hE hF hV)
  exact ⟨T, hT, h3, by rw [h1, h4], by rw [isRegular_iff_of_realises h hinjα hinjβ hL hR, h5]⟩

end InstantonFloer.Closed
