/-
The index of a trajectory is the Fredholm index of its linearised equation on Sobolev completions.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Completions

/-!
# The index of a trajectory and Sobolev completions

The index of a trajectory between non-degenerate critical points of the perturbed Chern-Simons
functional on a closed bifold is counted on smooth sections which decay.  It is the Fredholm index
of the same equation as an operator from the sections of class `L²_1` to those of class `L²`, and
the trajectory is regular if this operator is onto.

## Main result

* `InstantonWeb.exists_isFredholm_hasIndex_iff`: the Fredholm index.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory GaugeAnalysis
open InstantonFloer.Admissible
open FurtherProofs.InstantonKnot.Official (testSubmodule testSections_subset_cylinderSections)
open FurtherProofs.Orbifold.Official (IsTestCompletion)

noncomputable section

namespace InstantonWeb

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {s : Finset A.Index} {K : A.Index → Set (Coord 3)}

/-- The smooth sections with compact support are those which decay and vanish for large times. -/
private theorem mem_testSubmodule_iff {u : ℝ → FramePair A} :
    u ∈ testSubmodule P ↔ u ∈ cylinderSections P ∧ HasCompactSupport u := by
  refine ⟨fun h => ⟨testSections_subset_cylinderSections h, ?_⟩, fun h => ⟨h.1.1, fun i =>
    (h.1.2.1 i).1.prodMk (contDiffOn_pi.2 (h.1.2.1 i).2), ?_⟩⟩
  · obtain ⟨R, hR⟩ := h.2.2
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun t ht => hR t ?_
    rwa [mem_Icc, ← abs_le, not_le] at ht
  · obtain ⟨R, hR⟩ := h.2.isCompact.isBounded.subset_closedBall 0
    refine ⟨R, fun t ht => image_eq_zero_of_notMem_tsupport fun h' => ?_⟩
    have h1 := hR h'
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
    exact absurd h1 ht.not_ge

/-- The square of a sum and the sum of the squares. -/
private theorem sq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow s f (p := 2) (by norm_num)
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
  simpa only [ENNReal.rpow_two] using h

/-- The norm of class `L²_k` over a cover gives a completion. -/
private theorem isTestCompletion_of_enorm_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (hK : (s, K) ∈ compactCovers A) {J : testSubmodule P →ₗ[ℝ] E}
    (hJ : DenseRange J) (hE : ∀ u, ‖J u‖ₑ = ∑ i ∈ s, ∑ j ∈ Finset.range (k + 1),
      eLpNorm (iteratedFDeriv ℝ j (valueAt u.1 i)) 2 (volume.restrict (univ ×ˢ K i))) :
    IsTestCompletion k J := by
  have h (u : testSubmodule P) : totalNormSq (s, K) 0 k u.1 = ∑ x ∈ s ×ˢ Finset.range (k + 1),
      eLpNorm (iteratedFDeriv ℝ x.2 (valueAt u.1 x.1)) 2 (volume.restrict (univ ×ˢ K x.1)) ^ 2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume.restrict ((univ : Set ℝ) ×ˢ K i))
      (f := iteratedFDeriv ℝ j (valueAt u.1 i)) (p := 2) two_ne_zero
    simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h1
    simp only [h1, zero_mul, Real.exp_zero, one_smul]
  refine ⟨hJ, (s, K), hK, (s ×ˢ Finset.range (k + 1)).card + 1, by finiteness, fun u => ?_⟩
  rw [hE, h, ← Finset.sum_product']
  exact ⟨(sq_sum_le _ _).trans (mul_le_mul_left le_self_add _),
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le).trans
      (le_mul_of_one_le_left' le_add_self)⟩

/-- **The index of a trajectory is the Fredholm index of its linearised equation between Sobolev
completions.**  Let `X` be the space of smooth sections with compact support over the cylinder on a
closed bifold, and `E k` its completion in the norm of `L²_k`, taken over a finite cover by compact
parts `K i` of charts.  Along a trajectory between non-degenerate critical points the operator
`d/dt + D_B` extends from `X` to a Fredholm operator `T` from `E 1` to `E 0`.  The index of the
trajectory is that of `T`, and the trajectory is regular exactly if `T` is onto. -/
theorem exists_isFredholm_hasIndex_iff [IsManifold I ∞ M] [BoundarylessManifold I M]
    [CompactSpace M] [T2Space M] (hA : A.IsOriented) {g : BifoldMetric A} {π : Perturbation A U w}
    {L : SpinLift P (U \ (S ∪ w))} {α β : FrameOneForm A} (hα : α ∈ criticalForms g π L)
    (hβ : β ∈ criticalForms g π L) (hα' : IsNondegenerate g π L α) (hβ' : IsNondegenerate g π L β)
    {B : ℝ → FrameOneForm A} (hB : IsFlowLine g π L α β B) {X : Submodule ℝ (ℝ → FramePair A)}
    (hX : ∀ u, u ∈ X ↔ u ∈ cylinderSections P ∧ HasCompactSupport u)
    (hK : ∀ i ∈ s, IsCompact (K i) ∧ K i ⊆ A.domain i) (hs : ⋃ i ∈ s, A.chart i '' K i = univ)
    {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℝ (E k)]
    [∀ k, CompleteSpace (E k)] {J : ∀ k, X →ₗ[ℝ] E k} (hJ : ∀ k, DenseRange (J k))
    (hE : ∀ k (u : X), ‖J k u‖ₑ = ∑ i ∈ s, ∑ j ∈ Finset.range (k + 1),
      eLpNorm (iteratedFDeriv ℝ j fun p : ℝ × Coord 3 => ((u.1 p.1).1 i p.2, (u.1 p.1).2 i p.2)) 2
        (volume.restrict (univ ×ˢ K i))) :
    ∃ T : E 1 →L[ℝ] E 0, T.IsFredholm ∧
      (∀ u : X, ∃ v : X, AgreeOnCharts (linearizedOperator g π L B u) v ∧ T (J 1 u) = J 0 v) ∧
        (∀ d, HasIndex g π L B d ↔ T.toLinearMap.index = d) ∧
          (IsRegular g π L B ↔ Function.Surjective T) := by
  obtain rfl : X = testSubmodule P := Submodule.ext fun u => (hX u).trans mem_testSubmodule_iff.symm
  have h (k : ℕ) : IsTestCompletion k (J k) := isTestCompletion_of_enorm_eq
    ⟨hK, fun p => by simpa using hs.ge (mem_univ p)⟩ (hJ k) (hE k)
  obtain ⟨T, hT, h1, h2, h3⟩ :=
    exists_isFredholm_completion hA g π hα.1 hβ.1 hα' hβ' hB (h 1) (h 0)
  exact ⟨T, hT, h3, fun d => ⟨hasIndex_unique_of_isConnection g π L hB.1 h1, fun e => e ▸ h1⟩, h2⟩

end InstantonWeb
