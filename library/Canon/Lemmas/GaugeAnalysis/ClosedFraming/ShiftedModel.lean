/-
The shifted Hessians as regular operators on the smooth pairs.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HessianContinuity
import Canon.Lemmas.SpectralFlow.RegularFamily

/-!
# The shifted Hessians as regular operators

The operator `L_A - δ` on smooth pairs is a regular operator of the inner product space of the
fields, and the eigenspaces of the partially defined operator of the definition are the images of
its eigenspaces.

## Main definitions

* `FarTopology.InstantonClosed.shiftedEnd`: the operator on the fields.

## Main results

* `FarTopology.InstantonClosed.regularOperator_shiftedEnd`: it is regular.
* `FarTopology.InstantonClosed.eigenspace_shiftedHessian`: the eigenspaces.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- A regular operator less a multiple of the identity is regular. -/
theorem regularOperator_sub_smul_id {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} (hT : SpectralFlow.RegularOperator T) (c : ℝ) :
    SpectralFlow.RegularOperator (T - c • LinearMap.id : End ℝ S) where
  isSymmetric := hT.isSymmetric.sub
    ((LinearMap.IsSymmetric.id (𝕜 := ℝ)).smul (c := c) (RCLike.conj_to_real))
  exists_cauchySeq_subseq C u hu hTu :=
    hT.exists_cauchySeq_subseq ((1 + |c|) * C) u
      (fun n => (hu n).trans (le_mul_of_one_le_left ((norm_nonneg _).trans (hu n))
        (le_add_of_nonneg_right (abs_nonneg c))))
      fun n => by
        rw [show T (u n) = (T - c • LinearMap.id : End ℝ S) (u n) + c • u n by simp, one_add_mul]
        exact (norm_add_le _ _).trans (add_le_add (hTu n) (by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hu n) (abs_nonneg c)))
  exists_tendsto μ u hu hw := hT.exists_tendsto (μ + c) u hu fun v => by
    simpa [add_smul, sub_sub, add_comm] using hw v

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element) {A : Form M} (δ : ℝ)

/-- The operator `L_A - δ` on the fields. -/
def shiftedEnd (hA : IsConnection A) : End ℝ (PairFields e) :=
  hessianEnd P π hA - δ • LinearMap.id

/-- The shifted Hessian is regular. -/
theorem regularOperator_shiftedEnd [T2Space M] (hA : IsConnection A) :
    SpectralFlow.RegularOperator (shiftedEnd P π δ hA) :=
  regularOperator_sub_smul_id (solvableOperator_hessianEnd P π hA).toRegularOperator δ

/-- The shifted Hessian on the fields is the shifted Hessian. -/
theorem toPair_shiftedEnd (hA : IsConnection A) (v : PairFields e) :
    toPair (shiftedEnd P π δ hA v) = hessian P π A (toPair v) - δ • toPair v := by
  simp [shiftedEnd, toPair_hessianEnd]

/-- **The eigenspaces of the shifted Hessian** are those of the operator on the fields. -/
theorem eigenspace_shiftedHessian (hA : IsConnection A) (μ : ℝ) :
    SpectralFlow.eigenspace (shiftedHessian P π δ A) μ =
      (SpectralFlow.eigenspace ((shiftedEnd P π δ hA).toPMap ⊤) μ).map toPair := by
  set φ : PairFields e →ₗ[ℝ] Pair M × Pair M :=
    toPair.prod (toPair ∘ₗ shiftedEnd P π δ hA)
  have hgraph : Submodule.span ℝ
      {p : Pair M × Pair M | IsSmoothPair p.1 ∧ p.2 = hessian P π A p.1 - δ • p.1} =
      LinearMap.range φ := by
    refine le_antisymm (Submodule.span_le.2 fun p hp => ?_) ?_
    · refine ⟨ofPair e p.1 hp.1, Prod.ext (toPair_ofPair _ _) ?_⟩
      simp [φ, toPair_shiftedEnd, toPair_ofPair, hp.2]
    · rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨isSmoothPair_toPair v, toPair_shiftedEnd P π δ hA v⟩
  have hfun : ∀ x ∈ LinearMap.range φ, x.1 = 0 → x.2 = 0 := by
    rintro _ ⟨v, rfl⟩ h
    obtain rfl : v = 0 := toPair_injective (by simpa [φ] using h)
    simp [φ]
  rw [shiftedHessian, hgraph]
  ext x
  simp only [Submodule.mem_map, SpectralFlow.mem_eigenspace_toPMap_iff]
  constructor
  · intro hx
    simp only [SpectralFlow.eigenspace, Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, Submodule.subtype_apply, sub_eq_zero] at hx
    obtain ⟨⟨y, hy⟩, he, rfl⟩ := hx
    obtain ⟨v, hv⟩ := Submodule.mem_graph_toLinearPMap hfun ⟨y, hy⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    refine ⟨v, toPair_injective ?_, h1⟩
    replace h1 : toPair v = y := h1
    rw [map_smul, h1]
    exact h2.trans he
  · rintro ⟨v, hv, rfl⟩
    have hmem : toPair v ∈ (LinearMap.range φ).map (LinearMap.fst ℝ _ _) :=
      ⟨φ v, LinearMap.mem_range_self φ v, rfl⟩
    refine ⟨⟨toPair v, hmem⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    refine ((Submodule.existsUnique_from_graph @hfun hmem).unique
      (Submodule.mem_graph_toLinearPMap hfun ⟨toPair v, hmem⟩) ⟨v, ?_⟩)
    simp [φ, hv]

end FarTopology.InstantonClosed
