import Canon.AlgebraicTopology.Spectrum.LEC
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compact families of linear isometries

In the colimit topology of an inner product space a compact set spans a finite-dimensional
subspace. So a compact family of linear isometries carries each finite-dimensional subspace into
one finite-dimensional subspace.

## Main results

* `FoundationalLemmas.finiteDimensional_span_of_isCompact`
* `FoundationalLemmas.continuous_linearIsometrySpace_apply`
* `FoundationalLemmas.finiteDimensional_iSup_map`
-/

universe u v

open Topology CoordinateFree

namespace FoundationalLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type v} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- The inclusion of a finite-dimensional subspace is continuous for the colimit topology. -/
theorem continuous_subspace_val (V : Submodule ℝ U) [FiniteDimensional ℝ V] :
    @Continuous V U _ (colimitTopology U) Subtype.val :=
  continuous_iSup_rng (i := ⟨V, inferInstance⟩) continuous_coinduced_rng

/-- A compact set of the colimit topology spans a finite-dimensional subspace. -/
theorem finiteDimensional_span_of_isCompact {K : Set U}
    (hK : @IsCompact U (colimitTopology U) K) : FiniteDimensional ℝ (Submodule.span ℝ K) := by
  obtain ⟨B, hBK, hspan, hli⟩ := exists_linearIndependent ℝ K
  have hclosed : ∀ A ⊆ B, IsClosed[colimitTopology U] A := fun A hA => by
    refine isClosed_iSup_iff.2 fun V => isClosed_coinduced.2 ?_
    have := V.2
    have hli' : LinearIndependent ℝ fun a : (Subtype.val : V.1 → U) ⁻¹' A => (a : V.1) :=
      .of_comp V.1.subtype (hli.comp
        (fun a : (Subtype.val : V.1 → U) ⁻¹' A => (⟨a.1.1, hA a.2⟩ : B)) fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun c : B => (c : U)) h)))
    have := hli'.finite
    exact (Set.toFinite _).isClosed
  let := colimitTopology U
  have hfin : B.Finite := (hK.of_isClosed_subset (hclosed B subset_rfl) hBK).finite
    (isDiscrete_iff_forall_mem_exists_isClosed.2 fun s hs => ⟨s, hclosed s hs,
      Set.inter_eq_left.2 hs⟩)
  rw [← hspan]
  exact FiniteDimensional.span_of_finite ℝ hfin

/-- On a finite-dimensional subspace the evaluation of linear isometries is continuous, for the
colimit topology in the target. -/
theorem continuous_linearIsometrySpace_apply (V : Submodule ℝ U) [FiniteDimensional ℝ V] :
    @Continuous _ U' _ (colimitTopology U')
      fun p : LinearIsometrySpace U U' × V => p.1 (p.2 : U) := by
  let := colimitTopology U'
  let i : @ContinuousMap V U _ (colimitTopology U) :=
    @ContinuousMap.mk V U _ (colimitTopology U) Subtype.val (continuous_subspace_val V)
  have h : Continuous fun g : LinearIsometrySpace U U' =>
      (@ContinuousMap.comp V U U' _ (colimitTopology U) _ g.toContinuousMap i) :=
    (@ContinuousMap.continuous_precomp V U U' _ (colimitTopology U) _ i).comp
      continuous_induced_dom
  exact continuous_eval.comp ((h.comp continuous_fst).prodMk continuous_snd)

/-- The identity from the colimit topology to the norm topology is continuous. -/
theorem continuous_id_colimitTopology : @Continuous U U (colimitTopology U) _ id :=
  continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 continuous_subtype_val

/-- On a finite-dimensional subspace the evaluation of linear isometries is continuous for the
norm. -/
theorem continuous_linearIsometrySpace_apply_norm (V : Submodule ℝ U) [FiniteDimensional ℝ V] :
    Continuous fun p : LinearIsometrySpace U U' × V => p.1 (p.2 : U) :=
  @Continuous.comp (LinearIsometrySpace U U' × V) U' U' _ (colimitTopology U') _
    (fun p => p.1 (p.2 : U)) id continuous_id_colimitTopology
    (continuous_linearIsometrySpace_apply V)

/-- A compact family of linear isometries carries a finite-dimensional subspace into one
finite-dimensional subspace. -/
theorem finiteDimensional_iSup_map {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (ξ : C(K, LinearIsometrySpace U U')) (V : Submodule ℝ U) [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ ↥(⨆ k, V.map (ξ k).toLinearIsometry.toLinearMap) := by
  let := colimitTopology U'
  let ball : Set V := Metric.closedBall 0 1
  have hball : IsCompact ball := isCompact_closedBall 0 1
  have hS : IsCompact ((fun p : K × V => (ξ p.1) (p.2 : U)) '' (Set.univ ×ˢ ball)) :=
    (isCompact_univ.prod hball).image ((continuous_linearIsometrySpace_apply V).comp
      ((ξ.continuous.comp continuous_fst).prodMk continuous_snd))
  have := finiteDimensional_span_of_isCompact hS
  refine Submodule.finiteDimensional_of_le (iSup_le fun k => ?_) (S₂ := Submodule.span ℝ
    ((fun p : K × V => (ξ p.1) (p.2 : U)) '' (Set.univ ×ˢ ball)))
  rintro _ ⟨x, hx, rfl⟩
  have hpos : (0 : ℝ) < ‖x‖ + 1 := by positivity
  have hv : (⟨(‖x‖ + 1)⁻¹ • x, V.smul_mem _ hx⟩ : V) ∈ ball := by
    rw [Metric.mem_closedBall, dist_zero_right, Submodule.coe_norm, norm_smul, norm_inv,
      Real.norm_of_nonneg hpos.le, inv_mul_le_one₀ hpos]
    linarith
  have : (‖x‖ + 1) • (ξ k) ((‖x‖ + 1)⁻¹ • x) = (ξ k) x := by
    rw [← map_smul, smul_inv_smul₀ hpos.ne']
  change (ξ k) x ∈ _
  rw [← this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, _), ⟨Set.mem_univ _, hv⟩, rfl⟩)

end FoundationalLemmas
