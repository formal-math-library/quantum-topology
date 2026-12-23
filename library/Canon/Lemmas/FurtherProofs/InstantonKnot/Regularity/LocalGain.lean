/-
Local regularity of solutions of systems of Dirac type on framed four-manifolds.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmallPotential
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Gain

/-!
# Local regularity in dimension four

On a framed four-manifold, of which neither completeness nor bounded geometry is assumed, a
solution `v` of class `L²_1` of a quadratic system `∑ k, γ k (e k v) + Z v + q v v = κ` of Dirac
type is as regular as `κ` allows, and weak solutions of the linearised system are as regular as `v`
and the right side allow.

## Main results

* `FurtherProofs.InstantonKnot.memLocFrameL2Sobolev_of_forall_exists_nhds`: Sobolev classes are
  local.
* `FurtherProofs.InstantonKnot.memLocFrameL2Sobolev_one_of_isWeakSolution`: the gain of the first
  derivative for linear systems.
* `FurtherProofs.InstantonKnot.memLocFrameL2Sobolev_succ_of_isLocalJet`: quadratic systems.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}

section Class

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Sobolev classes are local.** -/
theorem memLocFrameL2Sobolev_of_forall_exists_nhds {k : ℕ} {f : M → V}
    (h : ∀ p, ∃ U ∈ 𝓝 p, ∀ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ U → MemFrameL2Sobolev he k fun x => θ x • f x) :
    MemLocFrameL2Sobolev he k f := by
  intro θ hθ hθc
  choose U hU hf using h
  obtain ⟨t, -, ht⟩ := hθc.isCompact.elim_nhds_subcover (fun p => interior (U p))
    fun p _ => interior_mem_nhds.2 (hU p)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hθc.isCompact.isClosed
    (fun p : t => interior (U p)) (fun _ => isOpen_interior)
    (ht.trans (iUnion₂_subset fun p hp => subset_iUnion_of_subset ⟨p, hp⟩ Subset.rfl))
  refine (MemFrameL2Sobolev.sum Finset.univ fun (p : t) _ => hf p (fun x => ρ p x * θ x)
    ((ρ p).contMDiff.mul hθ) hθc.mul_left ((tsupport_mul_subset_left ..).trans
      ((hρ p).trans interior_subset))).congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [← Finset.sum_smul, ← Finset.sum_mul]
  by_cases hx : x ∈ tsupport θ
  · rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- Functions which are locally of class `L²_1` in dimension four are in `L⁴` on compact sets. -/
theorem memLp_four_restrict (hE : finrank ℝ E = 4) {v : M → V} (hv : MemLocFrameL2Sobolev he 1 v)
    {K : Set M} (hK : IsCompact K) : MemLp v 4 ((frameVolume e).restrict K) := by
  obtain ⟨θ, hθ, hθc, h1⟩ := exists_testCutoff e (I := I) hK
  refine ((memLp_four_of_memFrameL2Sobolev hE hθc.isCompact (hv θ hθ hθc) fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]).restrict K).ae_eq ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [(h1 x hx).1, one_smul]

end Class

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {Z : M → V →L[ℝ] W} {v : M → V}

/-- **The first derivative.**  Locally square integrable weak solutions of a linear system of Dirac
type, with a potential which is locally of class `L²_1`, are locally of class `L²_1`. -/
theorem memLocFrameL2Sobolev_one_of_isWeakSolution [DecidableEq ι] (hE : finrank ℝ E = 4)
    (hγ : IsDiracSymbol γ) (B : V →L[ℝ] V →L[ℝ] W) (hv : MemLocFrameL2Sobolev he 1 v)
    (f : M → V) (κ : M → W) (hf : MemLocFrameL2Sobolev he 0 f) (hκ : MemLocFrameL2Sobolev he 0 κ)
    (h : IsWeakSolution he γ f fun x => κ x - B (v x) (f x)) : MemLocFrameL2Sobolev he 1 f := by
  refine memLocFrameL2Sobolev_of_forall_exists_nhds fun p => ?_
  obtain ⟨U, hU, hreg⟩ := exists_nhds_memFrameL2Sobolev_one hE he hγ (b := fun x => B (v x))
    (fun K hK => B.comp_memLp' (memLp_four_restrict hE hv hK)) p
  refine ⟨U, hU, fun θ hθ hθc hθU => ?_⟩
  obtain ⟨k, hk, hk0, hk'⟩ := exists_isWeakSolution_smul hv.of_succ hf hκ h hθ hθc
  exact hreg _ k (hf θ hθ hθc).memLp hk (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hθU h), zero_smul])
    (fun x hx => hk0 x fun h => hx (hθU h)) hk'

/-- **Quadratic systems.**  A solution of class `L²_{k+1}` of `∑ k, γ k (e k v) + Z v + q v v = κ`
is locally of class `L²_{k+2}`, if `κ` is locally of class `L²_{k+1}`. -/
theorem memLocFrameL2Sobolev_succ_of_isLocalJet [DecidableEq ι] (hE : finrank ℝ E = 4)
    (hγ : IsDiracSymbol γ) (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z) (q : V →L[ℝ] V →L[ℝ] W)
    {v' : ι → M → V} (hv : IsLocalJet he v v') {κ : M → W}
    (heq : (fun x => ∑ k, γ k (v' k x)) =ᵐ[frameVolume e]
      fun x => κ x - (Z x (v x) + q (v x) (v x))) {k : ℕ}
    (hvk : MemLocFrameL2Sobolev he (k + 1) v) (hκ : MemLocFrameL2Sobolev he (k + 1) κ) :
    MemLocFrameL2Sobolev he (k + 2) v :=
  memLocFrameL2Sobolev_succ_of_quadratic hE hZ (memLocFrameL2Sobolev_one_of_isWeakSolution hE hγ
    (q + q.flip) (memLocFrameL2Sobolev_of_le hvk (by omega))) (fun _ _ => rfl) hv heq hvk hκ

end FurtherProofs.InstantonKnot
