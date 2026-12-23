import Canon.Lemmas.Geometry.Manifold.SmoothingOperator
import Canon.Lemmas.Manifold.Integral.PreservesPullback
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Gauge.CheegerChernSimons.RelativeFundamentalChain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Geometry.Manifold.InteriorSmoothing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.DifferentialForm.FunctionWedge

/-!
# Integrals over closed manifolds as integrals over a smooth cycle

A closed oriented manifold of positive dimension is a smooth retract of an open set of a
Euclidean space, so it has a smooth fundamental cycle. Near each point this cycle differs from the
signed simplex of a chart by a smooth boundary and by simplices away from the point, and a
partition of unity turns the integral of a top form into its integral over the cycle.

## Main results

* `FurtherProofs.DInvariant.Manifold.exists_isFundamentalCycle_integral_eq`: in every positive
  dimension.
* `FurtherProofs.DInvariant.Manifold.exists_smoothCycle_integral_eq`. -/

open Module AlgebraicTopology Set SingularSubdivision FurtherProofs.DInvariant.SingularSubdivision

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

open FurtherProofs.DInvariant

variable {m : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M] [T2Space M]
  [CompactSpace M]

/-- **The integral of top forms is the integral over a smooth fundamental cycle.** -/
theorem exists_isFundamentalCycle_integral_eq [Nonempty M] [IsManifold (𝓡 (m + 1)) 1 M]
    (o : Manifold.Orientation (𝓡 (m + 1)) M) :
    ∃ z : SmoothSimplex (𝓡 (m + 1)) M (m + 1) →₀ ℤ, chainBoundary m z = 0 ∧
      IsFundamentalCycle o (toSingularChain (m + 1) z) ∧ ∀ η : (x : M) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ, IsSmoothForm (𝓡 (m + 1)) η →
        integral (𝓡 (m + 1)) o η = chainIntegral (𝓡 (m + 1)) η z := by
  classical
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨N₀, ι, V, r, hι, hV, hr, hmem, hrι⟩ := exists_smooth_retraction (n := m + 1) (M := M)
  obtain ⟨z, hzb, hz⟩ :=
    exists_isFundamentalCycle_toSingularChain hι hV hr hmem hrι o (n := m) (by simp)
  obtain ⟨-, -, hzl⟩ := isFundamentalCycle_iff.1 hz
  refine ⟨z, hzb, hz, fun η hη => ?_⟩
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ α : (y : M) → TangentSpace (𝓡 (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 (m + 1)) α → (∀ y ∉ N, α y = 0) →
        integral (𝓡 (m + 1)) o α = chainIntegral (𝓡 (m + 1)) α z := by
    intro x
    obtain ⟨σ, c, L', N, hL', hN, hNc, hNL, -, hL'i, -, hσb, hσl, hσint⟩ :=
      exists_smoothSimplex_integral_eq o hn.symm BoundarylessManifold.isInteriorPoint
        (W := univ) Filter.univ_mem
    refine ⟨N, hN, fun α hα hαN => ?_⟩
    set d := z - Finsupp.single σ c
    have hd : toSingularChain (m + 1) d = toSingularChain (m + 1) z - Finsupp.single σ.toSingular c := by
      rw [map_sub, toSingularChain_single]
    have hdb : singularChainBoundary M (m + 1) (toSingularChain (m + 1) d) ∈ singularChainsIn M L'ᶜ m := by
      rw [hd, map_sub, singularChainBoundary_toSingularChain, hzb, map_zero]
      exact Submodule.sub_mem _ (Submodule.zero_mem _) hσb
    obtain ⟨w, e, he, hw⟩ : HomologousRel L'ᶜ (toSingularChain (m + 1) d) 0 := by
      refine (isLocallyDetected_of_isInteriorPoint (I := 𝓡 (m + 1)) hn hL' hL'i).2 _ hdb fun y hy => ?_
      obtain ⟨w, u, hu, hw⟩ := (hσl y hy).homologousRel hn (hL'i y hy) (hzl y (hL'i y hy))
      refine ⟨-w, -u, Submodule.neg_mem _ hu, ?_⟩
      rw [hd, map_neg, hw]
      abel
    have hw' := congrArg (schainEquiv M (m + 1)) hw
    rw [schainEquiv_boundary, zero_sub, map_sub, map_neg, schainEquiv_toSingularChain] at hw'
    obtain ⟨v, u, hvu, hu⟩ := exists_eq_chainBoundary_add_of_retraction hι hV hr hmem hrι
      (L := N) (L' := L') hNc.isClosed hNL (c := d) (w := -schainEquiv M (m + 1 + 1) w)
      (e := -schainEquiv M (m + 1) e) (smallSupp_schainEquiv_iff.2 he).neg
      (by rw [map_neg, hw']; abel)
    have hd0 : chainIntegral (𝓡 (m + 1)) α d = 0 := by
      rw [hvu, map_add, chainIntegral_chainBoundary_eq_zero_of_closed hα
        (form_eq_zero_of_finrank_lt (by omega) _), zero_add]
      refine chainIntegral_eq_zero_of_forall_eq_zero fun τ hτ t => hαN _ ?_
      obtain ⟨_, rfl, hτN⟩ := hu _ (mem_support_toSChain hτ)
      exact hτN ⟨t, rfl⟩
    rw [map_sub, chainIntegral_single, sub_eq_zero] at hd0
    rw [hσint α hα.continuousInCharts hαN, hd0]
  choose N hN hNint using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => interior (N x))
    (fun _ => isOpen_interior) fun x _ =>
      mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hN x)⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 (m + 1)) isClosed_univ
    (fun x : t => interior (N x)) (fun _ => isOpen_interior) fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
  let p : t → (x : M) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ := fun i x => f i x • η x
  have hp : ∀ i, IsSmoothForm (𝓡 (m + 1)) (p i) := fun i => hη.fun_smul (f i).contMDiff
  have hpi : ∀ i, integral (𝓡 (m + 1)) o (p i) = chainIntegral (𝓡 (m + 1)) (p i) z := fun i => by
    refine hNint i _ (hp i) fun y hy => ?_
    have h0 : f i y = 0 := by
      by_contra h
      exact hy (interior_subset (hf i (subset_tsupport _ h)))
    simp [p, h0]
  have hsum : η = ∑ i, p i := by
    funext x
    rw [Finset.sum_apply]
    show η x = ∑ i, f i x • η x
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, f.sum_eq_one (mem_univ x), one_smul]
  have hzero : integral (𝓡 (m + 1)) o
      (0 : (y : M) → TangentSpace (𝓡 (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ) = 0 := by
    have h0 := (isSmoothForm_zero (I := 𝓡 (m + 1)) (M := M) (k := m + 1) (V := ℝ)).continuousInCharts
    have h := integral_add_of_continuousInCharts (𝓡 (m + 1)) o h0 h0 hn.symm
    rw [show (fun y => (0 : (y : M) → TangentSpace (𝓡 (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ) y +
      (0 : (y : M) → TangentSpace (𝓡 (m + 1)) y [⋀^Fin (m + 1)]→L[ℝ] ℝ) y) = 0 from
        funext fun _ => add_zero _] at h
    linarith
  have key : ∀ s : Finset t, IsSmoothForm (𝓡 (m + 1)) (∑ i ∈ s, p i) ∧
      integral (𝓡 (m + 1)) o (∑ i ∈ s, p i) = chainIntegral (𝓡 (m + 1)) (∑ i ∈ s, p i) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨isSmoothForm_zero, by
      rw [Finset.sum_empty, chainIntegral_zero, hzero]⟩
    | insert a s has ih =>
      rw [Finset.sum_insert has]
      refine ⟨(hp a).add ih.1, ?_⟩
      rw [chainIntegral_add (hp a) ih.1, ← hpi a, ← ih.2]
      exact integral_add_of_continuousInCharts (𝓡 (m + 1)) o (hp a).continuousInCharts
        ih.1.continuousInCharts hn.symm
  rw [hsum]
  exact (key Finset.univ).2

/-- **The integral of three-forms is the integral over a smooth cycle.** -/
theorem exists_smoothCycle_integral_eq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ z : SmoothSimplex (𝓡 3) M 3 →₀ ℤ, chainBoundary 2 z = 0 ∧
      ∀ η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) η →
        integral (𝓡 3) o η = chainIntegral (𝓡 3) η z := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, map_zero _, fun η _ => ?_⟩
    rw [map_zero, integral, dif_pos (finrank_euclideanSpace_fin (n := 3)).symm]
    exact finsum_eq_zero_of_forall_eq_zero fun c => isEmptyElim c
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨z, hz, -, h⟩ := exists_isFundamentalCycle_integral_eq (m := 2) o
  exact ⟨z, hz, h⟩

end FurtherProofs.DInvariant.Manifold
