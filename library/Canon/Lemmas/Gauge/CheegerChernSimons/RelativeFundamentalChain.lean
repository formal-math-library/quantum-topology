/-
A smooth relative fundamental chain computing integrals of forms supported off the boundary.
-/
import Canon.Lemmas.Geometry.Manifold.ChainIntegralZero
import Canon.Lemmas.Geometry.Manifold.ClosedFormBoundary
import Canon.Lemmas.Geometry.Manifold.InteriorSmoothing
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.Integral.AffineSimplexChart

/-!
# Smooth relative fundamental chains

For an open set `U` containing the boundary of a compact oriented three-manifold there is a
smooth singular chain in the interior with boundary in `U` that represents the orientation at
every point off `U`, and the integral of a three-form that vanishes on `U` is its integral over
this chain.  Near each point the chain differs from a signed affine simplex of a chart by a
smooth boundary and a chain away from the point, and three-forms integrate to zero over
boundaries.

## Main results

* `Manifold.exists_relativeFundamentalChain`.
-/

open Module AlgebraicTopology Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The boundary of a chain homologous relative to `S` to a chain with boundary in `S` lies in
`S`. -/
theorem boundary_mem_of_homologousRel {X : Type*} [TopologicalSpace X] {S : Set X} {k : ℕ}
    {c c' : singularChain X (k + 1)} (h : HomologousRel S c c')
    (hc : singularChainBoundary X (k + 1) c ∈ singularChainsIn X S k) :
    singularChainBoundary X (k + 1) c' ∈ singularChainsIn X S k := by
  obtain ⟨w, u, hu, hw⟩ := h
  have h := congrArg (SingularSubdivision.schainEquiv X (k + 1)) hw
  rw [SingularSubdivision.schainEquiv_boundary, map_sub, map_sub] at h
  refine SingularSubdivision.smallSupp_schainEquiv_iff.1 ?_
  have hc' := SingularSubdivision.smallSupp_schainEquiv_iff.2 hc
  rw [SingularSubdivision.schainEquiv_boundary] at hc' ⊢
  rw [show SingularSubdivision.schainEquiv X (k + 1) c' = SingularSubdivision.sbdry X (k + 1) (SingularSubdivision.schainEquiv X (k + 1 + 1) w) +
    SingularSubdivision.schainEquiv X (k + 1) c + SingularSubdivision.schainEquiv X (k + 1) u by rw [h]; abel, map_add, map_add,
    SingularSubdivision.sbdry_sbdry, zero_add]
  exact hc'.add (SingularSubdivision.smallSupp_schainEquiv_iff.2 hu).map_sbdry

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **Forms to chains.**  For an open set `U` containing the boundary of a compact oriented
three-manifold there is a smooth three-chain in the interior, with boundary in `U`, that
represents the orientation at every point off `U` and computes the integral of every smooth
three-form vanishing on `U`. -/
theorem exists_relativeFundamentalChain (o : Orientation (𝓡∂ 3) M) {U : Set M} (hU : IsOpen U)
    (hbU : (𝓡∂ 3).boundary M ⊆ U) :
    ∃ z : SmoothSimplex (𝓡∂ 3) M 3 →₀ ℤ,
      (∀ σ ∈ z.support, ∀ t, (𝓡∂ 3).IsInteriorPoint (σ.1 t)) ∧
      singularChainBoundary M 3 (toSingularChain 3 z) ∈ singularChainsIn M U 2 ∧
      (∀ x ∉ U, IsLocalCycleAt o (toSingularChain 3 z) x) ∧
      ∀ η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 3]→L[ℝ] ℝ, IsSmoothForm (𝓡∂ 3) η →
        (∀ x ∈ U, η x = 0) → integral (𝓡∂ 3) o η = chainIntegral (𝓡∂ 3) η z := by
  classical
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hIo : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have hKi : Uᶜ ⊆ (𝓡∂ 3).interior M := fun x hx =>
    ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => hx (hbU h)
  obtain ⟨K₂, hK₂, hKK₂, hK₂i⟩ := exists_compact_between hU.isClosed_compl.isCompact hIo hKi
  obtain ⟨K₁, hK₁, hKK₁, hK₁₂⟩ :=
    exists_compact_between hU.isClosed_compl.isCompact isOpen_interior hKK₂
  obtain ⟨z₀, hz₀, hz₀l⟩ := exists_forall_isLocalCycleAt o hn hK₂ fun x hx => hK₂i hx
  obtain ⟨z, hzi, hzrel⟩ := exists_smooth_homologousRel_interior (n := 3) (k := 2) hK₁.isClosed
    hK₁₂ hK₂.isClosed hK₂i hz₀
  have hK₁sub : K₂ᶜ ⊆ K₁ᶜ := compl_subset_compl.2 (hK₁₂.trans interior_subset)
  have hzl : ∀ x ∈ K₁, IsLocalCycleAt o (toSingularChain 3 z) x := fun x hx => by
    obtain ⟨w, u, hu, hw⟩ := hzrel
    exact (hz₀l x (interior_subset (hK₁₂ hx))).of_homologousRel ⟨w, u,
      singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) _ hu, hw⟩
  have hzb : singularChainBoundary M 3 (toSingularChain 3 z) ∈ singularChainsIn M K₁ᶜ 2 := by
    exact boundary_mem_of_homologousRel hzrel (singularChainsIn_mono hK₁sub _ hz₀)
  have hK₁U : K₁ᶜ ⊆ U := compl_subset_comm.1 (hKK₁.trans interior_subset)
  refine ⟨z, hzi, singularChainsIn_mono hK₁U _ hzb, fun x hx => hzl x (interior_subset (hKK₁ hx)),
    fun η hη hηU => ?_⟩
  -- the identity near each point off `U`
  have hloc : ∀ x ∈ Uᶜ, ∃ N ∈ 𝓝 x, ∀ α : (y : M) → TangentSpace (𝓡∂ 3) y [⋀^Fin 3]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ 3) α → (∀ y ∉ N, α y = 0) →
        integral (𝓡∂ 3) o α = chainIntegral (𝓡∂ 3) α z := by
    intro x hx
    obtain ⟨σ, c, L', N, hL', hN, hNc, hNL, hL'W, hL'i, hσi, hσb, hσl, hσint⟩ :=
      exists_smoothSimplex_integral_eq o hn.symm (hKi hx)
        (mem_interior_iff_mem_nhds.1 (hKK₁ hx))
    refine ⟨N, hN, fun α hα hαN => ?_⟩
    set d := z - Finsupp.single σ c
    have hd : toSingularChain 3 d = toSingularChain 3 z - Finsupp.single σ.toSingular c := by
      rw [map_sub, toSingularChain_single]
    have hdb : singularChainBoundary M 3 (toSingularChain 3 d) ∈ singularChainsIn M L'ᶜ 2 := by
      rw [hd, map_sub]
      exact Submodule.sub_mem _ (singularChainsIn_mono (compl_subset_compl.2 hL'W) _ hzb) hσb
    have hrel : HomologousRel L'ᶜ (toSingularChain 3 d) 0 := by
      refine (isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ 3) hn hL' hL'i).2 _ hdb fun y hy => ?_
      obtain ⟨w, u, hu, hw⟩ := (hσl y hy).homologousRel hn (hL'i y hy) (hzl y (hL'W hy))
      refine ⟨-w, -u, Submodule.neg_mem _ hu, ?_⟩
      rw [hd, map_neg, hw]
      abel
    have hdi : ∀ τ ∈ d.support, ∀ t, τ.1 t ∈ (𝓡∂ 3).interior M := fun τ hτ => by
      rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h
      · exact hzi τ h
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
        exact hσi
    obtain ⟨v, u, hvu, hu⟩ := exists_eq_chainBoundary_add_interior (n := 3) (k := 2) hNc.isClosed
      hNL hL'.isClosed hL'i hdi hrel
    have hd0 : chainIntegral (𝓡∂ 3) α d = 0 := by
      rw [hvu, map_add, chainIntegral_chainBoundary_eq_zero hα
        (form_eq_zero_of_finrank_lt (by rw [hn]; norm_num) _),
        chainIntegral_eq_zero_of_forall_eq_zero fun τ hτ t => hαN _ (hu τ hτ t), add_zero]
    rw [map_sub, chainIntegral_single, sub_eq_zero] at hd0
    rw [hσint α (hα.continuousInCharts) hαN, hd0]
  have hzero : integral (𝓡∂ 3) o
      (0 : (y : M) → TangentSpace (𝓡∂ 3) y [⋀^Fin 3]→L[ℝ] ℝ) = 0 := by
    have h0 := (isSmoothForm_zero (I := 𝓡∂ 3) (M := M) (k := 3) (V := ℝ)).continuousInCharts
    have h := integral_add_of_continuousInCharts (𝓡∂ 3) o h0 h0 hn.symm
    rw [show (fun y => (0 : (y : M) → TangentSpace (𝓡∂ 3) y [⋀^Fin 3]→L[ℝ] ℝ) y +
      (0 : (y : M) → TangentSpace (𝓡∂ 3) y [⋀^Fin 3]→L[ℝ] ℝ) y) = 0 from
        funext fun _ => add_zero _] at h
    linarith
  choose! N hN hNint using hloc
  obtain ⟨t, ht, hcover⟩ := hU.isClosed_compl.isCompact.elim_nhds_subcover
    (fun x => interior (N x)) fun x hx => interior_mem_nhds.2 (hN x hx)
  let O : Option t → Set M := fun i => i.elim U fun x => interior (N x)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) isClosed_univ O
    (fun i => by cases i <;> simp [O, hU, isOpen_interior]) fun x _ => by
      by_cases hx : x ∈ U
      · exact mem_iUnion.2 ⟨none, hx⟩
      · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hx)
        exact mem_iUnion.2 ⟨some ⟨y, hy⟩, hxy⟩
  let p : Option t → (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 3]→L[ℝ] ℝ := fun i x => f i x • η x
  have hp : ∀ i, IsSmoothForm (𝓡∂ 3) (p i) := fun i => hη.fun_smul (f i).contMDiff
  have hpi : ∀ i, integral (𝓡∂ 3) o (p i) = chainIntegral (𝓡∂ 3) (p i) z := by
    rintro (_ | ⟨x, hx⟩)
    · have h0 : p none = 0 := funext fun y => by
        by_cases hy : f none y = 0
        · simp [p, hy]
        · simp [p, hηU y (hf none (subset_tsupport _ hy))]
      rw [h0, chainIntegral_zero, hzero]
    · refine hNint x (ht x hx) _ (hp _) fun y hy => ?_
      have h0 : f (some ⟨x, hx⟩) y = 0 := by
        by_contra h
        exact hy (interior_subset (hf (some ⟨x, hx⟩) (subset_tsupport _ h)))
      simp [p, h0]
  have hsum : η = ∑ i, p i := by
    funext x
    rw [Finset.sum_apply]
    show η x = ∑ i, f i x • η x
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype, f.sum_eq_one (mem_univ x), one_smul]
  have key : ∀ s : Finset (Option t), IsSmoothForm (𝓡∂ 3) (∑ i ∈ s, p i) ∧
      integral (𝓡∂ 3) o (∑ i ∈ s, p i) = chainIntegral (𝓡∂ 3) (∑ i ∈ s, p i) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨isSmoothForm_zero, by
      rw [Finset.sum_empty, chainIntegral_zero, hzero]⟩
    | insert a s has ih =>
      rw [Finset.sum_insert has]
      refine ⟨(hp a).add ih.1, ?_⟩
      rw [chainIntegral_add (hp a) ih.1, ← hpi a, ← ih.2]
      exact integral_add_of_continuousInCharts (𝓡∂ 3) o (hp a).continuousInCharts
        ih.1.continuousInCharts hn.symm
  rw [hsum]
  exact (key Finset.univ).2

end Manifold
