import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Homology.Shell

/-!
# Cocycles supported away from the loop

A class relative to the boundary is represented by a cocycle supported in a compact set of
interior points off the loop, as the tube has no classes of degree two.  The square of a cocycle
supported in the image of an open piece can be computed on the piece.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopTube.exists_supported_off_core`: the
  representative.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.cupValue_eq_pullback`: the square, computed
  on the piece. -/

open Set Function Metric Topology AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology
  TopologicalSpace

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open FurtherProofs.DInvariant

/-- A cochain vanishing on two disjoint open sets vanishes on their union, as simplices are
connected. -/
theorem isVanishingOn_union_of_disjoint {Y : Type} [TopologicalSpace Y] {A B : Set Y} {n : ℕ}
    {φ : singularCochain Y ℚ n} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B)
    (hφA : IsVanishingOn φ A) (hφB : IsVanishingOn φ B) : IsVanishingOn φ (A ∪ B) := fun σ hσ => by
  have := isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  rcases (isPreconnected_range (SingularSimplex.toMap σ).continuous).subset_or_subset hA hB hd
    (range_subset_iff.2 hσ) with h | h
  · exact hφA σ fun t => h (mem_range_self t)
  · exact hφB σ fun t => h (mem_range_self t)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {T : LoopModel → X}

/-- **A relative class is supported away from the loop.** -/
theorem IsLoopTube.exists_supported_off_core [T2Space X] [CompactSpace X] (hT : IsLoopTube oX T)
    (φ₀ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2) :
    ∃ (φ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2) (K : Set X), IsCompact K ∧
      K ⊆ (loopCore T)ᶜ ∧ (∀ x ∈ K, (𝓡∂ 4).IsInteriorPoint x) ∧ IsVanishingOn φ.1 Kᶜ ∧
      (Submodule.Quotient.mk φ : relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2) =
        Submodule.Quotient.mk φ₀ := by
  obtain ⟨N, hN, hbN, hrep⟩ := Manifold.exists_isOpen_forall_exists_isVanishingOn
    (m := 3) (M := X) ℚ ℚ 2
  obtain ⟨φ, hφ, hφN⟩ := hrep (Submodule.Quotient.mk φ₀)
  set C := T '' {p : LoopModel | ‖p.1‖ ≤ 1}
  have hC : IsClosed C := by
    show IsClosed (T '' {p : LoopModel | ‖p.1‖ ≤ 1})
    rw [show {p : LoopModel | ‖p.1‖ ≤ 1} = closedBall 0 1 ×ˢ univ by ext p; simp]
    exact (((isCompact_closedBall _ _).prod isCompact_univ).image
      hT.isOpenEmbedding.continuous).isClosed
  set V₁ := T '' {p : LoopModel | ‖p.1‖ < 1}
  have hV₁ : IsOpen V₁ :=
    hT.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_fst.norm continuous_const)
  have hVC : V₁ ⊆ C := image_mono fun p (hp : ‖p.1‖ < 1) => show ‖p.1‖ ≤ 1 from hp.le
  -- a primitive on the tube
  obtain ⟨β, hβ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    ((hT.subsingleton_cohomology_range (k := 2) le_rfl).elim
      (Submodule.Quotient.mk (singularCocycleMap ℚ ℚ 2 (subsetInclusion (range T))
        ⟨φ.1, φ.2.2⟩) : singularCohomologyB ℚ ↥(range T) ℚ 2) 0))
  rw [coe_singularCocycleMap] at hβ
  set η := extendByZero V₁
    (singularCochainMap ℚ ℚ 1 (inclusionMap (image_subset_range T _ : V₁ ⊆ range T)) β)
  have hNV : Disjoint (N \ C) V₁ := disjoint_left.2 fun x hx hx' => hx.2 (hVC hx')
  have hηN : IsVanishingOn η (N \ C) := fun σ hσ => by
    refine dif_neg fun hV => ?_
    exact disjoint_left.1 hNV (hσ (stdSimplex.vertex 0)) (hV (stdSimplex.vertex 0))
  have hbd : (𝓡∂ 4).boundary X ⊆ N \ C := fun x hx => ⟨hbN hx, by
    rintro ⟨p, -, rfl⟩
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hT.isInteriorPoint p) hx⟩
  have hηb : η ∈ relativeCochains ℚ X ℚ ((𝓡∂ 4).boundary X) 1 :=
    mem_relativeCochains_iff_isVanishingOn.2 (hηN.mono hbd)
  have hmem : φ.1 - singularCoboundary ℚ X ℚ 1 η ∈
      relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2 :=
    Submodule.sub_mem _ φ.2 ⟨mem_relativeCochains_iff_isVanishingOn.2
      ((hηN.mono hbd).singularCoboundary ℚ), singularCoboundary_sq_apply ℚ X ℚ 1 η⟩
  refine ⟨⟨_, hmem⟩, ((N \ C) ∪ V₁)ᶜ, ((hN.sdiff hC).union hV₁).isClosed_compl.isCompact,
    fun x hx hxL => ?_,
    fun x hx => ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb =>
      hx (.inl (hbd hb)), ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hxL
    refine hx (.inr (mem_image_of_mem T (show ‖p.1‖ < 1 from ?_)))
    rw [show p.1 = 0 from hp, norm_zero]
    exact one_pos
  · rw [compl_compl]
    refine isVanishingOn_union_of_disjoint (hN.sdiff hC) hV₁ hNV ?_ ?_
    · exact (hφN.mono sdiff_subset).sub (hηN.singularCoboundary ℚ)
    · rw [isVanishingOn_iff_restriction_eq_zero (R := ℚ), map_sub,
        singularCochainMap_singularCoboundary, singularCochainMap_subsetInclusion_extendByZero,
        ← singularCochainMap_singularCoboundary, hβ,
        singularCochainMap_inclusionMap_subsetInclusion]
      exact sub_self _
  · refine ((relativeCohomology.mk_eq_mk_iff _ _).2 ?_).trans hφ
    show φ.1 - singularCoboundary ℚ X ℚ 1 η - φ.1 ∈ _
    rw [sub_sub_cancel_left]
    exact neg_mem (mem_relativeCoboundaries_succ_iff.2 ⟨η, hηb, rfl⟩)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {oM : Manifold.Orientation (𝓡∂ 4) M}

/-- **The square computed on a piece.**  For an injective orientation preserving map `κ` of an
open piece `W` into the interior of `M` and a cocycle of `M` supported in the image of a compact
set `K`, the square on a fundamental cycle is the square of the pull-back on a fundamental chain
of `K`. -/
theorem cupValue_eq_pullback {W : Opens X} (κ : C(W, M)) (hκ : Injective κ)
    (hW : ∀ y : W, (𝓡∂ 4).IsInteriorPoint (y : X)) (hi : ∀ y, (𝓡∂ 4).IsInteriorPoint (κ y))
    (hd : ∀ y, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) κ y)
    (ho : ∀ y, (oX.restrictOpens W).PreservesAt oM κ y) {K : Set W} (hK : IsCompact K)
    {zK : singularChain W 4} (hzK : IsOrientedFundamentalChain
      (fun c y => Manifold.IsLocalCycleAt (oX.restrictOpens W) c y) K zK)
    {z : singularChain M (2 + 2)} (hz : Manifold.IsFundamentalCycle oM z)
    {φ : singularCochain M ℚ 2} (hφ : singularCoboundary ℚ M ℚ 2 φ = 0)
    (hφK : IsVanishingOn φ (κ '' K)ᶜ) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ φ) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2
        (singularCochainMap ℚ ℚ 2 κ φ) (singularCochainMap ℚ ℚ 2 κ φ)) zK := by
  have hKi : ∀ x ∈ κ '' K, (𝓡∂ 4).IsInteriorPoint x := fun x ⟨y, _, hy⟩ => hy ▸ hi y
  have hcup : singularCoboundary ℚ M ℚ (2 + 2) (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ φ) = 0 :=
    mem_singularCocycles_iff.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℚ ℚ)
      (mem_singularCocycles_iff.2 hφ) (mem_singularCocycles_iff.2 hφ))
  have key := BordismPresentation.SignatureLayer.linearCombination_eq_of_forall_isLocalCycleAt
    (o := oM) hz.1 (hK.image κ.continuous) hKi (z := z) (z' := singularChainPush (2 + 2) κ zK)
    (singularChainsIn_mono (fun x hx hxK => disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary
      (hKi x hxK) hx) _ hz.2.1) ?_ (fun x hx => hz.2.2 x (hKi x hx)) ?_
    (Φ := AlgebraicTopology.realCochain (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ φ)) ?_ ?_
  · rw [show singularCochainMap ℚ ℚ 2 κ φ = _ from rfl, ← singularCochainMap_cochainCup,
      linearCombination_singularCochainMap_eq (R := ℚ)]
    exact Rat.cast_injective (α := ℝ)
      (((cast_linearCombination _ _).trans key).trans (cast_linearCombination _ _).symm)
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ κ (S := Kᶜ) (T := (κ '' K)ᶜ)
      (fun y hy hy' => hy (hκ.mem_set_image.1 hy')) hzK.1
  · rintro _ ⟨y, hy, rfl⟩
    exact Manifold.IsLocalCycleAt.push hz.1 κ
      (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hW y)) (hi y) (hd y) (ho y)
      (fun x hx => hκ hx) (hzK.2 y hy)
  · rw [AlgebraicTopology.realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ, hcup]
    funext τ
    simp
  · intro σ hσ
    have h0 : cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ φ σ = 0 :=
      hφK.cochainCupAux_left (LinearMap.mul ℚ ℚ) 2 (2 + 2) φ σ hσ
    simp [AlgebraicTopology.realCochain, h0]

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
