/-
The boundary of a smooth fundamental cycle as a cycle of the boundary manifold.
-/
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedIndex
import Canon.Lemmas.Manifold.LinkingFormSign
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Boundaries of smooth fundamental cycles

The boundary of a smooth fundamental cycle of a compact manifold with boundary is the image of a
smooth fundamental cycle of the boundary: a collar retracts the simplices of the boundary smoothly,
and the chain so obtained is a fundamental cycle.

## Main results

* `FurtherTheory.exists_pushChain_eq_of_leftInverse`: smooth chains in the image of a map with a
  smooth retraction.
* `FurtherTheory.exists_chainBoundary_eq_pushChain`: the cycle of the boundary.
* `FurtherTheory.BorderedField.exists_index_of_surface`: every fundamental cycle of the surface of a
  bordered field is the surface part of an index.
-/

open Set Function AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

section Retraction

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X Y : Type} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
  {j : Y → X} {r : X → Y} {k : ℕ}

/-- A smooth simplex in the image of a map with a smooth left inverse near the image is the image
of a smooth simplex. -/
theorem exists_map_eq_of_leftInverse (hj : ContMDiff J I ∞ j) {R : Set X}
    (hR : IsOpen R) (hr : ContMDiffOn I J ∞ r R) (hjR : range j ⊆ R) (h : LeftInverse r j)
    {σ : SmoothSimplex I X k} (hσ : ∀ t, σ.1 t ∈ range j) :
    ∃ τ : SmoothSimplex J Y k, τ.map hj = σ := by
  obtain ⟨U, g, hU, hsub, hg, hgσ⟩ := σ.2
  refine ⟨⟨r ∘ σ.1, U ∩ g ⁻¹' R, r ∘ g, hg.continuousOn.isOpen_inter_preimage hU hR,
    fun x hx => ⟨hsub hx, ?_⟩, hr.comp (hg.mono inter_subset_left) inter_subset_right,
    fun t => congrArg r (hgσ t)⟩, Subtype.ext (funext fun t => ?_)⟩
  · exact mem_preimage.2 (hgσ ⟨x, hx⟩ ▸ hjR (hσ _))
  · obtain ⟨y, hy⟩ := hσ t
    show j (r (σ.1 t)) = σ.1 t
    rw [← hy, h y]

/-- A smooth chain in the image of a map with a smooth left inverse near the image is the image
of a smooth chain. -/
theorem exists_pushChain_eq_of_leftInverse (hj : ContMDiff J I ∞ j) {R : Set X}
    (hR : IsOpen R) (hr : ContMDiffOn I J ∞ r R) (hjR : range j ⊆ R) (h : LeftInverse r j)
    {c : SmoothSimplex I X k →₀ ℤ} (hc : ∀ σ ∈ c.support, ∀ t, σ.1 t ∈ range j) :
    ∃ d : SmoothSimplex J Y k →₀ ℤ, pushChain hj k d = c := by
  choose τ hτ using fun σ : {σ // σ ∈ c.support} =>
    exists_map_eq_of_leftInverse hj hR hr hjR h (hc σ.1 σ.2)
  refine ⟨∑ σ ∈ c.support.attach, Finsupp.single (τ σ) (c σ.1), ?_⟩
  simp only [map_sum, pushChain_single, hτ]
  rw [Finset.sum_attach c.support fun σ => Finsupp.single σ (c σ)]
  exact c.sum_single

end Retraction

variable {m : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {oY : Orientation (𝓡 m) Y} {o : Orientation (𝓡∂ (m + 1)) X} {j : Y → X}

/-- A chain of the boundary whose image is the boundary of a fundamental cycle is a fundamental
cycle. -/
theorem isFundamentalCycle_of_boundary_eq (hbd : oY.IsBoundary j o)
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) {w : singularChain X (m + 1)}
    (hw : IsFundamentalCycle o w) {y : singularChain Y m}
    (h : singularChainBoundary X (m + 1) w = singularChainPush m ⟨j, hj.continuous⟩ y) :
    IsFundamentalCycle oY y := by
  obtain ⟨c, hc, hci, hc0, hrev⟩ := hbd.exists_collar_reverses hj
  let W := bordismOfCollar hc hci hc0 hbd.2.2.1 hrev
  refine W.reverse.isFundamentalCycle_of_boundary_eq (w := -w) hw.neg_orientation (b := 0)
    (Submodule.zero_mem _) ?_
  refine ((map_neg _ w).trans (congrArg Neg.neg (h.trans ?_))).trans (zero_sub _).symm
  exact congrArg (singularChainPush m · y) (ContinuousMap.ext fun x => (hc0 x).symm)

omit [T2Space Y] in
/-- A smooth chain carried by the boundary is the image of a smooth chain of the boundary. -/
theorem exists_pushChain_eq_of_isBoundary (hbd : oY.IsBoundary j o)
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) {k : ℕ} {c : SmoothSimplex (𝓡∂ (m + 1)) X k →₀ ℤ}
    (hc : toSingularChain k c ∈ singularChainsIn X ((𝓡∂ (m + 1)).boundary X) k) :
    ∃ d : SmoothSimplex (𝓡 m) Y k →₀ ℤ, pushChain hj k d = c := by
  have hc' : ∀ σ ∈ c.support, ∀ t, σ.1 t ∈ range j := fun σ hσ t => by
    rw [mem_singularChainsIn_iff, ← hbd.2.2.1] at hc
    have hinj : Injective (SmoothSimplex.toSingular (I := 𝓡∂ (m + 1)) (M := X) (k := k)) :=
      fun σ τ h => Subtype.ext (funext fun x => by
        rw [← σ.toSingular_apply, ← τ.toSingular_apply, h])
    rw [← σ.toSingular_apply]
    refine hc _ ?_ t
    rw [Finsupp.mem_support_iff, toSingularChain, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply hinj]
    exact Finsupp.mem_support_iff.1 hσ
  by_cases hY : Nonempty Y
  · obtain ⟨y₀⟩ := hY
    obtain ⟨b, hb, hbi, hb0, -⟩ := hbd.exists_collar_reverses hj
    refine exists_pushChain_eq_of_leftInverse hj (r := extend b Prod.snd fun _ => y₀)
      hb.isOpen_range ?_ ?_ ?_ hc'
    · rintro _ ⟨p, rfl⟩
      refine ContMDiffAt.contMDiffWithinAt ((hb p).contMDiffAt_comp_iff.1 ?_)
      rw [extend_comp hbi]
      exact contMDiffAt_snd
    · rintro _ ⟨y, rfl⟩
      exact ⟨_, hb0 y⟩
    · intro y
      rw [← hb0 y, hbi.extend_apply]
  · refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, ← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    obtain ⟨y, -⟩ := hc' σ hσ (stdSimplex.vertex 0)
    exact hY ⟨y⟩

/-- The boundary of a smooth fundamental cycle is the image of a smooth fundamental cycle of the
boundary. -/
theorem exists_chainBoundary_eq_pushChain
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) (hbd : oY.IsBoundary j o)
    (y : SmoothFundamentalCycle o (m + 1)) :
    ∃ z : SmoothFundamentalCycle oY m, chainBoundary m y.chain = pushChain hj m z.chain := by
  have h := singularChainBoundary_toSingularChain m y.chain
  obtain ⟨d, hd⟩ := exists_pushChain_eq_of_isBoundary hbd hj (k := m) (c := chainBoundary m y.chain)
    (h ▸ y.isFundamentalCycle.2.1)
  refine ⟨⟨d, isFundamentalCycle_of_boundary_eq hbd hj y.isFundamentalCycle ?_⟩, hd.symm⟩
  rw [h, ← hd, toSingularChain_pushChain]

/-- The boundary of a smooth fundamental cycle of a surface, for any model, is the image of a
smooth fundamental cycle of the boundary curve. -/
theorem exists_chainBoundary_eq_pushChain_curve {E H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {Y S : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace H Y] [IsManifold I ∞ Y] {o : Orientation I Y} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S] [IsManifold (𝓡 1) ∞ S]
    {oS : Orientation (𝓡 1) S} {j : S → Y} (hj : ContMDiff (𝓡 1) I ∞ j)
    (hbd : oS.IsBoundary j o) (y : SmoothFundamentalCycle o 2) :
    ∃ z : SmoothFundamentalCycle oS 1, chainBoundary 1 y.chain = pushChain hj 1 z.chain := by
  obtain ⟨cs, hman, o₁, h1, h2, -, hp2, hj₁, hbd₁, hb⟩ := hbd.exists_halfSpaceModel hj
  let _ := cs
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Y
  obtain ⟨y₁, hy₁⟩ := y.exists_push_id (o := o₁) (by simp) h2 hp2 hb.symm
  obtain ⟨z, hz⟩ := exists_chainBoundary_eq_pushChain hj₁ hbd₁ y₁
  refine ⟨z, ?_⟩
  rw [hy₁, chainBoundary_pushChain] at hz
  have h := congrArg (pushChain h1 1) hz
  rwa [pushChain_pushChain h2 h1, pushChain_eq_self _ fun _ => rfl, pushChain_pushChain hj₁ h1] at h

/-- Every fundamental cycle of the surface of a bordered field is the surface part of an index. -/
theorem BorderedField.exists_index_of_surface {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (W : ChernSimons.BorderedField I G)
    (y : SmoothFundamentalCycle W.orientation 2) : ∃ i : W.Index, i.surface = y := by
  obtain ⟨z, hz⟩ := exists_chainBoundary_eq_pushChain_curve W.contMDiff_incl W.isBoundary y
  exact ⟨⟨y, z, hz⟩, rfl⟩

end FurtherTheory
