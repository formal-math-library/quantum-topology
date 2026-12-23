/-
Corresponding points of bordered fields exist.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Transfer

/-!
# Corresponding classifying maps and indices

Every classifying map of a bordered field and every index of the fields mapped into it give a
point that corresponds to them under an isomorphism or a disjoint union, and every classifying
map of a field gives corresponding points of it and of a cut of it.

## Main results

* `ChernSimons.UniversalData.exists_isImage`
* `ChernSimons.UniversalData.exists_isJoin`
* `ChernSimons.UniversalData.exists_isGlued`
-/

open Bundle MulOpposite Manifold Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}

/-- The classifying map of the source of a bundle map that composes a given one with it. -/
def restrictMap {W' W : BorderedField I G} {ψ : W'.bundle.E → W.bundle.E}
    (hψ : ψ ∈ PrincipalBundle.connectionMaps W.connection W'.connection)
    (F : PrincipalBundle.connectionMaps D.connection W.connection) :
    PrincipalBundle.connectionMaps D.connection W'.connection :=
  ⟨F.1 ∘ ψ, PrincipalBundle.comp_mem_connectionMaps F.2 hψ⟩

/-- Every classifying map of the target of an isomorphism and every index of the source give
corresponding points. -/
theorem exists_isImage {W' W : BorderedField I G} (h : W'.Iso W)
    (F : PrincipalBundle.connectionMaps D.connection W.connection) (i' : W'.Index) :
    ∃ i : W.Index,
      D.IsImage h.toHom (restrictMap h.mem_connectionMaps F, i') (F, i) := by
  obtain ⟨κ, hκi, hκs, hκo⟩ := h.exists_circleMap
  obtain ⟨z, hz⟩ := i'.boundary.exists_push κ hκo
  have hb : chainBoundary 1 (pushChain h.toHom.contMDiff_base 2 i'.surface.chain) =
      pushChain W.contMDiff_incl 1 z.chain := by
    rw [chainBoundary_pushChain, i'.chainBoundary_surface, hz, pushChain_pushChain,
      pushChain_pushChain]
    exact pushChain_congr _ _ (fun x => (congrFun hκi x).symm) 1 _
  obtain ⟨i, hy, hz'⟩ := BorderedField.exists_index_of_forall z hb fun x hx => by
    obtain ⟨x', rfl⟩ := h.base.surjective x
    exact h.toHom.isLocalCycleAt_push i'.surface hx
  refine ⟨i, rfl, hy, ?_⟩
  rw [hz', hz, pushChain_pushChain]
  exact pushChain_congr _ _ (fun x => (congrFun hκs x).symm) 1 _

/-- Every classifying map of a disjoint union and all indices of the parts give corresponding
points. -/
theorem exists_isJoin {W₁ W₂ W : BorderedField I G} {h₁ : W₁.Hom W} {h₂ : W₂.Hom W}
    (hu : BorderedField.IsUnion h₁ h₂)
    (F : PrincipalBundle.connectionMaps D.connection W.connection) (i₁ : W₁.Index)
    (i₂ : W₂.Index) :
    ∃ i : W.Index, D.IsJoin h₁ h₂ (restrictMap h₁.mem_connectionMaps F, i₁)
      (restrictMap h₂.mem_connectionMaps F, i₂) (F, i) := by
  obtain ⟨κ₁, hκ₁, -, hκi₁, hκs₁, -⟩ := h₁.exists_circleMap
  obtain ⟨κ₂, hκ₂, -, hκi₂, hκs₂, -⟩ := h₂.exists_circleMap
  obtain ⟨Φ, hΦ, hΦo⟩ := hu.exists_circles_sum hκi₁ hκi₂
  obtain ⟨z, hz⟩ := i₁.boundary.exists_join hΦ hκ₁ hκ₂ hΦo i₂.boundary
  set y := pushChain h₁.contMDiff_base 2 i₁.surface.chain +
    pushChain h₂.contMDiff_base 2 i₂.surface.chain
  have hb : chainBoundary 1 y = pushChain W.contMDiff_incl 1 z.chain := by
    rw [hz, map_add, map_add, chainBoundary_pushChain, chainBoundary_pushChain,
      i₁.chainBoundary_surface, i₂.chainBoundary_surface]
    simp only [pushChain_pushChain]
    exact congrArg₂ (· + ·) (pushChain_congr _ _ (fun x => (congrFun hκi₁ x).symm) 1 _)
      (pushChain_congr _ _ (fun x => (congrFun hκi₂ x).symm) 1 _)
  -- a chain in the image of one part misses the points of the other
  have haway : ∀ {V V' : BorderedField I G} {g : V.Hom W} {g' : V'.Hom W},
      Disjoint (Set.range g.base) (Set.range g'.base) → ∀ (i : V.Index) (x : V'.carrier),
      toSingularChain 2 (pushChain g.contMDiff_base 2 i.surface.chain) ∈
        AlgebraicTopology.singularChainsIn W.carrier {g'.base x}ᶜ 2 :=
    fun {V V' g g'} hd i x => by
      rw [toSingularChain_pushChain]
      exact AlgebraicTopology.singularChainPush_mem_singularChainsIn_of_forall 2
        ⟨g.base, g.contMDiff_base.continuous⟩ (T := {g'.base x}ᶜ)
        (fun p hp => Set.disjoint_left.1 hd ⟨p, rfl⟩ ⟨x, (Set.mem_singleton_iff.1 hp).symm⟩) _
  obtain ⟨i, hy, hz'⟩ := BorderedField.exists_index_of_forall z hb fun x hx => by
    rcases (hu.1.sup_eq_top.ge (Set.mem_univ x) : x ∈ Set.range h₁.base ∪ Set.range h₂.base)
      with ⟨x', rfl⟩ | ⟨x', rfl⟩
    · refine (h₁.isLocalCycleAt_push i₁.surface hx).of_homologousRel
        ⟨0, _, haway hu.1.disjoint.symm i₂ x', ?_⟩
      rw [map_zero, map_add, add_sub_cancel_left, sub_self]
    · refine (h₂.isLocalCycleAt_push i₂.surface hx).of_homologousRel
        ⟨0, _, haway hu.1.disjoint i₁ x', ?_⟩
      rw [map_zero, map_add, add_sub_cancel_right, sub_self]
  refine ⟨i, rfl, rfl, hy, ?_⟩
  rw [hz', hz, map_add, pushChain_pushChain, pushChain_pushChain]
  exact congrArg₂ (· + ·) (pushChain_congr _ _ (fun x => (congrFun hκs₁ x).symm) 1 _)
    (pushChain_congr _ _ (fun x => (congrFun hκs₂ x).symm) 1 _)

/-- Every classifying map of a field gives corresponding points of the field and of a cut of it. -/
theorem exists_isGlued {W : BorderedField I G} (C : W.Cut)
    (F : PrincipalBundle.connectionMaps D.connection W.connection) :
    ∃ (i' : C.cut.Index) (i : W.Index),
      D.IsGlued C (restrictMap C.glueMap_mem F, i') (F, i) := by
  obtain ⟨old, Φ, hold, hgold, hΦ, hΦo, hso, hsp, hsm⟩ := C.exists_boundary_decomposition
  have hplus : ContMDiff (𝓡 1) (𝓡 1) ∞ C.plus :=
    BorderedField.contMDiff_circles_of_comp C.isCutAlong.2.2.1.1
  have hminus : ContMDiff (𝓡 1) (𝓡 1) ∞ C.minus :=
    BorderedField.contMDiff_circles_of_comp C.isCutAlong.2.2.2.1.1
  obtain ⟨z⟩ := SmoothFundamentalCycle.nonempty_curve W.circles.orientation
  obtain ⟨zc⟩ := SmoothFundamentalCycle.nonempty_curve C.curve.orientation
  obtain ⟨zc', hzc'⟩ := zc.exists_neg
  obtain ⟨z', hz'⟩ := z.exists_join₃ hΦ hold hplus hminus hΦo zc zc'
  obtain ⟨i', hi'⟩ := C.cut.exists_index z'
  have hglue : ContMDiff C.cut.IY W.IY ∞ C.glue := C.isCutAlong.2.2.2.2.2.1.1
  obtain ⟨-, -, -, -, -, -, ⟨hp, hm, -, -⟩, -⟩ := id C.isCutAlong
  have hy : pushChain hglue 1 (chainBoundary 1 i'.surface.chain) =
      pushChain W.contMDiff_incl 1 z.chain := by
    rw [i'.chainBoundary_surface, hi', hz', hzc', map_neg, ← sub_eq_add_neg]
    simp only [map_add, map_sub, pushChain_pushChain]
    rw [pushChain_congr _ W.contMDiff_incl (congrFun hgold) 1 z.chain,
      pushChain_congr _ C.isCutAlong.2.1.1 (congrFun hp) 1 zc.chain,
      pushChain_congr _ C.isCutAlong.2.1.1 (congrFun hm) 1 zc.chain, add_sub_cancel_right]
  obtain ⟨y, hy₂, hb⟩ := C.isCutAlong.exists_push_cycle_curve hglue C.preserves W.contMDiff_incl
    W.isBoundary i'.surface hy
  refine ⟨i', ⟨y, z, hb⟩, rfl, hy₂, ?_⟩
  show pushChain W.contMDiff_boundarySection 1 z.chain = _
  rw [hi', hz', hzc', map_neg, ← sub_eq_add_neg]
  simp only [map_add, map_sub, pushChain_pushChain]
  rw [pushChain_congr _ W.contMDiff_boundarySection hso 1 z.chain,
    pushChain_congr _ C.contMDiff_curveSection hsp 1 zc.chain,
    pushChain_congr _ C.contMDiff_curveSection hsm 1 zc.chain, add_sub_cancel_right]

end ChernSimons.UniversalData
