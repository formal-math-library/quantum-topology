/-
Compact bodies in three-space whose ends carry the fundamental group are irreducible.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.Schoenflies.Bounded
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.Topology.AnnulusInTorus
import Canon.Manifold3.Irreducible
import Mathlib.Topology.TietzeExtension

/-!
# Irreducible bodies in three-space

A sphere in a compact body in three-space bounds a ball of three-space.  The body contains the ball
when no end of the body lies in it.  All ends cannot lie in it, as a compact set is not open.  When
some do and some do not, a map of the body to the circle can be made constant on the ball, the
sphere being simply connected; if an end in the ball carries the fundamental group, the map is
then trivial everywhere.

Route: the generalised Schoenflies theorem and invariance of domain.

## Main result

* `FurtherProofs.ContactClass.DualCore.isIrreducible_of_injective`
-/

open Set Function Metric Topology

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- The Euclidean 3-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {W : Type*} [TopologicalSpace W]

/-- A circle map that is constant on a subspace carrying the fundamental group is an exponential. -/
private theorem exists_log_of_surjective [PathConnectedSpace W] [LocallyPathConnectedSpace W]
    {X : Type*} [TopologicalSpace X] {i : C(X, W)} {x : X}
    (hi : Surjective (FundamentalGroup.map i x)) {v : C(W, Circle)} (hv : ∀ z, v (i z) = 1) :
    ∃ g : C(W, ℝ), ∀ w, v w = Circle.exp (g w) := by
  have he : Circle.exp 0 = v (i x) := by rw [hv, Circle.exp_zero]
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts_of_range_le
    he (by
      rintro _ ⟨p, rfl⟩
      obtain ⟨q, rfl⟩ := hi p
      have : FundamentalGroup.map v (i x) (FundamentalGroup.map i x q) = 1 := by
        induction q using Quotient.inductionOn with
        | _ l =>
          exact congrArg Path.Homotopic.Quotient.mk
            (Path.ext (funext fun t => (hv _).trans (hv x).symm) :
              (l.map i.continuous).map v.continuous = Path.refl (v (i x)))
      exact this ▸ one_mem _)
  exact ⟨g, fun w => (congrFun hg w).symm⟩

variable {j : W → E3}

/-- A body in three-space is a neighbourhood of its inner points. -/
private theorem range_mem_nhds (hW : TopManifold.IsTopologicalManifold 3 W) (hj : Continuous j)
    (hj' : Injective j) {w : W} (hw : w ∉ TopManifold.boundary 3 W) : range j ∈ 𝓝 (j w) := by
  rcases hW.2.2 w with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ⟩
  · have ho : IsOpen ((j ∘ Φ.symm) '' Φ.target) :=
      Brouwer.isOpen_image_of_injOn Φ.open_target (hj.comp_continuousOn Φ.continuousOn_symm)
        (hj'.comp_injOn Φ.symm.injOn)
    refine Filter.mem_of_superset (ho.mem_nhds ⟨Φ w, Φ.map_source hΦ, ?_⟩) ?_
    · exact congrArg j (Φ.left_inv hΦ)
    · rintro _ ⟨v, -, rfl⟩
      exact mem_range_self _
  · exact (hw ⟨Φ, hΦ⟩).elim

/-- **Irreducible bodies in three-space.** -/
theorem isIrreducible_of_injective [CompactSpace W] [ConnectedSpace W]
    (hW : TopManifold.IsTopologicalManifold 3 W) {ι X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (i : ι → C(X, W)) (hbd : TopManifold.boundary 3 W = ⋃ s, range (i s))
    (hi : ∀ s, ∃ x, Surjective (FundamentalGroup.map (i s) x)) {u : C(W, Circle)}
    (hu : ∀ s, ∃ L : C(Circle, X), Circle.degree (u.comp ((i s).comp L)) ≠ 0)
    (hj : Continuous j) (hj' : Injective j) : Manifold3.IsIrreducible W := by
  intro c hc
  have := hW.2.1
  have := hW.pathConnectedSpace
  have := hW.locallyPathConnectedSpace
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hjc : IsOpenEmbedding (j ∘ c) :=
    Manifold3.isOpenEmbedding_of_continuous_of_injective rfl
      (fun q => ⟨OpenPartialHomeomorph.refl E3, mem_univ q⟩) (hj.comp hc.continuous)
      (hj'.comp hc.injective)
  obtain ⟨f, hf, hfo, hfS⟩ := Schoenflies.exists_ball_of_bicollar
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hjc
  set O : Set E3 := f '' {x | ‖(x : E3)‖ < 1}
  have himage : Subtype.val '' {x : closedBall (0 : E3) 1 | ‖(x : E3)‖ < 1} = ball 0 1 := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_ball_zero_iff.2 hx
    · exact fun hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩
  have hR : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hOR : O ⊆ range f := image_subset_range _ _
  have hRO : ∀ y ∈ range f, y ∈ O ∨ ∃ s, j (c (s, 0)) = y := by
    rintro _ ⟨x, rfl⟩
    rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with h | h
    · exact .inl ⟨x, h, rfl⟩
    · exact .inr (hfS.le ⟨x, h, rfl⟩)
  have hcb : ∀ p, c p ∉ TopManifold.boundary 3 W := fun p => by
    have : Nonempty (sphere (0 : E3) 1 × ℝ) := ⟨p⟩
    refine TopManifold.notMem_boundary_of_mem_source
      ((hc.toOpenPartialHomeomorph c).symm.trans (hjc.toOpenPartialHomeomorph (j ∘ c))) ?_
    simp
  -- an end lies in the ball or off it
  have hend : ∀ s, (∀ z, j (i s z) ∈ O) ∨ ∀ z, j (i s z) ∉ range f := fun s => by
    have hp : IsPreconnected (range (j ∘ i s)) := isPreconnected_range (hj.comp (i s).continuous)
    rcases hp.subset_or_subset hfo hR.isOpen_compl (disjoint_compl_right.mono_left hOR) (by
      rintro _ ⟨z, rfl⟩
      by_cases hz : j (i s z) ∈ range f
      · rcases hRO _ hz with h | ⟨p, hp⟩
        · exact .inl h
        · exact (hcb (p, 0) (hj' hp ▸ hbd ▸ mem_iUnion.2 ⟨s, mem_range_self z⟩)).elim
      · exact .inr hz) with h | h
    · exact .inl fun z => h ⟨z, rfl⟩
    · exact .inr fun z => h ⟨z, rfl⟩
  by_cases hout : ∀ s z, j (i s z) ∉ range f
  · -- the ball lies in the body
    have hsub : range f ⊆ range j := by
      have hO : IsPreconnected O := by
        refine IsPreconnected.image ?_ f hf.continuous.continuousOn
        rw [← IsInducing.subtypeVal.isPreconnected_image, himage]
        exact (convex_ball (0 : E3) 1).isPreconnected
      obtain ⟨y, ⟨p, rfl⟩, hy⟩ : (range (j ∘ c) ∩ O).Nonempty := by
        obtain ⟨x, hx, hxp⟩ := hfS.ge ⟨⟨EuclideanSpace.single 0 1, by simp⟩, rfl⟩
        refine mem_closure_iff.1 (image_closure_subset_closure_image hf.continuous
          ⟨x, closure_subtype.2 ?_, hxp⟩) _ hjc.isOpen_range ⟨_, rfl⟩
        rw [himage, closure_ball _ one_ne_zero]
        exact x.2
      rcases hO.subset_or_subset isOpen_interior (isCompact_range hj).isClosed.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) (fun y hy => by
          by_cases hyj : y ∈ range j
          · obtain ⟨w, rfl⟩ := hyj
            refine .inl (mem_interior_iff_mem_nhds.2 (range_mem_nhds hW hj hj' fun hw => ?_))
            obtain ⟨s, z, rfl⟩ := mem_iUnion.1 (hbd ▸ hw)
            exact hout s z (hOR hy)
          · exact .inr hyj) with h | h
      · intro y hy
        rcases hRO y hy with h' | ⟨s, rfl⟩
        exacts [interior_subset (h h'), mem_range_self _]
      · exact (h hy ⟨c p, rfl⟩).elim
    choose g hg using fun x => hsub (mem_range_self x)
    have hgi : ∀ A, g '' A = j ⁻¹' (f '' A) := fun A => by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hg x).symm⟩
      · rintro ⟨x, hx, hxw⟩
        exact ⟨x, hx, hj' ((hg x).trans hxw)⟩
    have hfg : j ∘ g = f := funext hg
    refine ⟨g, .of_comp ((hj.isClosedEmbedding hj').isInducing.continuous_iff.2
      (hfg ▸ hf.continuous)) hj (hfg ▸ hf), hgi _ ▸ hfo.preimage hj, ?_⟩
    rw [hgi, hfS]
    ext w
    exact exists_congr fun s => hj'.eq_iff
  push Not at hout
  obtain ⟨s, z, hz⟩ := hout
  have hs : ∀ z, j (i s z) ∈ O := (hend s).resolve_right fun h => h z hz
  by_cases hin : ∀ s z, j (i s z) ∈ range f
  · -- the body and the ball would fill space
    have hcl : IsClopen (range j ∪ range f) := by
      refine ⟨(isCompact_range hj).isClosed.union hR, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
      have hjn : ∀ w, w ∉ TopManifold.boundary 3 W → range j ∪ range f ∈ 𝓝 (j w) := fun w hw =>
        Filter.mem_of_superset (range_mem_nhds hW hj hj' hw) subset_union_left
      by_cases hyR : y ∈ range f
      · rcases hRO y hyR with h | ⟨p, rfl⟩
        · exact Filter.mem_of_superset (hfo.mem_nhds h) (hOR.trans subset_union_right)
        · exact hjn _ (hcb _)
      · obtain ⟨w, rfl⟩ := hy.resolve_right hyR
        refine hjn w fun hw => ?_
        obtain ⟨s', z', rfl⟩ := mem_iUnion.1 (hbd ▸ hw)
        exact hyR (hin s' z')
    have huniv := hcl.eq_univ ⟨_, .inr (mem_range_self ⟨0, mem_closedBall_self zero_le_one⟩)⟩
    have := NormedSpace.noncompactSpace ℝ E3
    exact (noncompact_univ E3
      (huniv ▸ (isCompact_range hj).union (isCompact_range hf.continuous))).elim
  push Not at hin
  obtain ⟨s', z', hz'⟩ := hin
  have hs' : ∀ z, j (i s' z) ∉ range f := (hend s').resolve_left fun h => hz' (hOR (h z'))
  -- a map to the circle that is constant on the ball
  let k : C(sphere (0 : E3) 1, W) := ⟨fun s => c (s, 0), hc.continuous.comp (by fun_prop)⟩
  have hk : IsClosedEmbedding k := k.continuous.isClosedEmbedding fun a b h =>
    congrArg Prod.fst (hc.injective h)
  have : SimplyConnectedSpace (sphere (0 : E3) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : LocallyPathConnectedSpace (sphere (0 : E3) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  let a₀ : sphere (0 : E3) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (u (k a₀))
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (u.comp k) a₀ t₀ ht₀
  obtain ⟨Θ, hΘ⟩ := θ.exists_extension hk
  classical
  let v : C(W, Circle) := ⟨fun w => if j w ∈ range f then 1 else u w * Circle.exp (-Θ w), by
    refine continuous_const.if (fun w hw => ?_) (by fun_prop)
    rcases hRO _ ((hR.preimage hj).frontier_subset hw) with h | ⟨s, h⟩
    · exact (hw.2 (interior_maximal (preimage_mono hOR) (hfo.preimage hj) h)).elim
    · obtain rfl := hj' h
      have h1 : Circle.exp (Θ (k s)) = u (k s) :=
        (congrArg Circle.exp (DFunLike.congr_fun hΘ s)).trans (congrFun hθ s)
      exact (by rw [← h1, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero] :
        1 = u (k s) * Circle.exp (-Θ (k s)))⟩
  obtain ⟨x, hx⟩ := hi s
  obtain ⟨g, hg⟩ := exists_log_of_surjective hx (v := v) fun z => if_pos (hOR (hs z))
  obtain ⟨L, hL⟩ := hu s'
  refine (hL ?_).elim
  convert Circle.degree_exp_comp ((g + Θ).comp ((i s').comp L)) using 2
  ext y : 1
  have h := (if_neg (hs' (L y))).symm.trans (hg (i s' (L y)))
  exact (by rw [Circle.exp_add, ← h, mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero,
    mul_one] : u (i s' (L y)) = Circle.exp (g (i s' (L y)) + Θ (i s' (L y))))

end FurtherProofs.ContactClass.DualCore

end
