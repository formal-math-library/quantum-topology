/-
Ribbon graphs given by curves and squares and ribbon graphs given by their figure.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Other.Proofs.Lemmas.Skein.KinkValue
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Split
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedDrawing

/-!
# Two notions of a ribbon graph in an oriented three-manifold

A ribbon graph of an oriented three-manifold is recorded in two ways.  A `RibbonGraphB.InManifold`
is a figure: the points of the ribbons with their directions, normals and colours, and the coupons
up to parametrisation.  The other record is by framed circles, framed arcs and squares, as in
`Canon.Skein.RibbonArrangement` and, in space, `Canon.Skein.RibbonLevel.ClosedGraph`; there the
framing lies in the band.

The second record has a picture, which forgets numberings and parametrisations.  A figure *has* this
picture when it has the same points, directions, colours and coupons, and its normals complete
directions and framings to positive frames.  Every ribbon graph of the one kind has the picture of
one of the other kind, and conversely.

## Main definitions and results

* `Published2.Links.RibbonGraph.HasPicture`: the relation of the two records.
* `Published2.Links.RibbonGraph.exists_arrangement`,
  `Published2.Links.RibbonGraph.exists_hasPicture_arrangement`: arrangements and ribbon graphs.
* `Published2.Links.RibbonGraph.exists_closedGraph`,
  `Published2.Links.RibbonGraph.exists_hasPicture_closedGraph`: closed graphs of space.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open Canon.Skein (RibbonPicture RibbonArrangement)
open Canon.Skein.RibbonLevel (ClosedGraph)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The ribbon graph `T` **has the picture** `P`: its coupons are the squares of `P` in all their
parametrisations, with the same colours, and its ribbons have the points, directions and colours of
those of `P`, with normals that complete the direction and the framing to a positive frame. -/
structure HasPicture (T : RibbonGraphB.InManifold V o)
    (P : RibbonPicture V (CouponColour V) (𝓡 3) M) : Prop where
  coupons_eq : T.coupons = {w | ∃ c ∈ P.coupons, w.2 = labelArrow c.2 ∧
    RibbonGraphB.IsSameCoupon (fun q => c.1 ⟨q, unitSquare_eq ▸ q.2⟩) w.1}
  exists_ribbon : ∀ z ∈ T.strands, ∃ d ∈ P.ribbons, d.direction = ⟨z.1, z.2.1⟩ ∧
    d.colour = z.2.2.2 ∧
      IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1 d.framed.2 z.2.2.1)
  exists_strand : ∀ d ∈ P.ribbons, ∃ n : EuclideanSpace ℝ (Fin 3),
    (⟨d.direction.1, d.direction.2, n, d.colour⟩ :
      Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ T.strands

/-- A ribbon graph has the picture of a closed graph exactly when it is a picture of it. -/
theorem hasPicture_ofGraph_iff {T : RibbonGraphB.InManifold V o}
    {G : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} :
    HasPicture T (RibbonPicture.ofGraph G.1) ↔ IsPictureOf G T := by
  have hcoupons : {w : (RibbonGraphB.unitSquare → M) × Arrow V |
      ∃ c ∈ (RibbonPicture.ofGraph G.1).coupons, w.2 = labelArrow c.2 ∧
        RibbonGraphB.IsSameCoupon (fun q => c.1 ⟨q, unitSquare_eq ▸ q.2⟩) w.1} =
      {w | ∃ c, w.2 = labelArrow (G.1.label c) ∧
        RibbonGraphB.IsSameCoupon (fun q : RibbonGraphB.unitSquare => G.1.coupon c q) w.1} :=
    Set.ext fun w => exists_range_iff
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h2' : ∀ z ∈ T.strands, ∃ e, ∃ t ∈ G.1.domain e, ∃ r : ℝ, 0 < r ∧ z.1 = G.1.curve e t ∧
        (z.2.1 : EuclideanSpace ℝ (Fin 3)) = r • G.1.velocity e t ∧ z.2.2.2 = G.1.strandColour e ∧
        IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1 (G.1.band e t).2 z.2.2.1) := by
      intro z hz
      obtain ⟨_, ⟨e, t, ht, r, hr, rfl⟩, hd, hc, hf⟩ := h2 z hz
      obtain ⟨hx, hv⟩ := Bundle.TotalSpace.mk.inj hd
      exact ⟨e, t, ht, r, hr, hx.symm, (eq_of_heq hv).symm, hc.symm, hf⟩
    refine ⟨?_, h1.trans hcoupons, h2', fun e t ht r hr => h3 _ ⟨e, t, ht, r, hr, rfl⟩⟩
    rw [← T.support_eq_carrier, T.support_eq_figure, h1.trans hcoupons]
    refine congrArg₂ _ (Set.ext fun x => ⟨?_, fun hx => ?_⟩) (Set.ext fun x => ?_)
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨e, t, ht, -, -, hx, -⟩ := h2' z hz
      exact mem_iUnion.2 ⟨e, t, ht, hx.symm⟩
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨n, hn⟩ := h3 _ ⟨e, t, ht, 1, one_pos, rfl⟩
      exact ⟨_, hn, rfl⟩
    · simp only [mem_iUnion]
      constructor
      · rintro ⟨w, ⟨c, -, hs⟩, hx⟩
        obtain ⟨q, rfl⟩ := hs.range_eq.symm ▸ hx
        exact ⟨c, q, unitSquare_eq ▸ q.2, rfl⟩
      · rintro ⟨c, q, hq, rfl⟩
        exact ⟨(fun q => G.1.coupon c q, labelArrow (G.1.label c)), ⟨c, rfl, .refl _⟩,
          ⟨q, unitSquare_eq ▸ hq⟩, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h2.trans hcoupons.symm, fun z hz => ?_, ?_⟩
    · obtain ⟨e, t, ht, r, hr, hx, hv, hc, hf⟩ := h3 z hz
      exact ⟨_, ⟨e, t, ht, r, hr, rfl⟩, Bundle.TotalSpace.ext hx.symm (heq_of_eq hv.symm),
        hc.symm, hf⟩
    · rintro _ ⟨e, t, ht, r, hr, rfl⟩
      exact h4 e t ht r hr

/-- **Every ribbon graph is an arrangement** of framed circles, framed arcs and squares, in which
every end of an arc is attached to a square or goes on as an arc. -/
theorem exists_arrangement (T : RibbonGraphB.InManifold V o) :
    ∃ A : RibbonArrangement V (CouponColour V) (𝓡 3) M, A.IsJoinable ∧ A.IsPairedIn univ ∧
      HasPicture T A.picture := by
  obtain ⟨G, hG⟩ := exists_graph_isPictureOf T
  refine ⟨G.1.arrangement, G.1.isJoinable_arrangement, G.1.isPairedIn_arrangement
    fun i b k => (Fin.cast G.2 k).elim0, ?_⟩
  rw [G.1.picture_arrangement]
  exact hasPicture_ofGraph_iff.2 hG

/-- An arrangement all of whose ends are paired has the picture of a closed graph. -/
theorem exists_closedGraph_picture_eq {A : RibbonArrangement V (CouponColour V) (𝓡 3) M}
    (hA : A.IsJoinable) (hp : A.IsPairedIn univ) :
    ∃ G : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
      RibbonPicture.ofGraph G.1 = A.picture := by
  obtain ⟨G, hG, hfree⟩ := hA.exists_graph hp
  refine ⟨⟨G, (Nat.eq_zero_or_pos _).resolve_right fun h => ?_⟩, hG⟩
  obtain ⟨⟨i, b⟩, hib⟩ := G.endpoint.surjective (.inr ⟨0, h⟩)
  exact hfree i b _ hib (mem_univ _)

/-- **Every closed arrangement is a ribbon graph** in a closed oriented three-manifold. -/
theorem exists_hasPicture_arrangement {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [Nonempty M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {A : RibbonArrangement V (CouponColour V) (𝓡 3) M}
    (hA : A.IsJoinable) (hp : A.IsPairedIn univ) :
    ∃ T : RibbonGraphB.InManifold V o, HasPicture T A.picture := by
  obtain ⟨G, hG⟩ := exists_closedGraph_picture_eq hA hp
  obtain ⟨φ, hφ⟩ := exists_isUprightIn o G
  exact hG ▸ (exists_isPictureOf hφ).imp fun T => hasPicture_ofGraph_iff.2

/-- **Every ribbon graph of space is a closed graph** given by curves and squares. -/
theorem exists_closedGraph (T : RibbonGraphB.InManifold V (Manifold.Orientation.euclidean 3)) :
    ∃ G : ClosedGraph V, HasPicture T (RibbonPicture.ofGraph G.1) :=
  (exists_graph_isPictureOf T).imp fun _ => hasPicture_ofGraph_iff.2

/-- **Every closed graph of space is a ribbon graph.** -/
theorem exists_hasPicture_closedGraph (G : ClosedGraph V) :
    ∃ T : RibbonGraphB.InManifold V (Manifold.Orientation.euclidean 3),
      HasPicture T (RibbonPicture.ofGraph G.1) := by
  obtain ⟨φ, hφ⟩ := exists_upright_chart (o := Manifold.Orientation.euclidean 3) G isOpen_univ
    (subset_univ _) (D₀ := id) contMDiff_id.contMDiffOn (injOn_id _) fun x _ => by
      rw [Manifold.Orientation.toOther_euclidean]
      exact Canon.Skein.Closure.isPositiveEmbedding_identity.preservesOrientation_differential x
  exact (exists_isPictureOf hφ).imp fun T => hasPicture_ofGraph_iff.2

end Published2.Links.RibbonGraph

end
