/-
The empty graph and unions, for graphs by curves and squares and for official ribbon graphs.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Picture
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Published2.GraphsIn.Union

/-!
# The empty ribbon graph and unions of ribbon graphs

`Published2.GraphsIn.empty` and `Published2.GraphsIn.union` are the empty ribbon graph of an
oriented 3-manifold and the union of two ribbon graphs without common points.  For graphs given by
framed curves and squares these are `Canon.ClosedEmbeddedRibbonGraph.empty`,
`Canon.EmbeddedRibbonGraph.union` and, without free ends, `Canon.ClosedEmbeddedRibbonGraph.union`.
The notions agree.

## Main results

* `Published2.Links.RibbonGraph.isPictureOf_empty_iff`, `isPictureOf_empty_right_iff`: the picture
  of the empty graph is the empty graph, and of no other graph.
* `Published2.Links.RibbonGraph.hasPicture_union_iff`: unions of graphs by curves and squares.
* `Published2.Links.RibbonGraph.isPictureOf_union_iff`: unions of those without free ends.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph)
open Canon.Skein (RibbonPicture)
open RibbonSkein.OtherBridge RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {T T' : InManifold V o}

/-! ### The empty graph -/

/-- A closed graph by curves and squares without points is the empty graph. -/
private theorem eq_empty_of_image_eq_empty
    {G : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} (h : G.1.image = ∅) :
    G = ClosedEmbeddedRibbonGraph.empty V (CouponColour V) (𝓡 3) M := by
  have hL : G.1.numLoops = 0 := by
    by_contra hn
    exact (h ▸ G.1.loop_mem_image ⟨0, Nat.pos_of_ne_zero hn⟩ 0 : _ ∈ (∅ : Set M))
  have hE : G.1.numEdges = 0 := by
    by_contra hn
    exact (h ▸ G.1.edge_mem_image ⟨0, Nat.pos_of_ne_zero hn⟩ (left_mem_Icc.2 zero_le_one) :
      _ ∈ (∅ : Set M))
  have hC : G.1.numCoupons = 0 := by
    by_contra hn
    exact (h ▸ G.1.coupon_mem_image ⟨0, Nat.pos_of_ne_zero hn⟩ (left_mem_Icc.2 zero_le_one) :
      _ ∈ (∅ : Set M))
  have hF := G.2
  refine Subtype.ext ?_
  obtain ⟨⟨nL, nE, nC, nF, l, e, c, lc, ec, lab, ep⟩, h0⟩ := G
  dsimp only at hL hE hC hF
  subst hL hE hC hF
  obtain rfl : l = fun i => i.elim0 := Subsingleton.elim _ _
  obtain rfl : e = fun i => i.elim0 := Subsingleton.elim _ _
  obtain rfl : c = fun i => i.elim0 := Subsingleton.elim _ _
  obtain rfl : lc = fun i => i.elim0 := Subsingleton.elim _ _
  obtain rfl : ec = fun i => i.elim0 := Subsingleton.elim _ _
  obtain rfl : lab = fun i => i.elim0 := Subsingleton.elim _ _
  obtain rfl : ep = Equiv.equivOfIsEmpty _ _ := Equiv.ext fun i => i.1.elim0
  rfl

/-- The empty ribbon graph is a picture of the empty graph by curves and squares. -/
private theorem isPictureOf_empty :
    IsPictureOf (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) (𝓡 3) M)
      (GraphsIn.empty o) := by
  refine ⟨?_, ?_, fun z hz => hz.elim, ?_⟩
  · refine (eq_empty_of_forall_notMem ?_).symm
    rintro x (hx | hx)
    · obtain ⟨i | i, -⟩ := mem_iUnion.1 hx
      exacts [i.elim0, i.elim0]
    · exact (mem_iUnion.1 hx).choose.elim0
  · refine (eq_empty_of_forall_notMem ?_).symm
    rintro w ⟨c, -⟩
    exact c.elim0
  · rintro (i | i)
    exacts [i.elim0, i.elim0]

/-- **The only picture of the empty graph by curves and squares is the empty ribbon graph.** -/
theorem isPictureOf_empty_iff :
    IsPictureOf (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) (𝓡 3) M) T ↔
      T = GraphsIn.empty o := by
  refine ⟨fun h => InManifold.eq_of_support_eq_empty ?_ (InManifold.void_support o), ?_⟩
  · rw [InManifold.support_eq_carrier, h.carrier_eq, ← (isPictureOf_empty (o := o)).carrier_eq]
    rfl
  · rintro rfl
    exact isPictureOf_empty

/-- **The empty ribbon graph is a picture of no other graph** by curves and squares than the empty
one. -/
theorem isPictureOf_empty_right_iff {G : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} :
    IsPictureOf G (GraphsIn.empty o) ↔
      G = ClosedEmbeddedRibbonGraph.empty V (CouponColour V) (𝓡 3) M := by
  refine ⟨fun h => eq_empty_of_image_eq_empty h.carrier_eq.symm, ?_⟩
  rintro rfl
  exact isPictureOf_empty

/-! ### Unions -/

variable {G G' : EmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}

/-- The ribbons of a graph by curves and squares lie in it. -/
private theorem fst_mem_image {d : Canon.Skein.RibbonPoint V (𝓡 3) M}
    (hd : d ∈ (RibbonPicture.ofGraph G).ribbons) : d.direction.1 ∈ G.image := by
  obtain ⟨e, t, ht, r, -, rfl⟩ := hd
  exact .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)

/-- The coupons of a graph by curves and squares lie in it, in all their parametrisations. -/
private theorem apply_mem_image
    {c : (Icc (0 : ℝ × ℝ) 1 → M) × Canon.CouponLabel V (CouponColour V)}
    (hc : c ∈ (RibbonPicture.ofGraph G).coupons) {w : unitSquare → M}
    (hw : IsSameCoupon (fun q => c.1 ⟨q, unitSquare_eq ▸ q.2⟩) w) (q : unitSquare) :
    w q ∈ G.image := by
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨ρ, hρ, -⟩ := hw
  exact hρ q ▸ .inr (mem_iUnion.2 ⟨i, ρ q, unitSquare_eq ▸ (ρ q).2, rfl⟩)

/-- If the union of two disjoint ribbon graphs has the picture of a union, then the first of them
has the picture of the first graph. -/
private theorem hasPicture_left [T2Space M] (hT : T.support = G.image) (hT' : T'.support = G'.image)
    (h : Disjoint T.support T'.support) (hu : HasPicture (GraphsIn.union T T' h)
      ((RibbonPicture.ofGraph G).union (RibbonPicture.ofGraph G'))) :
    HasPicture T (RibbonPicture.ofGraph G) := by
  have hd : ∀ {x}, x ∈ T.support → x ∈ T'.support → False := fun hx hx' => disjoint_left.1 h hx hx'
  let q : unitSquare := ⟨0, left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨Set.ext fun w => ⟨fun hw => ?_, fun ⟨c, hc, hw, hs⟩ => ?_⟩, fun z hz => ?_,
    fun d hr => ?_⟩
  · obtain ⟨c, hc | hc, hw', hs⟩ := h1.subset (Or.inl hw)
    · exact ⟨c, hc, hw', hs⟩
    · exact (hd (T.range_subset_support_of_mem_coupons hw (mem_range_self q))
        (hT' ▸ apply_mem_image hc hs q)).elim
  · exact Or.resolve_right (h1.symm.subset ⟨c, .inl hc, hw, hs⟩) fun hw' =>
      hd (hT ▸ apply_mem_image hc hs q)
        (T'.range_subset_support_of_mem_coupons hw' (mem_range_self q))
  · obtain ⟨d, hr | hr, hdz⟩ := h2 z (Or.inl hz)
    · exact ⟨d, hr, hdz⟩
    · have hz' : d.direction.1 = z.1 := congrArg Bundle.TotalSpace.proj hdz.1
      exact (hd (T.fst_mem_support_of_mem_strands hz) (hT' ▸ hz' ▸ fst_mem_image hr)).elim
  · obtain ⟨n, hn⟩ := h3 d (Or.inl hr)
    exact ⟨n, hn.resolve_right fun hn' => hd (hT ▸ fst_mem_image hr)
      (T'.fst_mem_support_of_mem_strands hn')⟩

/-- **Unions of graphs by curves and squares.**  Let the ribbon graphs `T` and `T'`, which have no
common point, cover the points of the graphs `G` and `G'`.  The union of `T` and `T'` has the
picture of the union of `G` and `G'` exactly when `T` has that of `G` and `T'` has that of `G'`. -/
theorem hasPicture_union_iff [T2Space M] (hT : T.support = G.image) (hT' : T'.support = G'.image)
    (h : Disjoint T.support T'.support) (hG : Disjoint G.image G'.image) :
    HasPicture (GraphsIn.union T T' h) (RibbonPicture.ofGraph (G.union G' hG)) ↔
      HasPicture T (RibbonPicture.ofGraph G) ∧ HasPicture T' (RibbonPicture.ofGraph G') := by
  rw [RibbonPicture.ofGraph_union]
  constructor
  · intro hu
    refine ⟨hasPicture_left hT hT' h hu, hasPicture_left hT' hT h.symm ?_⟩
    have e1 : GraphsIn.union T' T h.symm = GraphsIn.union T T' h :=
      InManifold.ext (Set.union_comm _ _) (Set.union_comm _ _) (Set.union_comm _ _)
    have e2 : (RibbonPicture.ofGraph G').union (RibbonPicture.ofGraph G) =
        (RibbonPicture.ofGraph G).union (RibbonPicture.ofGraph G') :=
      Prod.ext (Set.union_comm _ _) (Set.union_comm _ _)
    exact e1 ▸ e2 ▸ hu
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩⟩
    refine ⟨(congrArg₂ (· ∪ ·) h1 h1').trans (Set.ext fun w => ?_), ?_, ?_⟩
    · constructor
      · rintro (⟨c, hc, hw⟩ | ⟨c, hc, hw⟩)
        exacts [⟨c, .inl hc, hw⟩, ⟨c, .inr hc, hw⟩]
      · rintro ⟨c, hc | hc, hw⟩
        exacts [.inl ⟨c, hc, hw⟩, .inr ⟨c, hc, hw⟩]
    · rintro z (hz | hz)
      · exact (h2 z hz).imp fun d hd => ⟨.inl hd.1, hd.2⟩
      · exact (h2' z hz).imp fun d hd => ⟨.inr hd.1, hd.2⟩
    · rintro d (hd | hd)
      · exact (h3 d hd).imp fun n hn => .inl hn
      · exact (h3' d hd).imp fun n hn => .inr hn

section Closed

variable {G G' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}

/-- Two graphs by curves and squares have no common point exactly when their pictures have none, and
so have a union exactly when these do. -/
theorem disjoint_support_iff (hT : IsPictureOf G T) (hT' : IsPictureOf G' T') :
    Disjoint T.support T'.support ↔ Disjoint G.1.image G'.1.image := by
  rw [T.support_eq_carrier, hT.carrier_eq, T'.support_eq_carrier, hT'.carrier_eq]

/-- **Unions of closed graphs by curves and squares.**  Let the ribbon graphs `T` and `T'`, which
have no common point, cover the points of the closed graphs `G` and `G'`.  The union of `T` and `T'`
is a picture of the union of `G` and `G'` exactly when `T` is a picture of `G` and `T'` one of `G'`.
-/
theorem isPictureOf_union_iff [T2Space M] (hT : T.support = G.1.image)
    (hT' : T'.support = G'.1.image) (h : Disjoint T.support T'.support)
    (hG : Disjoint G.1.image G'.1.image) :
    IsPictureOf (G.union G' hG) (GraphsIn.union T T' h) ↔ IsPictureOf G T ∧ IsPictureOf G' T' :=
  hasPicture_ofGraph_iff.symm.trans ((hasPicture_union_iff hT hT' h hG).trans
    (and_congr hasPicture_ofGraph_iff hasPicture_ofGraph_iff))

end Closed

end Published2.Links.RibbonGraph

end
