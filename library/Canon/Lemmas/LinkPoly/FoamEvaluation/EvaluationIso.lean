import Canon.LinkPoly.FoamEvaluation.Evaluation

/-!
# The evaluation does not depend on the names of triangles and vertices

A relabelling between two foams renames the triangles, moves the vertices by a map that is
injective on them and may start each triangle at another of its vertices, keeping the cyclic
orders and the thicknesses.  It carries colourings to colourings with the same surfaces and
circles, so foams related by it with the same decorations have the same evaluation.

* `GlFoam.Foam.Relabelling`: a relabelling.
* `GlFoam.Foam.Relabelling.colouringEquiv`: the bijection between the colourings.
* `GlFoam.Foam.Relabelling.evaluation_eq_of_numerator`,
  `GlFoam.Foam.Relabelling.evaluation_eq`: the evaluations agree.
-/

namespace GlFoam

open Triangulation

variable {α β : Type} [DecidableEq α] [DecidableEq β]

namespace Foam

/-- A renaming of the triangles and vertices of a foam: `tri` renames the triangles, `point` moves
the vertices, and the triangle `t` starts `shift t` places later. -/
structure Relabelling (F : Foam α) (G : Foam β) where
  /-- The renaming of the triangles. -/
  tri : Fin F.numTriangles ≃ Fin G.numTriangles
  /-- The map of the vertices. -/
  point : α → β
  /-- How far a triangle is turned. -/
  shift : Fin F.numTriangles → Fin 3
  /-- Different vertices stay different. -/
  injOn : Set.InjOn point (points F.vertex : Set α)
  /-- The vertices correspond. -/
  vertex_eq : ∀ t k, G.vertex (tri t) (k + shift t) = point (F.vertex t k)
  /-- The cyclic orders correspond. -/
  next_eq : ∀ s : Fin F.numTriangles × Fin 3,
    G.prev (tri s.1, s.2 + shift s.1) = (tri (F.prev s).1, (F.prev s).2 + shift (F.prev s).1)
  /-- The thicknesses correspond. -/
  thickness_eq : ∀ t, G.thickness (G.facet (tri t)) = F.thickness (F.facet t)

namespace Relabelling

variable {F : Foam α} {G : Foam β} (e : F.Relabelling G)

/-- The renaming of the sides. -/
def side : Fin F.numTriangles × Fin 3 ≃ Fin G.numTriangles × Fin 3 where
  toFun s := (e.tri s.1, s.2 + e.shift s.1)
  invFun s := (e.tri.symm s.1, s.2 - e.shift (e.tri.symm s.1))
  left_inv s := by simp
  right_inv s := by simp

/-- The renaming of the sides acts by that of the triangles. -/
@[simp]
theorem side_fst (s : Fin F.numTriangles × Fin 3) : (e.side s).1 = e.tri s.1 := rfl

/-- The renaming of the sides commutes with the cyclic orders. -/
theorem next_side (s : Fin F.numTriangles × Fin 3) : G.prev (e.side s) = e.side (F.prev s) :=
  e.next_eq s

/-- The first ends correspond. -/
theorem tail_side (s : Fin F.numTriangles × Fin 3) :
    tail G.vertex (e.side s) = e.point (tail F.vertex s) :=
  e.vertex_eq s.1 s.2

/-- The second ends correspond. -/
theorem head_side (s : Fin F.numTriangles × Fin 3) :
    head G.vertex (e.side s) = e.point (head F.vertex s) := by
  show G.vertex (e.tri s.1) (s.2 + e.shift s.1 + 1) = _
  rw [add_right_comm]
  exact e.vertex_eq s.1 (s.2 + 1)

/-- The edges correspond. -/
theorem edge_side (s : Fin F.numTriangles × Fin 3) :
    edge G.vertex (e.side s) = (edge F.vertex s).map e.point := by
  simp [edge, e.tail_side, e.head_side]

/-- The ends of sides are vertices of the foam. -/
theorem mem_points (t : Fin F.numTriangles) (k : Fin 3) :
    F.vertex t k ∈ (points F.vertex : Set α) :=
  Finset.mem_coe.2 (Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩)

/-- Sides share an edge exactly when their images do. -/
theorem edge_side_eq_iff (s s' : Fin F.numTriangles × Fin 3) :
    edge G.vertex (e.side s) = edge G.vertex (e.side s') ↔
      edge F.vertex s = edge F.vertex s' := by
  refine ⟨fun h => ?_, fun h => by rw [e.edge_side, e.edge_side, h]⟩
  unfold edge at h
  rw [e.tail_side, e.head_side, e.tail_side, e.head_side, Sym2.eq_iff] at h
  refine Sym2.eq_iff.2 (h.imp (fun h => ⟨?_, ?_⟩) fun h => ⟨?_, ?_⟩)
  all_goals first
    | exact e.injOn (mem_points _ _) (mem_points _ _) h.1
    | exact e.injOn (mem_points _ _) (mem_points _ _) h.2

/-- The sides along corresponding edges are as many. -/
theorem card_sidesAlong (s : Fin F.numTriangles × Fin 3) :
    (sidesAlong G.vertex (e.side s)).card = (sidesAlong F.vertex s).card := by
  rw [← Finset.card_map e.side.toEmbedding (s := sidesAlong F.vertex s)]
  congr 1
  ext s'
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  rw [← e.edge_side_eq_iff, Equiv.apply_symm_apply]

/-- Bindings correspond. -/
theorem isBinding_side (s : Fin F.numTriangles × Fin 3) :
    IsBinding G.vertex (e.side s) ↔ IsBinding F.vertex s := by
  unfold IsBinding
  rw [card_sidesAlong]

/-- Regular edges correspond. -/
theorem isRegular_side (s : Fin F.numTriangles × Fin 3) :
    Triangulation.IsRegular G.vertex (e.side s) ↔ Triangulation.IsRegular F.vertex s := by
  unfold Triangulation.IsRegular
  rw [card_sidesAlong]

/-- Boundary edges correspond. -/
theorem isBoundary_side (s : Fin F.numTriangles × Fin 3) :
    IsBoundary G.vertex (e.side s) ↔ IsBoundary F.vertex s := by
  unfold IsBoundary
  rw [card_sidesAlong]

/-- A relabelled foam is closed exactly when the foam is. -/
theorem isClosed_iff (e : F.Relabelling G) : G.IsClosed ↔ F.IsClosed := by
  unfold IsClosed
  rw [← e.side.forall_congr_right]
  simp only [isBoundary_side]

/-- Thick sides correspond. -/
theorem isThick_side (s : Fin F.numTriangles × Fin 3) :
    IsThick G.vertex G.prev (e.side s) ↔ IsThick F.vertex F.prev s := by
  have h : ∀ x y : Fin F.numTriangles × Fin 3,
      e.point (tail F.vertex x) = e.point (tail F.vertex y) ↔
        tail F.vertex x = tail F.vertex y := fun x y =>
    ⟨fun h => e.injOn (mem_points _ _) (mem_points _ _) h, congrArg _⟩
  unfold IsThick
  rw [e.isBinding_side, e.next_side, e.next_side, e.tail_side, e.tail_side, e.tail_side, ne_eq,
    ne_eq, h, h]

/-- Adjacency across regular edges corresponds. -/
theorem regularAdj_tri (t t' : Fin F.numTriangles) :
    RegularAdj G.vertex (e.tri t) (e.tri t') ↔ RegularAdj F.vertex t t' := by
  unfold RegularAdj
  rw [e.tri.injective.ne_iff]
  refine and_congr_right fun _ => ⟨fun ⟨k, k', h, hr⟩ => ?_, fun ⟨k, k', h, hr⟩ => ?_⟩
  · have hk : (e.tri t, k) = e.side (t, k - e.shift t) := by simp [side]
    have hk' : (e.tri t', k') = e.side (t', k' - e.shift t') := by simp [side]
    rw [hk, hk', e.edge_side_eq_iff] at h
    rw [hk, e.isRegular_side] at hr
    exact ⟨_, _, h, hr⟩
  · exact ⟨_, _, (e.edge_side_eq_iff (t, k) (t', k')).2 h, (e.isRegular_side (t, k)).2 hr⟩

/-- The bijection between the facets. -/
def facetEquiv : Facet F.vertex ≃ Facet G.vertex :=
  Quot.congr e.tri fun t t' => (e.regularAdj_tri t t').symm

/-- The facet of a renamed triangle. -/
theorem facet_tri (t : Fin F.numTriangles) :
    G.facet (e.tri t) = e.facetEquiv (F.facet t) :=
  rfl

/-- The thickness of a corresponding facet. -/
theorem thickness_facetEquiv (f : Facet F.vertex) :
    G.thickness (e.facetEquiv f) = F.thickness f := by
  induction f using Quot.inductionOn with
  | h t => exact e.thickness_eq t

variable (N : ℕ)

/-- The bijection between the colourings. -/
def colouringEquiv : Colouring N F ≃ Colouring N G where
  toFun c := ⟨fun f => c.1 (e.facetEquiv.symm f), fun f => by
      rw [c.2.1, ← e.thickness_facetEquiv, Equiv.apply_symm_apply], fun s hs => by
      obtain ⟨s, rfl⟩ := e.side.surjective s
      simp only [e.next_side, side_fst, facet_tri, Equiv.symm_apply_apply]
      exact c.2.2 s ((e.isThick_side s).1 hs)⟩
  invFun d := ⟨fun f => d.1 (e.facetEquiv f), fun f => by
      rw [d.2.1, e.thickness_facetEquiv], fun s hs => by
      have h := d.2.2 _ ((e.isThick_side s).2 hs)
      simp only [e.next_side, side_fst, facet_tri] at h
      exact h⟩
  left_inv c := Subtype.ext (funext fun f => congrArg c.1 (e.facetEquiv.symm_apply_apply f))
  right_inv d := Subtype.ext (funext fun f => congrArg d.1 (e.facetEquiv.apply_symm_apply f))

variable {N} (c : Colouring N F)

/-- Corresponding triangles have the same pigments. -/
theorem pigments_colouringEquiv (t : Fin F.numTriangles) :
    (e.colouringEquiv N c).pigments (e.tri t) = c.pigments t :=
  congrArg c.1 (e.facetEquiv.symm_apply_apply (F.facet t))

/-- The Euler characteristics of corresponding sets of triangles agree. -/
theorem eulerChar_map (A : Finset (Fin F.numTriangles)) :
    eulerChar G.vertex (A.map e.tri.toEmbedding) = eulerChar F.vertex A := by
  classical
  have hside : A.map e.tri.toEmbedding ×ˢ (Finset.univ : Finset (Fin 3)) =
      (A ×ˢ Finset.univ).map e.side.toEmbedding := by
    ext s
    simp only [Finset.mem_product, Finset.mem_map_equiv, Finset.mem_univ, and_true]
    rfl
  have h1 : ((A.map e.tri.toEmbedding ×ˢ Finset.univ).image fun s => tail G.vertex s).card =
      ((A ×ˢ Finset.univ).image fun s => tail F.vertex s).card := by
    rw [hside, Finset.map_eq_image, Finset.image_image,
      show (fun s => tail G.vertex s) ∘ e.side.toEmbedding = e.point ∘ tail F.vertex from
        funext e.tail_side, ← Finset.image_image]
    refine Finset.card_image_of_injOn fun x hx y hy h => e.injOn ?_ ?_ h
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx; exact mem_points _ _
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy; exact mem_points _ _
  have h2 : ((A.map e.tri.toEmbedding ×ˢ Finset.univ).image fun s => edge G.vertex s).card =
      ((A ×ˢ Finset.univ).image fun s => edge F.vertex s).card := by
    rw [hside, Finset.map_eq_image, Finset.image_image,
      show (fun s => edge G.vertex s) ∘ e.side.toEmbedding = Sym2.map e.point ∘ edge F.vertex from
        funext e.edge_side, ← Finset.image_image]
    refine Finset.card_image_of_injOn fun x hx y hy h => ?_
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.1 hy
    exact (e.edge_side_eq_iff s s').1 (by rw [e.edge_side, e.edge_side]; exact h)
  unfold eulerChar
  rw [h1, h2, Finset.card_map]

/-- The monochrome surfaces correspond. -/
theorem monochrome_colouringEquiv (i : Fin N) :
    (e.colouringEquiv N c).monochrome i = (c.monochrome i).map e.tri.toEmbedding := by
  ext t
  obtain ⟨t, rfl⟩ := e.tri.surjective t
  simp [Colouring.monochrome, pigments_colouringEquiv]

/-- The bichrome surfaces correspond. -/
theorem bichrome_colouringEquiv (i j : Fin N) :
    (e.colouringEquiv N c).bichrome i j = (c.bichrome i j).map e.tri.toEmbedding := by
  ext t
  obtain ⟨t, rfl⟩ := e.tri.surjective t
  simp [Colouring.bichrome, pigments_colouringEquiv]

/-- The sides of circles correspond. -/
theorem isCircleSide_side (i j : Fin N) (s : Fin F.numTriangles × Fin 3) :
    (e.colouringEquiv N c).IsCircleSide i j (e.side s) ↔ c.IsCircleSide i j s := by
  unfold Colouring.IsCircleSide
  rw [isThick_side]
  simp only [e.next_side, side_fst, pigments_colouringEquiv]

/-- The positive sides correspond. -/
theorem isPositiveSide_side (i j : Fin N) (s : Fin F.numTriangles × Fin 3) :
    (e.colouringEquiv N c).IsPositiveSide i j (e.side s) ↔ c.IsPositiveSide i j s := by
  unfold Colouring.IsPositiveSide
  simp only [e.next_side, side_fst, pigments_colouringEquiv]

/-- The circles through corresponding vertices correspond. -/
theorem reachable_point_iff (i j : Fin N) {u v : α} (hu : u ∈ (points F.vertex : Set α))
    (hv : v ∈ (points F.vertex : Set α)) :
    ((e.colouringEquiv N c).circleGraph i j).Reachable (e.point u) (e.point v) ↔
      (c.circleGraph i j).Reachable u v := by
  constructor
  · rintro ⟨p⟩
    suffices ∀ {x y}, ((e.colouringEquiv N c).circleGraph i j).Walk x y →
        ∀ u ∈ (points F.vertex : Set α), ∀ v ∈ (points F.vertex : Set α),
          e.point u = x → e.point v = y → (c.circleGraph i j).Reachable u v from
      this p u hu v hv rfl rfl
    intro x y p
    induction p with
    | nil => exact fun u hu v hv hx hy => by rw [e.injOn hu hv (hx.trans hy.symm)]
    | @cons x z y hxz p ih =>
      intro u hu v hv hx hy
      obtain ⟨⟨s, hs, hse⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hxz
      obtain ⟨s, rfl⟩ := e.side.surjective s
      rw [e.isCircleSide_side] at hs
      unfold edge at hse
      rw [e.tail_side, e.head_side, ← hx, Sym2.eq_iff] at hse
      have hne : tail F.vertex s ≠ head F.vertex s := fun h => by
        have := F.vertex_injective s.1 h
        omega
      have hadj : (c.circleGraph i j).Adj (tail F.vertex s) (head F.vertex s) :=
        (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨s, hs, rfl⟩, hne⟩
      rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl := e.injOn (mem_points _ _) hu h1
        exact hadj.reachable.trans (ih _ (mem_points _ _) v hv h2 hy)
      · obtain rfl := e.injOn (mem_points _ _) hu h2
        exact hadj.symm.reachable.trans (ih _ (mem_points _ _) v hv h1 hy)
  · rintro ⟨p⟩
    clear hu hv
    induction p with
    | nil => rfl
    | @cons x z y hxz p ih =>
      obtain ⟨⟨s, hs, hse⟩, hne⟩ := (SimpleGraph.fromEdgeSet_adj _).1 hxz
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
      refine (SimpleGraph.fromEdgeSet_adj _).2
        ⟨⟨e.side s, (e.isCircleSide_side c i j s).2 hs, ?_⟩, fun h => hne ?_⟩
      · rw [e.edge_side, hse]; rfl
      · unfold edge at hse
        rcases Sym2.eq_iff.1 hse with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;>
          exact e.injOn (mem_points _ _) (mem_points _ _) h

/-- The numbers of positive circles agree. -/
theorem positiveCircleCount_colouringEquiv (i j : Fin N) :
    (e.colouringEquiv N c).positiveCircleCount i j = c.positiveCircleCount i j := by
  have hreach : ∀ s s', (((e.colouringEquiv N c).circleGraph i j).connectedComponentMk
      (tail G.vertex (e.side s)) = ((e.colouringEquiv N c).circleGraph i j).connectedComponentMk
      (tail G.vertex (e.side s'))) ↔ (c.circleGraph i j).connectedComponentMk (tail F.vertex s) =
      (c.circleGraph i j).connectedComponentMk (tail F.vertex s') := fun s s' => by
    rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq, e.tail_side,
      e.tail_side]
    exact e.reachable_point_iff c i j (mem_points _ _) (mem_points _ _)
  unfold Colouring.positiveCircleCount
  refine (Set.ncard_congr (fun C hC => ((e.colouringEquiv N c).circleGraph i j).connectedComponentMk
    (tail G.vertex (e.side hC.1.choose))) (fun C hC => ?_) (fun C C' hC hC' he => ?_)
    fun D hD => ?_).symm
  · obtain ⟨hs, hCs⟩ := hC.1.choose_spec
    refine ⟨⟨_, (e.isCircleSide_side c i j _).2 hs, rfl⟩, fun r hr hrC => ?_⟩
    obtain ⟨r, rfl⟩ := e.side.surjective r
    rw [e.isPositiveSide_side]
    exact hC.2 r ((e.isCircleSide_side c i j r).1 hr) (((hreach _ _).1 hrC).trans hCs)
  · rw [← hC.1.choose_spec.2, ← hC'.1.choose_spec.2]
    exact (hreach _ _).1 he
  · obtain ⟨⟨r, hr, rfl⟩, hpos⟩ := hD
    obtain ⟨r, rfl⟩ := e.side.surjective r
    have hr' := (e.isCircleSide_side c i j r).1 hr
    refine ⟨(c.circleGraph i j).connectedComponentMk (tail F.vertex r),
      ⟨⟨r, hr', rfl⟩, fun s hs hsC => ?_⟩, ?_⟩
    · rw [← e.isPositiveSide_side c]
      exact hpos _ ((e.isCircleSide_side c i j s).2 hs) ((hreach s r).2 hsC)
    · exact (hreach _ _).2 (Exists.choose_spec (⟨r, hr', rfl⟩ :
        ∃ s, c.IsCircleSide i j s ∧ (c.circleGraph i j).connectedComponentMk (tail F.vertex s) =
          (c.circleGraph i j).connectedComponentMk (tail F.vertex r))).2

/-- The signs agree. -/
theorem sign_colouringEquiv : (e.colouringEquiv N c).sign = c.sign := by
  simp only [Colouring.sign, monochrome_colouringEquiv, eulerChar_map,
    positiveCircleCount_colouringEquiv]

/-- The denominators agree. -/
theorem denominator_colouringEquiv : (e.colouringEquiv N c).denominator = c.denominator := by
  simp only [Colouring.denominator, bichrome_colouringEquiv, eulerChar_map]

/-- Relabelled foams whose decorations give the same products on corresponding colourings have
the same evaluation. -/
theorem evaluation_eq_of_numerator {F : DecoratedFoam α} {G : DecoratedFoam β}
    (e : F.toFoam.Relabelling G.toFoam) (N : ℕ)
    (hnum : ∀ c, G.numerator (e.colouringEquiv N c) = F.numerator c) :
    G.evaluation N = F.evaluation N := by
  unfold DecoratedFoam.evaluation
  rw [← (e.colouringEquiv N).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold DecoratedFoam.colourValue
  rw [hnum, sign_colouringEquiv, denominator_colouringEquiv]

/-- Relabelled foams with the same decorations have the same evaluation. -/
theorem evaluation_eq {F : DecoratedFoam α} {G : DecoratedFoam β}
    (e : F.toFoam.Relabelling G.toFoam) (N : ℕ)
    (hdec : ∀ f, (G.decoration (e.facetEquiv f)).1 =
      MvPolynomial.rename (Fin.cast (e.thickness_facetEquiv f).symm) (F.decoration f).1) :
    G.evaluation N = F.evaluation N := by
  refine evaluation_eq_of_numerator e N fun c => ?_
  let _ : Fintype (Facet F.vertex) := Fintype.ofFinite _
  let _ : Fintype (Facet G.vertex) := Fintype.ofFinite _
  have key : ∀ (s s' : Finset (Fin N)) {l l' : ℕ} (hs : s.card = l) (hs' : s'.card = l')
      (hl : l = l') (_ : s = s') (p : MvPolynomial (Fin l) ℤ),
      MvPolynomial.rename (s'.orderEmbOfFin hs') (MvPolynomial.rename (Fin.cast hl) p) =
        MvPolynomial.rename (s.orderEmbOfFin hs) p := by
    intro s s' l l' hs hs' hl he p
    subst hl he
    simp
  show ∏ f, MvPolynomial.rename _ _ = ∏ f, MvPolynomial.rename _ _
  rw [← e.facetEquiv.prod_comp]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [hdec f]
  exact key _ _ _ _ _ (congrArg c.1 (e.facetEquiv.symm_apply_apply f)).symm _

end Relabelling

end Foam

end GlFoam
