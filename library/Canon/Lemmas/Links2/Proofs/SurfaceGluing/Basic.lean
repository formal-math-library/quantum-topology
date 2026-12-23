/-
Surfaces glued from pieces, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Induced
import Canon.Lemmas.Manifold.HalfSpaceInverse
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.CutBands
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Twist
import Canon.Published2.SurfaceGluing

/-!
# Surfaces glued from pieces

The proofs cut a marked surface along disjoint ideal arcs: `Canon.SurfaceGluing` lists the arcs, the
pieces and the projections of the pieces to the surface, over each point of an arc lie two points of
the pieces, both on the boundary, and over every other point lies one.  Officially,
`Published2.SurfaceGluing.IsGluing` says which boundary edges of the pieces are glued to each other.

The two notions agree when the pieces are punctured bordered surfaces, which is part of the official
one.  An official gluing whose glued edges run along given ideal arcs is a gluing of the proofs, and
every gluing of the proofs with such pieces arises in this way: over each arc lie exactly two
boundary edges of the pieces.

## Main results

* `Published2.Links.SurfaceGluing.ofIsGluing`: an official gluing, as a gluing of the proofs.
* `Published2.Links.SurfaceGluing.exists_eq_ofIsGluing`: every gluing of the proofs with punctured
  bordered pieces is of this kind.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SurfaceGluing

variable {S : Canon.MarkedSurface} {n m : ℕ} {M : Fin n → Canon.MarkedSurface}
  {pr : (Σ k, (M k).punctured) → S.punctured} {a b : Fin m → Set (Σ k, (M k).punctured)}

section Edges

variable (h : SurfaceGluing.IsGluing
  (fun k => Manifold.Orientation.ofOther (M k).puncturedOrientation)
  (Manifold.Orientation.ofOther S.puncturedOrientation) a b pr)
include h

/-- The glued edges are boundary edges. -/
private theorem exists_edge (e : Fin m ⊕ Fin m) : ∃ i, ∃ x ∈ (𝓡∂ 2).boundary (M i).punctured,
    Sum.elim a b e = Sigma.mk i '' connectedComponentIn ((𝓡∂ 2).boundary (M i).punctured) x := by
  rcases e with k | k
  exacts [h.left_edge k, h.right_edge k]

/-- The points of the glued edges are boundary points. -/
private theorem isBoundaryPoint {e : Fin m ⊕ Fin m} {x : Σ k, (M k).punctured}
    (hx : x ∈ Sum.elim a b e) : (𝓡∂ 2).IsBoundaryPoint x.2 := by
  obtain ⟨i, y, -, he⟩ := exists_edge h e
  obtain ⟨z, hz, rfl⟩ := he ▸ hx
  exact connectedComponentIn_subset ((𝓡∂ 2).boundary (M i).punctured) y hz

/-- Every point belongs to one edge at most. -/
private theorem eq_of_mem {e e' : Fin m ⊕ Fin m} {x : Σ k, (M k).punctured}
    (hx : x ∈ Sum.elim a b e) (hx' : x ∈ Sum.elim a b e') : e = e' := by
  refine h.injective ?_
  obtain ⟨i, y, -, he⟩ := exists_edge h e
  obtain ⟨j, z, -, he'⟩ := exists_edge h e'
  obtain ⟨u, hu, rfl⟩ := he ▸ hx
  obtain ⟨v, hv, huv⟩ := he' ▸ hx'
  cases huv
  rw [he, he', connectedComponentIn_eq hu, connectedComponentIn_eq hv]

/-- A point that is identified with a point of an edge lies on the other edge of the pair. -/
private theorem eq_or_mem_swap {e : Fin m ⊕ Fin m} {x y : Σ k, (M k).punctured}
    (hx : x ∈ Sum.elim a b e) (hxy : pr x = pr y) : x = y ∨ y ∈ Sum.elim a b e.swap := by
  refine (h.eq_or_mem x y hxy).imp_right ?_
  rintro ⟨k, ⟨hx', hy⟩ | ⟨hx', hy⟩⟩
  · obtain rfl := eq_of_mem h hx (e' := Sum.inl k) hx'
    exact hy
  · obtain rfl := eq_of_mem h hx (e' := Sum.inr k) hx'
    exact hy

/-- The glued edges lie in the interior of the glued surface. -/
private theorem isInteriorPoint {i : Fin m} {x : Σ k, (M k).punctured} (hx : x ∈ a i) :
    (𝓡∂ 2).IsInteriorPoint (pr x) := by
  obtain ⟨y, hy, hyx⟩ : pr x ∈ pr '' b i := h.image_eq i ▸ mem_image_of_mem pr hx
  by_contra hp
  replace hp : (𝓡∂ 2).IsBoundaryPoint (pr x) :=
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_left hp
  have hne : x ≠ y := by
    rintro rfl
    exact Sum.inl_ne_inr (eq_of_mem h (e := Sum.inl i) (e' := Sum.inr i) hx hy)
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  have key (z : Σ k, (M k).punctured) (hz : (𝓡∂ 2).IsBoundaryPoint z.2) (hzx : pr z = pr x)
      {W : Set (Σ k, (M k).punctured)} (hW : IsOpen W) (hzW : z ∈ W) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (extChartAt (𝓡∂ 2) (pr x)).symm
        (extChartAt (𝓡∂ 2) (pr x) (pr x) + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈
          pr '' (W ∩ {w | (𝓡∂ 2).IsInteriorPoint w.2}) := by
    rw [← hzx] at hp ⊢
    refine (Manifold.HalfSpace.eventually_mem_image_interior (k := ∞) (by simp)
      (f := fun w => pr ⟨z.1, w⟩) ((h.contMDiff z.1).contMDiffAt.of_le (by simp))
      ((Manifold.Orientation.preserves_ofOther_iff _ _ _).1 (h.preserves z.1) z.2).bijective hz hp
      ((hW.preimage continuous_sigmaMk).mem_nhds hzW)).mono ?_
    rintro t ⟨w, ⟨hwW, hw⟩, hwt⟩
    exact ⟨⟨z.1, w⟩, ⟨hwW, hw⟩, hwt⟩
  obtain ⟨t, ⟨x', ⟨hxU', hx'⟩, hxt⟩, y', ⟨hyV', -⟩, hyt⟩ :=
    ((key x (isBoundaryPoint h (e := Sum.inl i) hx) rfl hU hxU).and
      (key y (isBoundaryPoint h (e := Sum.inr i) hy) hyx hV hyV)).exists
  refine disjoint_left.1 hUV hxU' ?_
  suffices x' = y' from this ▸ hyV'
  refine (h.eq_or_mem x' y' (hxt.trans hyt.symm)).resolve_right ?_
  have hint {e} (hxe : x' ∈ Sum.elim a b e) : False :=
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx' (isBoundaryPoint h hxe)
  rintro ⟨k, ⟨hk, -⟩ | ⟨hk, -⟩⟩
  exacts [hint (e := Sum.inl k) hk, hint (e := Sum.inr k) hk]

end Edges

/-- **An official gluing as a gluing of the proofs.**  The pieces are marked surfaces without their
marked points, and the glued edges run along the ideal arcs `c i` of the glued surface. -/
def ofIsGluing (c : Fin m → Canon.IdealArc S)
    (h : SurfaceGluing.IsGluing (fun k => Manifold.Orientation.ofOther (M k).puncturedOrientation)
      (Manifold.Orientation.ofOther S.puncturedOrientation) a b pr)
    (hc : ∀ i, (fun x => (pr x : S.carrier)) '' a i = (c i).inner) : Canon.SurfaceGluing S where
  numPieces := n
  piece := M
  numCuts := m
  cutArc := c
  cutArc_isInterior i := by
    rw [Canon.IdealArc.IsInterior, ← hc]
    rintro _ ⟨x, hx, rfl⟩
    exact ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.1 (isInteriorPoint h hx)
  cutArc_disjoint i j hij := by
    change Disjoint (c i).inner (c j).inner
    rw [← hc, ← hc]
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rcases eq_or_mem_swap h (e := Sum.inl i) hx (Subtype.ext hxy.symm) with rfl | hy'
    · exact hij (Sum.inl_injective (eq_of_mem h (e := Sum.inl i) (e' := Sum.inl j) hx hy))
    · exact Sum.inr_ne_inl (eq_of_mem h (e := Sum.inr i) (e' := Sum.inl j) hy' hy)
  proj k x := pr ⟨k, x⟩
  proj_contMDiff := h.contMDiff
  proj_orientation k := (Manifold.Orientation.preserves_ofOther_iff _ _ _).1 (h.preserves k)
  isQuotientMap := h.isQuotientMap
  injective_off_cut x y hxy hx := by
    refine (h.eq_or_mem x y hxy).resolve_right ?_
    rintro ⟨k, ⟨hx', -⟩ | ⟨-, hy⟩⟩
    · exact hx k (hc k ▸ ⟨x, hx', rfl⟩)
    · exact hx k (hc k ▸ ⟨y, hy, congrArg Subtype.val hxy.symm⟩)
  fibre_cut := by
    rintro y ⟨i, hi⟩
    obtain ⟨x, hx, hxy⟩ := (hc i).symm ▸ hi
    obtain ⟨x', hx', hxx'⟩ : pr x ∈ pr '' b i := h.image_eq i ▸ mem_image_of_mem pr hx
    obtain rfl : pr x = y := Subtype.ext hxy
    have hne : x ≠ x' := by
      rintro rfl
      exact Sum.inl_ne_inr (eq_of_mem h (e := Sum.inl i) (e' := Sum.inr i) hx hx')
    have hset (z : Σ k, (M k).punctured) (hz : pr z = pr x) : z = x ∨ z = x' := by
      refine (eq_or_mem_swap h (e := Sum.inl i) hx hz.symm).imp Eq.symm fun hz' => ?_
      refine ((eq_or_mem_swap h hz' (hz.trans hxx'.symm)).resolve_right fun hx'' => ?_)
      exact Sum.inl_ne_inr (eq_of_mem h (e := Sum.inl i) (e' := Sum.inr i) hx'' hx')
    refine ⟨Set.ncard_eq_two.2 ⟨x, x', hne, Set.ext fun z => ⟨hset z, ?_⟩⟩, fun z hz => ?_⟩
    · rintro (rfl | rfl)
      exacts [rfl, hxx']
    · refine (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 ?_
      rcases hset z hz with rfl | rfl
      exacts [isBoundaryPoint h (e := Sum.inl i) hx, isBoundaryPoint h (e := Sum.inr i) hx']

/-- A marked surface that is punctured bordered in the sense of the proofs is so officially. -/
private theorem isPuncturedBordered {M : Canon.MarkedSurface} (hM : M.IsPuncturedBordered) :
    Surface.IsPuncturedBordered (Manifold.Orientation.ofOther M.puncturedOrientation) :=
  ⟨M, inferInstance, inferInstance, inferInstance, Manifold.Orientation.ofOther M.orientation,
    M.marked, M.punctured, Diffeomorph.refl _ _ _, inferInstance, inferInstance,
    M.marked.finite_toSet, hM.1, fun y hy => (hM.2 y hy).imp fun _ h => ⟨h.2, h.1⟩, rfl,
    (Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (M.orientation.isOrientationPreserving_restrict M.punctured)⟩

section Sides

open Canon.Skein

variable {G : Canon.SurfaceGluing S} {β : LevelBand S.punctured} (B : BandSides G β)

/-- The boundary edge of a piece on one side of a cut. -/
private def edge (s : Bool) : Set (Σ k, (G.piece k).punctured) :=
  Sigma.mk (B.piece s) '' connectedComponentIn
    ((𝓡∂ 2).boundary (G.piece (B.piece s)).punctured) (B.chart s (edgePoint 0))

/-- The points of the edge on one side of a cut. -/
private theorem mem_edge {s : Bool} {x : Σ k, (G.piece k).punctured} :
    x ∈ edge B s ↔ ∃ v, ⟨B.piece s, B.chart s (edgePoint v)⟩ = x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv⟩ := (B.positive s).eq_edgePoint
      (connectedComponentIn_subset ((𝓡∂ 2).boundary (G.piece (B.piece s)).punctured) _ hy)
      (B.mem_range_of_sameBoundaryEdge hy)
    exact ⟨v, congrArg (Sigma.mk _) hv⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, (B.positive s).sameBoundaryEdge_edgePoint 0 v, rfl⟩

/-- The projection of the edge on one side of a cut, in the coordinate of the cut. -/
private theorem proj_edge (s : Bool) (v : ℝ) :
    G.proj (B.piece s) (B.chart s (edgePoint v)) = β.toFun (0, sideSign s * B.sign * v) := by
  rw [B.proj_chart s, sideCoord, edgePoint_val]
  simp

/-- The edges on both sides of a cut lie over the cut. -/
private theorem image_edge (s : Bool) :
    (fun x : Σ k, (G.piece k).punctured => G.proj x.1 x.2) '' edge B s = β.strip 0 0 := by
  have hs : sideSign s * B.sign * (sideSign s * B.sign) = 1 := by
    linear_combination B.sign * B.sign * sideSign_mul_self s + B.sign_sq
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, rfl⟩ := (mem_edge B).1 hx
    exact ⟨_, ⟨⟨le_rfl, le_rfl⟩, trivial⟩, (proj_edge B s v).symm⟩
  · rintro ⟨⟨t, v⟩, ⟨⟨ht, ht'⟩, -⟩, rfl⟩
    obtain rfl : t = 0 := le_antisymm ht' ht
    refine ⟨_, (mem_edge B).2 ⟨sideSign s * B.sign * v, rfl⟩, (proj_edge B s _).trans ?_⟩
    rw [← mul_assoc, hs, one_mul]

/-- Only the two edges lie over a cut. -/
private theorem exists_mem_edge {x : Σ k, (G.piece k).punctured}
    (hx : G.proj x.1 x.2 ∈ β.strip 0 0) (hb : (𝓡∂ 2).IsBoundaryPoint x.2) :
    ∃ s, x ∈ edge B s := by
  obtain ⟨s, p, rfl⟩ := B.exists_chart x (β.strip_subset_range 0 0 hx)
  obtain ⟨v, hv⟩ := (B.positive s).eq_edgePoint hb (mem_range_self p)
  exact ⟨s, (mem_edge B).2 ⟨v, congrArg (Sigma.mk _) hv⟩⟩

/-- The two edges over a cut are disjoint. -/
private theorem eq_of_mem_edge {s s' : Bool} {x : Σ k, (G.piece k).punctured}
    (h : x ∈ edge B s) (h' : x ∈ edge B s') : s = s' := by
  obtain ⟨v, rfl⟩ := (mem_edge B).1 h
  obtain ⟨v', hv⟩ := (mem_edge B).1 h'
  by_contra hs
  obtain rfl : s' = !s := by cases s <;> cases s' <;> simp_all
  exact B.apart s _ _ hv.symm

/-- The projection is injective on each of the two edges. -/
private theorem injOn_edge (s : Bool) :
    InjOn (fun x : Σ k, (G.piece k).punctured => G.proj x.1 x.2) (edge B s) := by
  intro x hx y hy hxy
  obtain ⟨v, rfl⟩ := (mem_edge B).1 hx
  obtain ⟨v', rfl⟩ := (mem_edge B).1 hy
  have hv := congrArg Prod.snd (β.isOpenEmbedding.injective
    ((proj_edge B s v).symm.trans (hxy.trans (proj_edge B s v'))))
  have hs : sideSign s * B.sign ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one (sideSign_mul_self s))
      (left_ne_zero_of_mul_eq_one B.sign_sq)
  rw [mul_left_cancel₀ hs hv]

end Sides

open Canon.Skein in
/-- **Gluings of surfaces agree.**  Every gluing of the proofs whose pieces are punctured bordered
surfaces is an official gluing, along the two boundary edges over each of its arcs. -/
theorem exists_eq_ofIsGluing (G : Canon.SurfaceGluing S)
    (hG : ∀ k, (G.piece k).IsPuncturedBordered) :
    ∃ (a b : Fin G.numCuts → Set (Σ k, (G.piece k).punctured))
      (h : SurfaceGluing.IsGluing
        (fun k => Manifold.Orientation.ofOther (G.piece k).puncturedOrientation)
        (Manifold.Orientation.ofOther S.puncturedOrientation) a b fun x => G.proj x.1 x.2)
      (hc : ∀ i, (fun x => (G.proj x.1 x.2 : S.carrier)) '' a i = (G.cutArc i).inner),
      ofIsGluing G.cutArc h hc = G := by
  obtain ⟨β, hβ, hzero⟩ := G.exists_levelBands
  have hoff := G.mem_offCut_of_cutBands hzero
  have B (c) : BandSides G (β c) := (exists_bandSides G (β c)
    (fun q hq => G.toFun_mem_offCut hβ hoff hq)
    fun t ht => ht c ((hzero c).subset ⟨_, ⟨⟨le_rfl, le_rfl⟩, trivial⟩, rfl⟩)).some
  have hedge (c s c' s') (h : edge (B c) s = edge (B c') s') : c = c' ∧ s = s' := by
    have hx : (⟨_, (B c).chart s (edgePoint 0)⟩ : Σ k, (G.piece k).punctured) ∈ edge (B c) s :=
      (mem_edge (B c)).2 ⟨0, rfl⟩
    obtain rfl : c = c' := by
      by_contra hcc
      exact disjoint_left.1 (hβ hcc)
        ((β c).strip_subset_range 0 0 ((image_edge (B c) s).subset ⟨_, hx, rfl⟩))
        ((β c').strip_subset_range 0 0 ((image_edge (B c') s').subset ⟨_, h ▸ hx, rfl⟩))
    exact ⟨rfl, eq_of_mem_edge (B c) hx (h ▸ hx)⟩
  refine ⟨fun c => edge (B c) true, fun c => edge (B c) false,
    { finite_pieces := inferInstance
      isPuncturedBordered := fun k => isPuncturedBordered (hG k)
      left_edge := fun c => ⟨_, _, ((B c).positive true).isBoundaryPoint_edgePoint 0, rfl⟩
      right_edge := fun c => ⟨_, _, ((B c).positive false).isBoundaryPoint_edgePoint 0, rfl⟩
      injective := ?_
      contMDiff := G.proj_contMDiff
      preserves := fun k => (Manifold.Orientation.preserves_ofOther_iff _ _ _).2
        (G.proj_orientation k)
      isQuotientMap := G.isQuotientMap
      image_eq := fun c => (image_edge (B c) true).trans (image_edge (B c) false).symm
      eq_or_mem := fun x y hxy => ?_ }, fun c => ?_, rfl⟩
  · rintro (c | c) (c' | c') h
    exacts [congrArg Sum.inl (hedge _ _ _ _ h).1, absurd (hedge _ _ _ _ h).2 (by simp),
      absurd (hedge _ _ _ _ h).2 (by simp), congrArg Sum.inr (hedge _ _ _ _ h).1]
  · by_cases hx : G.proj x.1 x.2 ∈ G.offCut
    · exact Or.inl (G.eq_of_proj_eq hxy hx)
    obtain ⟨c, hc⟩ : ∃ c, G.proj x.1 x.2 ∈ (β c).strip 0 0 := by
      by_contra! hc
      exact hx (hoff _ hc)
    have hb := (G.fibre_cut _ ⟨c, (hzero c).subset hc⟩).2
    obtain ⟨s, hs⟩ := exists_mem_edge (B c) hc
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb x rfl))
    obtain ⟨s', hs'⟩ := exists_mem_edge (B c) (x := y) (hxy ▸ hc)
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb y hxy.symm))
    cases s <;> cases s'
    exacts [Or.inl (injOn_edge (B c) false hs hs' hxy), Or.inr ⟨c, Or.inr ⟨hs, hs'⟩⟩,
      Or.inr ⟨c, Or.inl ⟨hs, hs'⟩⟩, Or.inl (injOn_edge (B c) true hs hs' hxy)]
  · rw [← image_image (Subtype.val : S.punctured → S.carrier)
      (fun x : Σ k, (G.piece k).punctured => G.proj x.1 x.2), image_edge, hzero]
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨_, (G.cutArc c).notMem_marked t ht⟩, rfl⟩

end Published2.Links.SurfaceGluing
