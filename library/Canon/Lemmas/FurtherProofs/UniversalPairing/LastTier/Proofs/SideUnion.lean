/-
The marks of a union of two three-manifolds, on the tree of their common surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.LiveTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.VisibleTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.SideMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamGlue
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel

/-!
# The marks of a union and of its two parts

The group of a union of two three-manifolds acts on the tree of their common surface.  The marks of
a part are those that are visible at the vertex of this part, and a mark that is visible at both
ends of an edge belongs to a component of the surface.  So equivariant maps on the marks of the two
parts are glued, and the marks of the union live on subtrees.

## Main results

* `UniversalPairing.stabilizer_leftVertex_inf`: the stabiliser of an edge of the tree.
* `UniversalPairing.isMarkedUnion_sideMarks`: the marks of a union and of its two parts.
* `UniversalPairing.existsUnique_sideMark`: gluing of equivariant maps.
* `UniversalPairing.liveTree`: the tree of the surface, with the subtrees of the marks.
-/

open scoped Manifold
open Function Set MulAction FiniteGauge BordismB FieldTheoryResults.UniversalPairing FundamentalGroup Topology
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece)

noncomputable section

namespace UniversalPairing

/-- Visibility is equivariant. -/
theorem Mark.IsVisibleIn.smul {Γ V : Type} [Group Γ] [MulAction Γ V] {w : Mark Γ} {v : V}
    (h : w.IsVisibleIn (stabilizer Γ v)) (g : Γ) :
    (w.map (MulAut.conj g)).IsVisibleIn (stabilizer Γ (g • v)) := by
  have h1 := (isVisible_footprint_iff (stabilizer Γ v).subtype_injective).2
    ((stabilizer Γ v).range_subtype.symm ▸ h)
  rw [← footprint_map (MulAut.conj g), isVisible_footprint_iff
    ((MulAut.conj g).injective.comp (stabilizer Γ v).subtype_injective), MonoidHom.range_comp,
    Subgroup.range_subtype] at h1
  rwa [stabilizer_smul_eq_stabilizer_map_conj]

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {x y : Bool}
  {a' : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {b' : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold 3}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}
  (h : (A x).IsUnionAlong (A y) a' b' X i j)

section Vertices

/-- The vertex of the first part in the tree of a union. -/
abbrev leftVertex (p : (A x).carrier) : Piece (unionLeft h p) (range (unionLeft h)) ⊕
    Piece (unionLeft h p) (range (unionRight h)) :=
  .inl (Piece.of (mem_range_self p) (qmk (.refl (unionLeft h p))))

/-- The vertices of the second part in the tree of a union. -/
abbrev rightVertex {p : (A x).carrier} {q : (A y).carrier}
    (κ : Path (unionLeft h p) (unionRight h q)) : Piece (unionLeft h p) (range (unionLeft h)) ⊕
      Piece (unionLeft h p) (range (unionRight h)) :=
  .inr (Piece.of (mem_range_self q) (qmk κ))

theorem stabilizer_leftVertex (p : (A x).carrier) :
    stabilizer _ (leftVertex h p) = (FundamentalGroup.map (unionLeft h) p).range := by
  have h1 := stabilizer_of_range
    (h.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding (f := unionLeft h) p (.refl _)
  rw [mulEquivOfPath_refl] at h1
  exact (Subgroup.ext fun _ => Sum.inl_injective.eq_iff).trans h1

theorem stabilizer_rightVertex {p : (A x).carrier} {q : (A y).carrier}
    (κ : Path (unionLeft h p) (unionRight h q)) :
    stabilizer _ (rightVertex h κ) = ((fundamentalGroupMulEquivOfPath κ).symm.toMonoidHom.comp
      (FundamentalGroup.map (unionRight h) q)).range :=
  (Subgroup.ext fun _ => Sum.inr_injective.eq_iff).trans (stabilizer_of_range
    (h.2.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.2.1).isEmbedding (f := unionRight h) q κ)

variable {h}

/-- The pieces over the first part are the translates of its vertex. -/
theorem exists_smul_leftVertex [ConnectedSpace (A x).carrier] {p : (A x).carrier}
    (v : Piece (unionLeft h p) (range (unionLeft h))) :
    ∃ γ : FundamentalGroup X.carrier (unionLeft h p), γ • leftVertex h p = .inl v := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (A x).carrier
  have : PathConnectedSpace (A x).carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨c, rfl⟩ := exists_of_range p v
  exact (exists_smul_of (mem_range_self p) _ c).imp fun γ => congrArg Sum.inl

/-- The pieces over the second part are its vertices. -/
theorem exists_rightVertex_eq [ConnectedSpace (A y).carrier] {p : (A x).carrier}
    (q : (A y).carrier) (v : Piece (unionLeft h p) (range (unionRight h))) :
    ∃ κ : Path (unionLeft h p) (unionRight h q), rightVertex h κ = .inr v := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) (A y).carrier
  have : PathConnectedSpace (A y).carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨c, rfl⟩ := exists_of_range q v
  induction c using Path.Homotopic.Quotient.ind with
  | mk κ => exact ⟨κ, rfl⟩

/-- The edges from the vertex of the first part lead to the vertices of the second part. -/
theorem edgeLeft_of {p : (A x).carrier} {q : (A y).carrier} {s : S.carrier}
    (γ : Path p (boundaryInclusion (A x) s)) (δ : Path q (boundaryInclusion (A y) s)) :
    edgeLeft h (.refl _) (Piece.of (mem_range_self s) (qmk γ)) =
      rightVertex h (seamPath (unionLeft_boundary h) γ δ) := by
  refine congrArg Sum.inr (Eq.symm ?_)
  refine (Piece.of_trans ((unionLeft_mem_range h).2 (mem_range_self s)) (mem_range_self q)
    (qmk (γ.map (unionLeft h).continuous)) ((δ.symm.map (unionRight h).continuous).cast
      (unionLeft_boundary h s) rfl) fun t => mem_range_self (δ.symm t)).trans
        (congrArg (Piece.of _) ?_)
  exact (Path.Homotopic.Quotient.refl_trans _).symm

variable [ConnectedSpace X.carrier]
  (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))
include hinj

/-- The first part of a union is the model of its vertex. -/
theorem isVertexModel_leftVertex {p : (A x).carrier} :
    IsVertexModel (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h p))
      (leftVertex h p) (FundamentalGroup.map (unionLeft h) p) (edgeLeft h (.refl _)) := by
  have hp : peripheral (unionLeft h) (Path.refl (unionLeft h p)) =
      FundamentalGroup.map (unionLeft h) p := by
    rw [peripheral, mulEquivOfPath_refl]
    rfl
  exact hp ▸ isVertexModel_left h (hinj x) (hinj y) (.refl _)

section Edge

variable {p : (A x).carrier} {q : (A y).carrier} {s : S.carrier}
  (γ : Path p (boundaryInclusion (A x) s)) (δ : Path q (boundaryInclusion (A y) s))

theorem adj_leftVertex : (seamGraph (range (unionLeft h)) (range (unionRight h)) _).Adj
    (leftVertex h p) (rightVertex h (seamPath (unionLeft_boundary h) γ δ)) :=
  edgeLeft_of γ δ ▸ (isVertexModel_leftVertex hinj).adj _

/-- **The stabiliser of an edge** of the tree of a union is the group of a component of the
surface. -/
theorem stabilizer_leftVertex_inf :
    stabilizer (FundamentalGroup X.carrier (unionLeft h p)) (leftVertex h p) ⊓
      stabilizer _ (rightVertex h (seamPath (unionLeft_boundary h) γ δ)) =
      ((FundamentalGroup.map (unionLeft h) p).comp
        (peripheral (boundaryInclusion (A x)) γ)).range := by
  have hm := isVertexModel_leftVertex (h := h) hinj (p := p)
  have h1 := hm.comap_stabilizer (Piece.of (mem_range_self s) (qmk γ))
  rw [edgeLeft_of γ δ, stabilizer_of_range (A x).isBoundary_boundaryMap.2.1] at h1
  change _ = (peripheral (boundaryInclusion (A x)) γ).range at h1
  rw [MonoidHom.range_comp, ← h1, Subgroup.map_comap_eq, hm.range_eq]

end Edge

/-- The neighbours of the vertex of the first part. -/
theorem exists_smul_rightVertex {a : ∀ x, (A x).carrier}
    (g : ∀ x (k : ConnectedComponents S.carrier),
      Path (a x) (boundaryInclusion (A x) (Quotient.out k))) {v}
    (hv : (seamGraph (range (unionLeft h)) (range (unionRight h)) _).Adj (leftVertex h (a x)) v) :
    ∃ γ k, v = FundamentalGroup.map (unionLeft h) (a x) γ •
      rightVertex h (seamPath (unionLeft_boundary h) (g x k) (g y k)) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have hm := isVertexModel_leftVertex (h := h) hinj (p := a x)
  obtain ⟨e, rfl⟩ := hm.adj_iff.1 hv
  obtain ⟨_, ⟨s, rfl⟩, c, rfl⟩ := e.exists_of
  obtain ⟨η⟩ : Joined (Quotient.out (s : ConnectedComponents S.carrier)) s :=
    (connectedComponent_eq_iff_joined _ _).1 (ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _))
  obtain ⟨γ, hγ⟩ := exists_smul_of (mem_range_self (f := boundaryInclusion (A x)) _)
    (qmk (g x (s : ConnectedComponents S.carrier)))
    (c.trans (qmk (η.symm.map (boundaryInclusion (A x)).continuous)))
  refine ⟨γ, s, ?_⟩
  rw [← of_range_trans c η.symm, ← hγ, hm.smul_edge, edgeLeft_of _ (g y s)]

end Vertices

section Marks

variable {a : ∀ x, (A x).carrier} (g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))) (hA : MarksAgree A)
  (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))

/-- The mark of a part with a visible footprint on a component of the boundary. -/
def seamMark (x : Bool) (k : ConnectedComponents S.carrier) (u : seamMarks g k) : sideMarks a x :=
  ⟨(existsUnique_sideMarks g hA hinj u x).exists.choose,
    (existsUnique_sideMarks g hA hinj u x).exists.choose_spec.1⟩

theorem comap_seamMark (x : Bool) (k : ConnectedComponents S.carrier) (u : seamMarks g k) :
    (seamMark g hA hinj x k u).1.comap (peripheral (boundaryInclusion (A x)) (g x k)) = u.1 :=
  (existsUnique_sideMarks g hA hinj u x).exists.choose_spec.2

/-- The marks of the first part of a union are those that are visible at its vertex. -/
theorem isVisibleIn_leftVertex {w : Mark (FundamentalGroup X.carrier (unionLeft h (a x)))} :
    w.IsVisibleIn (stabilizer _ (leftVertex h (a x))) ↔
      w ∈ range (sideMark hA (isPart_left h)) := by
  rw [stabilizer_leftVertex, ← Mark.isVisible_footprint_iff (hA.injective_map (isPart_left h) _)]
  exact ⟨fun hw => ⟨⟨_, hw, X, _, isPart_left h, w, rfl⟩, (eq_sideMark hA _ rfl).symm⟩,
    fun ⟨t, ht⟩ => ht ▸ (footprint_sideMark hA (isPart_left h) t).symm ▸ t.2.1⟩

/-- The marks of the second part of a union are those that are visible at its vertices. -/
theorem isVisibleIn_rightVertex (κ : Path (unionLeft h (a x)) (unionRight h (a y)))
    {w : Mark (FundamentalGroup X.carrier (unionLeft h (a x)))} :
    w.IsVisibleIn (stabilizer _ (rightVertex h κ)) ↔
      w.map (fundamentalGroupMulEquivOfPath κ) ∈ range (sideMark hA (isPart_right h)) := by
  have hf : (w.map (fundamentalGroupMulEquivOfPath κ)).footprint
      (FundamentalGroup.map (unionRight h) (a y)) =
      w.footprint ((fundamentalGroupMulEquivOfPath κ).symm.toMonoidHom.comp
        (FundamentalGroup.map (unionRight h) (a y))) := by
    rw [← Mark.footprint_map (fundamentalGroupMulEquivOfPath κ)]
    congr 1
    ext c
    exact ((fundamentalGroupMulEquivOfPath κ).apply_symm_apply _).symm
  rw [stabilizer_rightVertex, ← Mark.isVisible_footprint_iff
    ((fundamentalGroupMulEquivOfPath κ).symm.injective.comp
      (hA.injective_map (isPart_right h) (a y))), ← hf]
  exact ⟨fun hw => ⟨⟨_, hw, X, _, isPart_right h, _, rfl⟩, (eq_sideMark hA _ rfl).symm⟩,
    fun ⟨t, ht⟩ => ht ▸ (footprint_sideMark hA (isPart_right h) t).symm ▸ t.2.1⟩

variable {hA hinj}

section Tree

variable [ConnectedSpace X.carrier]
  (hT : IsTiedTree (FundamentalGroup X.carrier (unionLeft h (a x)))
    (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h (a x))))
include hT

/-- A mark of a union that is visible at both ends of an edge is that of a component of the
surface. -/
theorem exists_seamMark {k : ConnectedComponents S.carrier}
    {w : Mark (FundamentalGroup X.carrier (unionLeft h (a x)))}
    (hw : w.IsVisibleIn (stabilizer _ (leftVertex h (a x))))
    (hw' : w.IsVisibleIn (stabilizer _
      (rightVertex h (seamPath (unionLeft_boundary h) (g x k) (g y k))))) :
    ∃ z, sideMark hA (isPart_left h) (seamMark g hA hinj x k z) = w := by
  obtain ⟨t, rfl⟩ := (isVisibleIn_leftVertex h hA).1 hw
  have h1 := hT.isVisibleIn_inf _ (adj_leftVertex hinj (g x k) (g y k)) hw hw'
  rw [stabilizer_leftVertex_inf hinj (g x k) (g y k)] at h1
  replace h1 := (Mark.isVisible_footprint_iff (f := (FundamentalGroup.map (unionLeft h) (a x)).comp
    (peripheral (boundaryInclusion (A x)) (g x k))) ((hA.injective_map (isPart_left h) _).comp
      ((peripheral_injective_iff _ _).2 (hinj x _)))).2 h1
  rw [Mark.footprint_comp, footprint_sideMark] at h1
  let z : seamMarks g k := ⟨_, h1, x, t, t.2, rfl⟩
  exact ⟨z, congrArg _ (Subtype.ext ((existsUnique_sideMarks g hA hinj z x).unique
    ⟨(seamMark g hA hinj x k z).2, comap_seamMark g hA hinj x k z⟩ ⟨t.2, rfl⟩))⟩

variable (htf : ∀ γ : FundamentalGroup X.carrier (unionLeft h (a x)), IsOfFinOrder γ → γ = 1)
include htf

/-- **The marks of a union and of its two parts.** -/
theorem isMarkedUnion_sideMarks :
    IsMarkedUnion (unionLeft_boundary h) marks (g x) (g y) (seamMark g hA hinj x)
      (seamMark g hA hinj y) (sideMark hA (isPart_left h)) (sideMark hA (isPart_right h)) where
  injective_left t t' e := Subtype.ext ((footprint_sideMark hA _ t).symm.trans ((congrArg
    (Mark.footprint _) e).trans (footprint_sideMark hA _ t')))
  injective_right t t' e := Subtype.ext ((footprint_sideMark hA _ t).symm.trans ((congrArg
    (Mark.footprint _) e).trans (footprint_sideMark hA _ t')))
  left_smul c w := (eq_sideMark hA _ ((Mark.footprint_map_conj _ c _).trans
    (congrArg (c • ·) (footprint_sideMark hA _ w)))).symm
  right_smul c w := (eq_sideMark hA _ ((Mark.footprint_map_conj _ c _).trans
    (congrArg (c • ·) (footprint_sideMark hA _ w)))).symm
  map_mark k z := by
    have h1 := (congrArg (Footprint.comap (peripheral (boundaryInclusion (A y)) (g y k)))
      (footprint_sideMark hA (isPart_right h) (seamMark g hA hinj y k z))).trans
        (comap_seamMark g hA hinj y k z)
    refine hA.eq_of_footprint_eq (isPart_right h) (f := (FundamentalGroup.map (unionRight h)
      (a y)).comp (peripheral (boundaryInclusion (A y)) (g y k)))
      ((hA.injective_map (isPart_right h) _).comp
        ((peripheral_injective_iff _ _).2 (hinj y _))) ?_ ?_
    · rw [Mark.footprint_comp]
      exact h1.symm ▸ z.2.1
    · refine (comap_footprint_union h (g x k) (g y k) _).trans (Eq.trans ?_ h1.symm)
      exact (congrArg (Footprint.comap (peripheral (boundaryInclusion (A x)) (g x k)))
        (footprint_sideMark hA (isPart_left h) _)).trans (comap_seamMark g hA hinj x k z)
  exists_subtree := by
    have hS := fun w => hT.isSubtree_isVisibleIn w htf
    exact ⟨fun w => {v | Mark.IsVisibleIn (stabilizer _ v) w}, fun w => (hS w).nonempty,
      fun w u hu v hv x hx => (hS w).mem_of_between hu hv hx, fun γ w v hv => hv.smul γ,
      fun w => isVisibleIn_leftVertex h hA, fun k w => isVisibleIn_rightVertex h hA _,
      fun k w hw hw' => exists_seamMark h g hT hw hw'⟩

end Tree

variable [∀ x, ConnectedSpace (A x).carrier] {g} {hfin : ∀ x, Finite (orbitRel.Quotient
    (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))} {R : Type}
  {s t : R → ConnectedComponents S.carrier} {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)}

/-- **Equivariant maps on the marks of two parts** that agree on the surface are glued. -/
theorem existsUnique_sideMark [Nonempty S.carrier]
    (hT : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j),
      IsTiedTree (FundamentalGroup X.carrier (unionLeft h (a x)))
        (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h (a x))))
    (htf : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j)
      (γ : FundamentalGroup X.carrier (unionLeft h (a x))), IsOfFinOrder γ → γ = 1)
    {G E : Type} [Group G] [MulAction G E] {c : E → Fin 3} (hc : ∀ (g : G) e, c (g • e) = c e)
    {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j) (ρ : PathTransport X.carrier G)
    (f : (basedMarks g hA hinj hfin (s := s) (t := t) outer x).MapOver c
      ((ρ.comap (unionLeft h)).holonomyHom (a x)))
    (f' : (basedMarks g hA hinj hfin (s := s) (t := t) outer y).MapOver c
      ((ρ.comap (unionRight h)).holonomyHom (a y)))
    (hf : ∀ k z, ((ρ.comap (unionLeft h)).toFun (g x k))⁻¹ • f.1 ((basedMarks g hA hinj hfin outer x
      (s := s) (t := t)).mark k z) = ((ρ.comap (unionRight h)).toFun (g y k))⁻¹ •
        f'.1 ((basedMarks g hA hinj hfin outer y (s := s) (t := t)).mark k z)) :
    ∃! f₀ : marks.SpaceMap c ρ, (∀ w, f₀.toFun _ (sideMark hA (isPart_left h) w) = f.1 w) ∧
      ∀ w, f₀.toFun _ (sideMark hA (isPart_right h) w) = f'.1 w := by
  have : ConnectedSpace X.carrier := connectedSpace_union ⟨a', b', i, j, h⟩
  have hcol : ∀ {x} {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i) (t : sideMarks a x),
      marks.col (sideMark hA hi t) = t.1.colour := fun hi t =>
    (Mark.colour_toFootprint _).symm.trans (congrArg Footprint.colour (footprint_sideMark hA hi t))
  exact IsMarkedUnion.existsUnique_union h
    (W := basedMarks g hA hinj hfin (s := s) (t := t) outer x)
    (W' := basedMarks g hA hinj hfin (s := s) (t := t) outer y)
    (isMarkedUnion_sideMarks h g (hinj := hinj) (hT h) (htf h)) (hcol _) (hcol _) hc ρ f f' hf

/-- **The tree of the surface of a union**, with the subtrees on which the marks are visible. -/
def liveTree [ConnectedSpace X.carrier] (hglue)
    (hT : IsTiedTree (FundamentalGroup X.carrier (unionLeft h (a x)))
      (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h (a x))))
    (htf : ∀ γ : FundamentalGroup X.carrier (unionLeft h (a x)), IsOfFinOrder γ → γ = 1) :
    (unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := s) (t := t)
      (outer := outer) hglue).LiveTree h where
  Vertex := Piece (unionLeft h (a x)) (range (unionLeft h)) ⊕
    Piece (unionLeft h (a x)) (range (unionRight h))
  action := inferInstanceAs (MulAction (FundamentalGroup X.carrier (unionLeft h (a x))) (_ ⊕ _))
  tree := seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h (a x))
  isTree := hT.isTree
  adj_smul := hT.adj_smul
  live w := {v | w.IsVisibleIn (stabilizer (FundamentalGroup X.carrier (unionLeft h (a x))) v)}
  isSubtree w := hT.isSubtree_isVisibleIn w htf
  smul_mem_live g _ _ hv :=
    Mark.IsVisibleIn.smul (Γ := FundamentalGroup X.carrier (unionLeft h (a x))) hv g
  left := leftVertex h (a x)
  stabilizer_left := stabilizer_leftVertex h (a x)
  left_mem_live := isVisibleIn_leftVertex h hA
  right κ := rightVertex h κ
  stabilizer_right κ := stabilizer_rightVertex h κ
  right_mem_live := isVisibleIn_rightVertex h hA _
  right_ne_left _ := Sum.inr_ne_inl
  exists_smul_left {v} hv := by
    cases v with
    | inl v => exact exists_smul_leftVertex v
    | inr v => exact absurd (exists_rightVertex_eq (a y) v) hv
  mem_range_right {v w} hvw := by
    rcases v with v | v
    · rcases w with w | w
      · exact absurd hvw not_seamGraph_adj_inl_inl
      · exact .inr (exists_rightVertex_eq (a y) w)
    · exact .inl (exists_rightVertex_eq (a y) v)
  exists_smul_right hv := exists_smul_rightVertex hinj g hv
  exists_mark hw hw' := exists_seamMark (hA := hA) (hinj := hinj) h g hT hw hw'

end Marks

end UniversalPairing
