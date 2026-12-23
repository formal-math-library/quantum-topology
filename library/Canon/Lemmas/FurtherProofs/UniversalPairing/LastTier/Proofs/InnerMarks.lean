/-
The marks of the inner vertices of the tree of a manifold over a surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Connected
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.PieceFootprints
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.InnerPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.SideMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FlatsMeet
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Fibres
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Side
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.VertexClasses

/-!
# The marks of inner vertices

A manifold with boundary `S` is cut along a least family of tori.  The vertices of the tree off the
boundary that are no Klein vertices belong to hyperbolic pieces and to Seifert pieces.  Each of them
has a mark: its footprint is that of the solid piece or of the fibre class of every closed union.

## Main definitions

* `UniversalPairing.IsTorusSide.innerMark`: the marks of the inner vertices.

## Main results

* `UniversalPairing.IsTorusSide.stabilizer_mk`: the stabiliser of the class of a fibre.
* `UniversalPairing.IsTorusSide.exists_footprint_eq`: the marks of the unions.
* `UniversalPairing.IsTorusSide.isVertexMark_innerMark`: the inner vertices are points.
-/

noncomputable section

open Function MulAction BordismB FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)
open NormalSurfaces.TorusUniqueness

namespace UniversalPairing

section Lattice

variable {X V : Type} [Group X] [MulAction X V] {T : SimpleGraph V} {v b : V}

/-- The group of a lattice vertex with an edge contains squares that do not commute. -/
theorem IsLatticeVertex.exists_not_commute (hT : IsTorusTree X T) (hv : IsLatticeVertex X T v)
    (hb : T.Adj v b) : ∃ x y : X, x • v = v ∧ y • v = v ∧ ¬ Commute (x * x) (y * y) := by
  -- an element of the group that moves the edge
  obtain ⟨z, hz, hzb⟩ : ∃ z : X, z • v = v ∧ z • b ≠ b := by
    by_contra! hno
    exact hb.ne ((hv.isUnsplit.existsUnique_le_stabilizer hT.isCommutativeTree).unique le_rfl
      fun x hx => hno x hx)
  obtain ⟨x, hx, ⟨hxv, hxb⟩, -⟩ := hT.exists_mk_ne hb (.mk 1)
  have hsq : x * x ≠ 1 := fun e => hT.not_isOfFinOrder hx
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two, e]⟩)
  have hzx : ∀ c : V, (z * x * z⁻¹) • z • c = z • x • c := fun c => by
    rw [mul_smul, inv_smul_smul, mul_smul]
  have hzv : (z * x * z⁻¹) • v = v := by
    conv_lhs => rw [← hz, hzx, hxv, hz]
  have h2 := hT.smul_adj z hb
  rw [hz] at h2
  have h3 : (z * x * z⁻¹ * (z * x * z⁻¹)) • z • b = z • b := by
    rw [mul_smul, hzx, hzx, hxb, hxb]
  refine ⟨x, z * x * z⁻¹, hxv, hzv, fun hcomm => hzb ?_⟩
  refine hv.eq_of_smul_eq h2 hb hsq (by rw [mul_smul, hxv, hxv]) ?_ (by rw [mul_smul, hxb, hxb])
  have h4 := hT.smul_adj (x * x) h2
  rw [mul_smul, hxv, hxv] at h4
  refine hv.eq_of_smul_eq h4 h2 (g := z * x * z⁻¹ * (z * x * z⁻¹)) (fun e => hsq ?_)
    (by rw [mul_smul, hzv, hzv]) (by rw [smul_smul, ← hcomm.eq, mul_smul, h3]) h3
  rwa [conj_mul, conj_eq_one_iff] at e

end Lattice

namespace IsTorusSide

variable {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier} {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}
  (h : IsTorusSide C g) [ConnectedSpace A.carrier] [Nonempty S.carrier]
  {v w : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
  {t u : FundamentalGroup A.carrier a}

/-- The kinds of the vertices, by their edges. -/
theorem isCuspVertex_or (v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)) :
    IsCuspVertex (FundamentalGroup A.carrier a) h.tree v ∨
      (∃ t : FundamentalGroup A.carrier a, IsSeifertVertex h.tree v t) ∨
        IsKleinVertex (FundamentalGroup A.carrier a) h.tree v := by
  rcases h.mem_boundaryVertices_or v with h1 | h1 | h1 | h1
  exacts [.inl (h.isCuspVertex h1), .inl (h1.isCuspVertex h.isTorusTree), .inr (.inl h1),
    .inr (.inr h1)]

/-- Two Klein vertices are not adjacent. -/
theorem not_isKleinVertex_of_adj ⦃v w : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)⦄
    (hvw : h.tree.Adj v w) (hv : IsKleinVertex (FundamentalGroup A.carrier a) h.tree v) :
    ¬ IsKleinVertex (FundamentalGroup A.carrier a) h.tree w := fun hw => by
  have := h.infinite
  have := secondCountableTopology_carrier A
  have hint := h.range_subset_interior
  obtain ⟨𝒯, h𝒯, -, hC⟩ := h.isLeastCut
  exact UniversalPairing.not_isKleinVertex_of_adj h𝒯 hC hint ⟨A.orientation⟩ h.isIrreducible
    h.isPi1Injective nonempty_boundary _ hvw hv hw

/-- **Different Seifert vertices have different fibre classes.** -/
theorem eq_of_mk_eq (hv : IsSeifertVertex h.tree v t) (hw : IsSeifertVertex h.tree w u)
    (e : PowerClass.mk t = .mk u) : v = w := by
  have := h.infinite
  have := secondCountableTopology_carrier A
  exact h.isTorusTree.eq_of_mk_eq h.isCuspVertex_or
    (fun _ _ _ _ => h.isLeastCut.mk_ne_mk_of_adj ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective)
    h.not_isKleinVertex_of_adj
    (fun _ _ _ _ _ => h.isLeastCut.mk_ne_mk_of_isKleinVertex ⟨A.orientation⟩ h.isIrreducible
      h.isPi1Injective) hv hw e

/-- **The group of a Seifert vertex** is the stabiliser of the class of its fibre. -/
theorem stabilizer_mk (hv : IsSeifertVertex h.tree v t) :
    stabilizer (FundamentalGroup A.carrier a) (PowerClass.mk t) = stabilizer _ v := by
  have := h.infinite
  have := secondCountableTopology_carrier A
  exact h.isTorusTree.stabilizer_mk h.isCuspVertex_or
    (fun _ _ _ _ => h.isLeastCut.mk_ne_mk_of_adj ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective)
    h.not_isKleinVertex_of_adj
    (fun _ _ _ _ _ => h.isLeastCut.mk_ne_mk_of_isKleinVertex ⟨A.orientation⟩ h.isIrreducible
      h.isPi1Injective) hv

/-- The footprint of a Seifert vertex. -/
theorem pieceFootprint_of_isSeifertVertex (hv : IsSeifertVertex h.tree v t) :
    pieceFootprint (stabilizer (FundamentalGroup A.carrier a) v) =
      ⟨0, {x | PowerClass.mk x = .mk t}, stabilizer _ v⟩ := by
  refine pieceFootprint_of_isFibreOf hv.ne_one hv.isFibreOf fun r hr hrv => ?_
  -- the class of another fibre of the group has the same stabiliser
  have hr' : IsFibreClass (PowerClass.mk (⟨r, hrv.1⟩ : stabilizer _ v)) := by
    obtain ⟨c, -⟩ := hv.exists_fibreClass
    refine ⟨fun e => h.isTorusTree.mk_ne_mk_one hr
      (congrArg (PowerClass.map (stabilizer _ v).subtype) e), c.2.isLarge.mono fun k _ => ?_⟩
    rw [mem_stabilizer_iff, PowerClass.smul_mk]
    rcases hrv.2 k k.2 with e | e
    · exact congrArg PowerClass.mk (Subtype.ext e)
    · rw [show k * ⟨r, hrv.1⟩ * k⁻¹ = (⟨r, hrv.1⟩ : stabilizer _ v)⁻¹ from Subtype.ext e,
        ← zpow_neg_one, PowerClass.mk_zpow _ (by norm_num)]
  exact hv.isFibreClass_iff.1 hr'

omit [ConnectedSpace A.carrier] [Nonempty S.carrier] in
/-- The footprint of a lattice vertex. -/
theorem pieceFootprint_of_isLatticeVertex
    (hv : IsLatticeVertex (FundamentalGroup A.carrier a) h.tree v) :
    pieceFootprint (stabilizer (FundamentalGroup A.carrier a) v) =
      ⟨1, stabilizer (FundamentalGroup A.carrier a) v, stabilizer _ v⟩ :=
  pieceFootprint_of_eq_one fun _ => hv.eq_one_of_isFibreOf

/-- **The groups of the inner vertices** contain squares that do not commute. -/
theorem exists_not_commute_of_mem_inner (hv : v ∈ h.inner) :
    ∃ x y : FundamentalGroup A.carrier a, x • v = v ∧ y • v = v ∧ ¬ Commute (x * x) (y * y) := by
  have hT := h.isTorusTree
  rcases h.isLatticeVertex_or hv with h1 | ⟨t, h1⟩
  · obtain ⟨p⟩ := ‹Nonempty S.carrier›
    obtain ⟨k, -⟩ := h.exists_mem p
    obtain ⟨b, hb, -⟩ := hT.exists_adj (v := v) (w := h.vertex k) fun e =>
      hv.1 ⟨k, 1, (one_smul _ _).trans e.symm⟩
    exact h1.exists_not_commute hT hb
  · obtain ⟨c, -⟩ := h1.exists_fibreClass
    obtain ⟨x, -, y, -, hxy⟩ := c.2.isLarge.exists_not_commute
    exact ⟨x, y, x.2, y.2, fun e => hxy (Subtype.ext e)⟩

/-- The footprints of the inner vertices are visible. -/
theorem isVisible_pieceFootprint (hv : v ∈ h.inner) :
    (pieceFootprint (stabilizer (FundamentalGroup A.carrier a) v)).IsVisible := by
  rcases h.isLatticeVertex_or hv with h1 | ⟨t, h1⟩
  · rw [h.pieceFootprint_of_isLatticeVertex h1]
    obtain ⟨x, y, hx, hy, hxy⟩ := h.exists_not_commute_of_mem_inner hv
    exact ⟨x * x, mul_mem hx hx, y * y, mul_mem hy hy, hxy⟩
  · rw [h.pieceFootprint_of_isSeifertVertex h1]
    exact .inl ⟨t, rfl⟩

/-- **The marks of the inner vertices**: the fibre classes and the solid pieces of a group in which
the group of the manifold embeds, such that the groups of the lattice vertices are solid pieces. -/
theorem exists_footprint_eq {Γ : Type} [Group Γ] {f : FundamentalGroup A.carrier a →* Γ}
    (hf : Injective f) (hsolid : ∀ v ∈ h.inner,
      IsLatticeVertex (FundamentalGroup A.carrier a) h.tree v →
        IsSolidPiece ((stabilizer (FundamentalGroup A.carrier a) v).map f)) (hv : v ∈ h.inner) :
    ∃ w : Mark Γ, w.footprint f = pieceFootprint (stabilizer _ v) ∧
      (w.IsRigid ((stabilizer _ v).map f) ∨ ∃ t, IsSeifertVertex h.tree v t ∧ w.IsFibre (f t)) := by
  rcases h.isLatticeVertex_or hv with h1 | ⟨t, h1⟩
  · rw [h.pieceFootprint_of_isLatticeVertex h1]
    have e := Subgroup.comap_map_eq_self_of_injective hf (stabilizer _ v)
    exact ⟨.rigid _ (hsolid v hv h1), Footprint.ext rfl (congrArg SetLike.coe e) e, .inl ⟨_, rfl⟩⟩
  · rw [h.pieceFootprint_of_isSeifertVertex h1]
    refine ⟨.fibre (.mk (f t)) (h1.isFibreClass.map hf), Footprint.ext rfl (Set.ext fun x => ?_) ?_,
      .inr ⟨t, h1, _, rfl⟩⟩
    · exact (PowerClass.map_injective hf).eq_iff (a := .mk x) (b := .mk t)
    · rw [← h.stabilizer_mk h1]
      ext x
      change f x • PowerClass.map f (.mk t) = PowerClass.map f (.mk t) ↔ _
      rw [← PowerClass.map_smul, (PowerClass.map_injective hf).eq_iff, mem_stabilizer_iff]

end IsTorusSide

section Family

variable {S : BordismB.ClosedOrientedManifold 2} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} {x : Bool} [ConnectedSpace (A x).carrier] {C : TwoSidedCut (A x).carrier}
  {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path (a x) (boundaryInclusion (A x) (s k))}
  (h : IsTorusSide C g)
include h

/-- The footprints of the inner vertices are those of marks of unions. -/
theorem IsTorusSide.pieceFootprint_mem_sideMarks
    {v : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)} (hv : v ∈ h.inner) :
    pieceFootprint (stabilizer (FundamentalGroup (A x).carrier (a x)) v) ∈ sideMarks a x := by
  obtain ⟨X, a', b', i, j, h'⟩ := SigmaManifold.exists_isUnion (A x) (A x)
  have : ConnectedSpace X.carrier := connectedSpace_union ⟨a', b', i, j, h'⟩
  have hi := (injective_map_union h' h.injective_map h.injective_map).1
  exact ⟨h.isVisible_pieceFootprint hv, X, _, isPart_left h', (h.exists_footprint_eq (hi _)
    (fun v hv hl => h.isSolidPiece_map h' hi hv hl) hv).imp fun _ => And.left⟩

open Classical in
/-- **The marks of the inner vertices**, as points of the manifold.  All other vertices are sent to
a given point. -/
def IsTorusSide.innerMark (w : sideMarks a x)
    (v : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)) : sideMarks a x :=
  if hv : v ∈ h.inner then ⟨_, h.pieceFootprint_mem_sideMarks hv⟩ else w

theorem IsTorusSide.coe_innerMark (w : sideMarks a x)
    {v : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)} (hv : v ∈ h.inner) :
    (h.innerMark w v).1 = pieceFootprint (stabilizer (FundamentalGroup (A x).carrier (a x)) v) := by
  rw [innerMark, dif_pos hv]

/-- **The inner vertices are points of the manifold.** -/
theorem IsTorusSide.isVertexMark_innerMark (w : sideMarks a x) :
    IsVertexMark (FundamentalGroup (A x).carrier (a x)) h.inner (h.innerMark w) where
  smul_mem c _ hv := h.smul_mem_inner c hv
  map_smul c v hv := Subtype.ext <| by
    change (h.innerMark w (c • v)).1 = c • (h.innerMark w v).1
    rw [h.coe_innerMark w hv, h.coe_innerMark w (h.smul_mem_inner c hv),
      pieceFootprint_stabilizer_smul]
  injOn v hv u hu e := by
    have e1 := congrArg (fun w => w.1.keeper) e
    simp only [h.coe_innerMark w hv, h.coe_innerMark w hu, keeper_pieceFootprint] at e1
    have hT := h.isTorusTree
    by_contra hvu
    obtain ⟨x, y, hx, hy, hxy⟩ := h.exists_not_commute_of_mem_inner hv
    have hc := Canon.TreeSplitting.commute_of_fix_two hT.isTree (fun g _ _ h => hT.smul_adj g h)
      hT.isCommutativeTree.commute hvu hx (e1.le hx) hy (e1.le hy)
    exact hxy ((hc.mul_left hc).mul_right (hc.mul_left hc))

end Family

end UniversalPairing
