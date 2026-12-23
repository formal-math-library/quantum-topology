/-
The free rigid pieces of a manifold over a surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.InnerMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.PieceExchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.EdgeKinds

/-!
# Rigid pieces of a manifold over a surface

A manifold with boundary `S` is cut along tori.  Its hyperbolic pieces off the boundary are solid
pieces of every closed union.  So they are free pieces of the manifold, and these carry the groups
of the pieces.

## Main results

* `UniversalPairing.IsTorusSide.isLatticeGroup`: the groups of the hyperbolic pieces.
* `UniversalPairing.IsTorusSide.isFree`: their marks belong to no component of the boundary.
* `UniversalPairing.IsTorusSide.isGroupMarking`: the free rigid pieces mark these groups.
-/

open BordismB Function MulAction Set FieldTheoryResults.UniversalPairing
open NormalSurfaces.TorusUniqueness
open LowDimensionalTopology.Chambers
open Canon (Piece TwoSidedCut)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

section Lattice

variable {S : ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier} {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}
  [ConnectedSpace A.carrier] [Nonempty S.carrier]

/-- The groups of the hyperbolic vertices off the boundary are lattice groups. -/
theorem IsTorusSide.isLatticeGroup (h : IsTorusSide C g)
    {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)} (hv : v ∈ h.inner)
    (hl : IsLatticeVertex (FundamentalGroup A.carrier a) h.tree v) :
    IsLatticeGroup (stabilizer (FundamentalGroup A.carrier a) v) where
  fg := by
    have := secondCountableTopology_carrier A
    rcases v with v | b
    · obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
      have hP := h.isLeastCut.isTorusPiece ⟨A.orientation⟩ h.isIrreducible h.isPi1Injective
        nonempty_boundary hx
      have := hP.compactSpace
      have := hP.connectedSpace
      have hPt := TopManifold.IsTopologicalManifold.ofOther hP.isOrientableManifold.1
      have := hPt.pathConnectedSpace
      have := hPt.locallyPathConnectedSpace
      have : Group.FG (FundamentalGroup ↥(piece C x) (pieceBase hx)) :=
        hPt.semilocallySimplyConnected.fundamentalGroup_fg _
      rw [← range_pieceHom_inl hx γ]
      infer_instance
    · obtain ⟨y, hy, q, rfl⟩ := b.exists_of
      obtain ⟨t, rfl⟩ : y ∈ range (boundaryInclusion A) := (range_boundaryMap A).superset hy.1
      obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      have h1 := h.boundaryVertex_mem
        (cutSet_subset_compl C (h.isLeastCut.boundaryInclusion_mem t)) q
      rw [boundaryVertex_of_mem _ hy] at h1
      exact (hv.1 h1).elim
  exists_lattice := by
    obtain ⟨ρ, c, hρ, hΓ, -⟩ := hl
    exact ⟨ρ, hρ, hΓ⟩

end Lattice

section Pieces

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {R : Type} {s t : R → ConnectedComponents S.carrier}
  {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)} {x : Bool}
  [ConnectedSpace (A x).carrier] {C : TwoSidedCut (A x).carrier} (h : IsTorusSide C (g x))
  {v : Piece (a x) C.surfaceᶜ ⊕ Piece (a x) (torusBoundary (A x).carrier)}

/-- **The mark of a hyperbolic vertex off the boundary** belongs to no component of the boundary,
so every family of marks with this one is free. -/
theorem IsTorusSide.isFree (hv : v ∈ h.inner)
    (hl : IsLatticeVertex (FundamentalGroup (A x).carrier (a x)) h.tree v) {O : Type}
    {f : O → sideMarks a x} {o : O} {w : sideMarks a x} (ho : f o = h.innerMark w v) :
    (basedMarks g hA hinj hfin (s := s) (t := t) outer x).IsFree f := by
  refine fun k c => ⟨o, fun z e => ?_⟩
  let m : sideMarks a x := (basedMarks g hA hinj hfin (s := s) (t := t) outer x).mark k z
  have hm : m.1.comap (peripheral (boundaryInclusion (A x)) (g x k)) = z.1 :=
    (existsUnique_sideMarks g hA hinj z x).exists.choose_spec.2
  let c' : FundamentalGroup (A x).carrier (a x) := c
  have hmv : m.1 = c'⁻¹ • pieceFootprint (stabilizer _ v) := by
    have e1 : f o = c' • m := e
    rw [← h.coe_innerMark w hv, ← ho, e1]
    exact (inv_smul_smul c' m.1).symm
  have hz : (m.1.comap (peripheral (boundaryInclusion (A x)) (g x k))).IsVisible := hm ▸ z.2.1
  rw [hmv, h.pieceFootprint_of_isLatticeVertex hl] at hz
  obtain ⟨p, hp, q, hq, hpq⟩ := hz
  have key : ∀ {p}, c'⁻¹⁻¹ * peripheral (boundaryInclusion (A x)) (g x k) p * c'⁻¹⁻¹⁻¹ ∈
      stabilizer _ v → peripheral (boundaryInclusion (A x)) (g x k) p • c'⁻¹ • v = c'⁻¹ • v :=
    fun {p} hp => by
      rw [inv_inv, mem_stabilizer_iff, mul_smul, mul_smul] at hp
      exact eq_inv_smul_iff.2 hp
  have hT := h.isTorusTree
  refine hpq (.of_map ((peripheral_injective_iff _ _).2 (hinj x _))
    (Canon.TreeSplitting.commute_of_fix_two hT.isTree (fun g _ _ h => hT.smul_adj g h)
      hT.isCommutativeTree.commute (fun e => hv.1 ⟨k, c', ?_⟩) (key hp)
      (h.peripheral_smul_vertex k p) (key hq) (h.peripheral_smul_vertex k q)))
  exact (inv_smul_eq_iff.1 e).symm

end Pieces

section Marking

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S}
  {M : ConnectedComponents S.carrier → Type} {R : Type} {s t : R → ConnectedComponents S.carrier}
  {W : ∀ x, BasedMarks (A x) (Fin 3) M s t} {U : UnionMarks marks W} {x y : Bool}
  {α : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {β : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold (m + 1)}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}
  {h : (A x).IsUnionAlong (A y) α β X i j} {w : (W x).Pt}

/-- A solid piece of a union that comes from the first part is a free piece, if its mark belongs to
no component of the boundary. -/
theorem exists_rigidPiece (hi : Injective (FundamentalGroup.map (unionLeft h) (W x).base))
    {K : Subgroup (FundamentalGroup (A x).carrier (W x).base)}
    (hK : Mark.IsRigid (K.map (FundamentalGroup.map (unionLeft h) _)) (U.mark (isPart_left h) w))
    (hw : (W x).IsFree fun _ : Bool => w) :
    ∃ p, (U.freePieces (markedRigidPieces K) h).op false p = w := by
  let θ := (FundamentalGroup.map (unionLeft h) (W x).base).comp K.subtype
  have hθ : θ.range = K.map (FundamentalGroup.map (unionLeft h) (W x).base) := by
    rw [MonoidHom.range_comp, K.range_subtype]
  have hm := hθ ▸ hK
  exact ⟨⟨(⟨(θ, fun _ => U.mark (isPart_left h) w), ⟨hi.comp K.subtype_injective,
    hm.choose.isRigidPiece⟩, hm, hm⟩, fun _ => w, fun q => q), fun _ => rfl, fun _ => rfl, hw⟩, rfl⟩

/-- The free rigid pieces carry the group that keeps their mark. -/
theorem range_val_rigidPiece (hi : Injective (FundamentalGroup.map (unionLeft h) (W x).base))
    {Q : Type} [Group Q] (p : (U.freePieces (markedRigidPieces Q) h).Pt) :
    range (fun q => (U.freePieces (markedRigidPieces Q) h).val q p) =
      ((U.mark (isPart_left h) ((U.freePieces (markedRigidPieces Q) h).op false p)).footprint
        (FundamentalGroup.map (unionLeft h) (W x).base)).keeper := by
  obtain ⟨⟨θ, f, c⟩, h1, h2, -⟩ := p
  obtain ⟨hK, e⟩ := θ.2.2.1
  have e1 : U.mark (isPart_left h) (f false) = .rigid θ.1.1.range hK := (h1 false).symm.trans e
  have e2 : ((U.mark (isPart_left h) (f false)).footprint (FundamentalGroup.map (unionLeft h)
      (W x).base)).keeper = θ.1.1.range.comap (FundamentalGroup.map (unionLeft h) _) := by
    rw [e1]
    rfl
  refine Eq.trans ?_ (congrArg SetLike.coe e2).symm
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, h2 q⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, hi ((h2 q).symm.trans hq)⟩

variable {V : Type*} [MulAction (FundamentalGroup (A x).carrier (W x).base) V] {T : Set V}
  {ν : V → (W x).Pt} {F : ∀ k : PieceKind, FreePieces (W x) Bool k.Index}

/-- The free rigid pieces mark the groups of vertices whose marks are known. -/
theorem isGroupMarking_rigid (hi : Injective (FundamentalGroup.map (unionLeft h) (W x).base))
    (hF : ∀ (Q : Type) [Group Q] (hQ : IsLatticeGroup Q),
      F (.rigid Q hQ) = U.freePieces (markedRigidPieces Q) h)
    (hν : ∀ v ∈ T, ((U.mark (isPart_left h) (ν v)).footprint
      (FundamentalGroup.map (unionLeft h) (W x).base)).keeper = stabilizer _ v)
    (hl : ∀ v ∈ T, (W x).col (ν v) = 1 →
      IsLatticeGroup (stabilizer (FundamentalGroup (A x).carrier (W x).base) v) ∧
        Mark.IsRigid ((stabilizer (FundamentalGroup (A x).carrier (W x).base) v).map
          (FundamentalGroup.map (unionLeft h) _)) (U.mark (isPart_left h) (ν v)) ∧
        (W x).IsFree fun _ : Bool => ν v) :
    IsGroupMarking (FreePieces.marking F) {k | ∃ Q g hQ, k = @PieceKind.rigid Q g hQ} T ν where
  exists_piece {v} hv hc := by
    obtain ⟨h1, h2, h3⟩ := hl v hv hc
    refine ⟨.rigid _ h1, ⟨_, _, h1, rfl⟩, ?_⟩
    change ∃ w : (F (.rigid _ h1)).Pt, (F (.rigid _ h1)).op false w = ν v
    rw [hF]
    exact exists_rigidPiece hi h2 h3
  closure_val {k p v} := by
    rintro ⟨Q, _, hQ, rfl⟩ hv
    change (F (.rigid Q hQ)).op false p = ν v →
      Subgroup.closure (range fun q => (F (.rigid Q hQ)).val q p) = _
    revert p
    change ∀ p : (F (.rigid Q hQ)).Pt, _
    rw [hF]
    intro p hp
    rw [← hν v hv, ← hp, ← Subgroup.closure_eq (Footprint.keeper _)]
    exact congrArg Subgroup.closure (range_val_rigidPiece (Q := Q) hi p)

end Marking

section Side

variable {S : ClosedOrientedManifold 2} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  {M : ConnectedComponents S.carrier → Type} {R : Type} {s t : R → ConnectedComponents S.carrier}
  {W : ∀ x, BasedMarks (A x) (Fin 3) M s t} {U : UnionMarks marks W} {x y : Bool}
  [ConnectedSpace (A x).carrier] [ConnectedSpace (A y).carrier]
  {α : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {β : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold 3}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}
  {h₀ : (A x).IsUnionAlong (A y) α β X i j} {C : TwoSidedCut (A x).carrier}
  {F : ∀ k : PieceKind, FreePieces (W x) Bool k.Index}
  {ν : Piece (W x).base C.surfaceᶜ ⊕ Piece (W x).base (torusBoundary (A x).carrier) → (W x).Pt}

/-- **The free rigid pieces of a manifold over a surface** mark the groups of the hyperbolic
vertices off the boundary. -/
theorem IsTorusSide.isGroupMarking (h : IsTorusSide C (W x).arc) (hA : MarksAgree A)
    (hF : ∀ (Q : Type) [Group Q] (hQ : IsLatticeGroup Q),
      F (.rigid Q hQ) = U.freePieces (markedRigidPieces Q) h₀)
    (hν : ∀ v ∈ h.inner, (U.mark (isPart_left h₀) (ν v)).footprint
      (FundamentalGroup.map (unionLeft h₀) (W x).base) = pieceFootprint (stabilizer _ v))
    (hfree : ∀ v ∈ h.inner, IsLatticeVertex (FundamentalGroup (A x).carrier (W x).base) h.tree v →
      (W x).IsFree fun _ : Bool => ν v) :
    IsGroupMarking (FreePieces.marking F) {k | ∃ Q g hQ, k = @PieceKind.rigid Q g hQ}
      h.inner ν := by
  have : ConnectedSpace X.carrier := connectedSpace_union ⟨α, β, i, j, h₀⟩
  have hi := hA.injective_map (isPart_left h₀)
  refine isGroupMarking_rigid (hi _) hF (fun v hv => (congrArg _ (hν v hv)).trans
    (keeper_pieceFootprint _)) fun v hv hc => ?_
  have hl : IsLatticeVertex (FundamentalGroup (A x).carrier (W x).base) h.tree v := by
    refine (h.isLatticeVertex_or hv).resolve_right fun ⟨t, ht⟩ => zero_ne_one (α := Fin 3) ?_
    have h1 := congrArg Footprint.colour ((hν v hv).trans (h.pieceFootprint_of_isSeifertVertex ht))
    exact h1.symm.trans ((Mark.colour_toFootprint _).trans ((U.col_mark _ _).trans hc))
  refine ⟨h.isLatticeGroup hv hl, ⟨h.isSolidPiece_map h₀ hi hv hl, ?_⟩, hfree v hv hl⟩
  have e := Subgroup.comap_map_eq_self_of_injective (hi (W x).base) (stabilizer _ v)
  have h1 : (Mark.rigid _ (h.isSolidPiece_map h₀ hi hv hl)).footprint
      (FundamentalGroup.map (unionLeft h₀) (W x).base) = pieceFootprint (stabilizer _ v) := by
    rw [h.pieceFootprint_of_isLatticeVertex hl]
    exact Footprint.ext rfl (congrArg SetLike.coe e) e
  exact hA.eq_of_footprint_eq (isPart_left h₀) (hi _)
    (h1 ▸ h.isVisible_pieceFootprint hv) ((hν v hv).trans h1.symm)

end Side

end UniversalPairing
