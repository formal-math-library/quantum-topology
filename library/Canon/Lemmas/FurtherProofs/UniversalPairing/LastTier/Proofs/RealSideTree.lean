/-
The tree of tori of a part of a closed union, and the tree of the union.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.InnerMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.MirrorModels
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SeamSideTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.UnionCut
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.UnionSeam
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.UnionSideMap
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.MarkedSides

/-!
# The tree of a part and that of a closed union

A closed three-manifold is the union of two manifolds along an incompressible surface whose
components have infinite index in the groups of both.  The first manifold is cut along tori, and
these tori belong to a family of tori of the union.  Then the pieces of the union next to the tori
of the first manifold are visible in this manifold, except those behind its boundary.

## Main results

* `UniversalPairing.infinite_orbit_leftVertex`: the copies of the first manifold at a copy of the
  second one.
* `UniversalPairing.IsTorusSide.exists_isSideTree`: the two trees.
-/

noncomputable section

open BordismB Function LowDimensionalTopology.Chambers MulAction Set FieldTheoryResults.UniversalPairing
open Canon (Piece TwoSidedCut)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold ContDiff

namespace UniversalPairing

/-- **Infinitely many edges** at a vertex. -/
theorem IsVertexModel.infinite_orbit {G Γ V E : Type*} [Group G] [Group Γ] [MulAction Γ V]
    [MulAction G E] {T : SimpleGraph V} {v : V} {f : G →* Γ} {ε : E → V}
    (h : IsVertexModel T v f ε) {e : E} (he : ¬ (stabilizer G e).FiniteIndex) :
    (orbit (stabilizer Γ v) (ε e)).Infinite := by
  have h1 : (orbit G e).Infinite := fun hf =>
    he ⟨index_stabilizer G e ▸ ncard_ne_zero_of_mem (mem_orbit_self _) hf⟩
  refine (h1.image h.injective_edge.injOn).mono ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨⟨f g, h.smul_eq g⟩, (h.smul_edge g e).symm⟩

section Boundary

variable {S : ClosedOrientedManifold 2} {A : SigmaManifold S}
  (hfin : ∀ s, ¬ (FundamentalGroup.map (boundaryInclusion A) s).range.FiniteIndex)
include hfin

/-- The groups of the lifted components of the boundary have infinite index. -/
theorem not_finiteIndex_stabilizer {a : A.carrier} (e : Piece a (range (boundaryInclusion A))) :
    ¬ (stabilizer (FundamentalGroup A.carrier a) e).FiniteIndex := by
  obtain ⟨_, ⟨s, rfl⟩, q, rfl⟩ := e.exists_of
  obtain ⟨κ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rw [stabilizer_of_range A.isBoundary_boundaryMap.2.1, MonoidHom.range_comp]
  exact fun h => hfin s ⟨(Subgroup.index_map_of_bijective
    (f := (FundamentalGroup.fundamentalGroupMulEquivOfPath κ).symm.toMonoidHom)
    (MulEquiv.bijective _) _).symm.trans_ne h.index_ne_zero⟩

namespace IsTorusSide

variable {C : TwoSidedCut A.carrier} {a : A.carrier} {ι : Type*} {s : ι → S.carrier}
  {g : ∀ k, Path a (boundaryInclusion A (s k))} (h : IsTorusSide C g) [ConnectedSpace A.carrier]
  [Nonempty S.carrier]
include h

/-- **No Klein vertex is next to a leaf.** -/
theorem not_isKleinVertex_of_leaf {b : Piece a (torusBoundary A.carrier)}
    {w : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)} (hw : h.tree.Adj (.inr b) w) :
    ¬ IsKleinVertex (FundamentalGroup A.carrier a) h.tree w := fun hK => by
  have hT := h.isTorusTree
  obtain ⟨z, hz, -, hall, -⟩ := hK.exists_exchange (fun x _ _ => hT.smul_adj x) hw.symm
  -- the tree has three vertices
  have hw' : h.tree.Adj (.inr (z • b)) w := hz ▸ hT.smul_adj z hw
  have key {u v} (p : h.tree.Walk u v) (hu : u ∈ ({w, .inr b, .inr (z • b)} : Set _)) :
      v ∈ ({w, .inr b, .inr (z • b)} : Set _) := by
    induction p with
    | nil => exact hu
    | cons huv _ ih =>
      refine ih ?_
      rcases hu with rfl | rfl | rfl
      · exact .inr (hall _ huv)
      · exact .inl ((torusTree_adj_inr.1 huv).trans (torusTree_adj_inr.1 hw).symm)
      · exact .inl ((torusTree_adj_inr.1 huv).trans (torusTree_adj_inr.1 hw').symm)
  have h1 : (orbit (FundamentalGroup A.carrier a) b).Finite :=
    .of_finite_image ((toFinite {w, .inr b, .inr (z • b)}).subset fun v _ =>
      have ⟨p⟩ := hT.isTree.connected.preconnected w v
      key p (.inl rfl)) Sum.inr_injective.injOn
  have hb : torusBoundary A.carrier ⊆ range (boundaryInclusion A) := fun y hy =>
    (range_boundaryMap A).superset hy.1
  have : (stabilizer (FundamentalGroup A.carrier a) b).FiniteIndex :=
    ⟨index_stabilizer (FundamentalGroup A.carrier a) b ▸ ncard_ne_zero_of_mem (mem_orbit_self _) h1⟩
  exact not_finiteIndex_stabilizer hfin (Piece.ofSubset hb b) (Subgroup.finiteIndex_of_le
    (H := stabilizer (FundamentalGroup A.carrier a) b) fun x hx =>
      (Piece.ofSubset_smul hb x b).symm.trans (congrArg _ hx))

omit hfin in
/-- **The groups of the vertices at the boundary** are not commutative, except at the leaves. -/
theorem exists_not_commute_of_mem_boundaryVertices
    {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hv : v ∈ boundaryVertices (FundamentalGroup A.carrier a) h.vertex)
    (hv' : v ∉ range (Sum.inr : Piece a (torusBoundary A.carrier) → _)) :
    ∃ x y : FundamentalGroup A.carrier a, x • v = v ∧ y • v = v ∧ ¬ Commute x y := by
  have := secondCountableTopology_carrier A
  have := h.infinite
  obtain ⟨k, x, rfl⟩ := hv
  have hs : boundaryInclusion A (s k) ∉ torusBoundary A.carrier := fun hs =>
    hv' ⟨_, (congrArg (x • ·) (boundaryVertex_of_mem _ hs (g k))).symm⟩
  obtain ⟨c, d, hcd⟩ := exists_not_commute_sq_boundary (x₀ := a) isOrientableManifold_carrier
    (h.isIrreducible.toOther (.ofOther isOrientableManifold_carrier.1))
    (boundaryHomeomorph A (s k)) hs
  obtain ⟨c, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective (boundaryHomeomorph A) (s k)).2 c
  obtain ⟨d, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective (boundaryHomeomorph A) (s k)).2 d
  have hi := (peripheral_injective_iff (boundaryInclusion A) (g k)).2 (h.injective k)
  have key (c) : (x * peripheral (boundaryInclusion A) (g k) c * x⁻¹) • x • h.vertex k =
      x • h.vertex k := by
    rw [mul_smul, inv_smul_smul, mul_smul, h.peripheral_smul_vertex]
  refine ⟨_, _, key c, key d, fun e => hcd ?_⟩
  have h1 := (Commute.of_map hi ((Commute.conj_iff x).1 e)).map (FundamentalGroup.map
    (boundaryHomeomorph A : C(S.carrier, Canon.manifoldBoundary 3 A.carrier)) (s k))
  exact (h1.mul_left h1).mul_right (h1.mul_left h1)

omit hfin [ConnectedSpace A.carrier] [Nonempty S.carrier] in
/-- The vertices at the boundary are those of the lifted components of the boundary. -/
theorem mem_boundaryVertices_iff {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)} :
    v ∈ boundaryVertices (FundamentalGroup A.carrier a) h.vertex ↔
      ∃ (y : A.carrier) (hy : y ∈ range (boundaryInclusion A)) (γ : Path a y),
        boundaryVertex (h.range_subset_compl hy) γ = v := by
  constructor
  · rintro ⟨k, x, rfl⟩
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (x⁻¹.toPath.trans (qmk (g k)))
    refine ⟨_, mem_range_self (s k), γ, ?_⟩
    by_cases hs : boundaryInclusion A (s k) ∈ torusBoundary A.carrier
    · refine (boundaryVertex_of_mem _ hs γ).trans
        (Eq.trans ?_ (congrArg (x • ·) (boundaryVertex_of_mem _ hs (g k))).symm)
      rw [hγ]
      rfl
    · refine (boundaryVertex_of_notMem _ hs γ).trans
        (Eq.trans ?_ (congrArg (x • ·) (boundaryVertex_of_notMem _ hs (g k))).symm)
      rw [hγ]
      rfl
  · rintro ⟨_, ⟨t, rfl⟩, γ, rfl⟩
    exact h.boundaryVertex_mem _ γ

end IsTorusSide

end Boundary

section Union

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {x y : Bool}
  {a' : EuclideanHalfSpace 1 × S.carrier → (A x).carrier}
  {b' : EuclideanHalfSpace 1 × S.carrier → (A y).carrier} {X : ClosedOrientedManifold 3}
  {i : (A x).carrier → X.carrier} {j : (A y).carrier → X.carrier}
  (h : (A x).IsUnionAlong (A y) a' b' X i j)
  (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))
  (hfin : ∀ x s, ¬ (FundamentalGroup.map (boundaryInclusion (A x)) s).range.FiniteIndex)
  {p : (A x).carrier}
include hinj hfin

/-- **Infinitely many copies of the first part** are at each copy of the second one. -/
theorem infinite_orbit_leftVertex [ConnectedSpace X.carrier]
    (e : Piece p (range (boundaryInclusion (A x)))) :
    (orbit (stabilizer (FundamentalGroup X.carrier (unionLeft h p)) (edgeLeft h (.refl _) e))
      (leftVertex h p)).Infinite := by
  obtain ⟨_, ⟨s, rfl⟩, q, rfl⟩ := e.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rw [edgeLeft_of γ (.refl (boundaryInclusion (A y) s)), ← edgeRight_of h γ (.refl _)]
  exact (isVertexModel_right h (hinj x) (hinj y) _).infinite_orbit
    (not_finiteIndex_stabilizer (hfin y) _)

variable [∀ x, ConnectedSpace (A x).carrier] [Nonempty S.carrier] {C : TwoSidedCut (A x).carrier}
  {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path p (boundaryInclusion (A x) (s k))}

/-- **The tree of tori of a part of a closed union**, and a tree of tori of the union. -/
theorem IsTorusSide.exists_isSideTree (hA : IsTorusSide C g) {q : (A y).carrier}
    (hB : ∃ c d : FundamentalGroup (A y).carrier q, ¬ Commute c d) (hX : IsToral X)
    (htree : IsSurfaceTree (FundamentalGroup X.carrier (unionLeft h p))
      (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h p))) :
    ∃ (U Q : Type) (_ : MulAction (FundamentalGroup X.carrier (unionLeft h p)) U)
      (_ : MulAction (FundamentalGroup X.carrier (unionLeft h p)) Q) (R : SimpleGraph U)
      (u : _ → _ → U) (r : _ → Q) (κ : U → Q) (τ : Piece p (range (boundaryInclusion (A x))) →
        Piece p C.surfaceᶜ ⊕ Piece p (torusBoundary (A x).carrier)),
      (∀ {y} (hy : y ∈ range (boundaryInclusion (A x))) (γ : Path p y),
        τ (Piece.of hy (qmk γ)) = boundaryVertex (hA.range_subset_compl hy) γ) ∧
      IsSeamMap (FundamentalGroup.map (unionLeft h) p) hA.tree r
        (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h p)) (leftVertex h p)
        (edgeLeft h (.refl _)) τ ∧
      ∀ {W : Type} (ν : _ → W) (near torus : _ → W),
        IsSideTree (FundamentalGroup.map (unionLeft h) p) (hA.edgeMarks ν near torus)
          (range Sum.inr) R u r κ := by
  have := hX.connectedSpace
  have hp := (injective_map_union h (hinj x) (hinj y)).1 p
  obtain ⟨D, hN, hN', hR, hV, hKK⟩ := hA.exists_cut h (hinj y) hB hX (unionLeft h p)
  obtain ⟨u, r, ρ, hu, hρ, hr⟩ := hA.exists_isSideMap h hp hN hN'
  obtain ⟨τ, hτ, hS⟩ := exists_isSeamMap h hinj hA (hfin x (Classical.arbitrary _)) htree hρ
    fun s γ => hr _ _ γ
  have hτ' (v) : v ∈ range τ ↔
      v ∈ boundaryVertices (FundamentalGroup (A x).carrier p) hA.vertex := by
    rw [hA.mem_boundaryVertices_iff]
    constructor
    · rintro ⟨e, rfl⟩
      obtain ⟨y, hy, q, rfl⟩ := e.exists_of
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      exact ⟨y, hy, γ, (hτ hy γ).symm⟩
    · rintro ⟨y, hy, γ, rfl⟩
      exact ⟨_, hτ hy γ⟩
  have hL : range Sum.inr ⊆ boundaryVertices (FundamentalGroup (A x).carrier p) hA.vertex := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨y, hy, q, rfl⟩ := b.exists_of
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    exact hA.mem_boundaryVertices_iff.2 ⟨y, (range_boundaryMap (A x)).superset hy.1, γ,
      boundaryVertex_of_mem _ hy γ⟩
  refine ⟨_, _, _, _, D.graph (unionLeft h p), u, r, _, τ, hτ, hS, fun ν near torus =>
    hS.isSideTree hu (hX.eq_of_footprint_eq _ hp) hA.isTorusTree hR hV hKK
      (fun v hv => hA.isKleinVertex hv) (fun v hv => ⟨fun h => hv.1 ((hτ' v).1 h),
        hA.exists_not_commute_of_mem_inner hv⟩) (fun v hv => ⟨(hτ' v).2 hv, hA.isCuspVertex hv⟩)
      (infinite_orbit_leftVertex h hinj hfin) hL ?_ fun v hv =>
        hA.exists_not_commute_of_mem_boundaryVertices hv.1 hv.2⟩
  rintro _ v hv ⟨b, rfl⟩
  refine ⟨not_not.1 fun h1 => hA.not_isKleinVertex_of_leaf (hfin x) hv (hA.isKleinVertex h1), ?_⟩
  rintro ⟨c, rfl⟩
  exact Sum.inr_ne_inl (torusTree_adj_inr.1 hv)

end Union

end UniversalPairing
