/-
The tree of a collared compact set in the proofs and the official dual tree.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Links2.Proofs.ThreeManifold.TwoSidedCut
import Canon.Lemmas.Port.Topology.SurfaceTree.Tree
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree
import Canon.Published2.DualTree.Basic
import Mathlib.Combinatorics.Graph.Simple

/-!
# The tree of a collared compact set and the official dual tree

The proofs build the tree of a collared compact set in `M` from the classes of paths in `M` that
start at a base point: a piece over a subset `W` of `M` is a class of paths that end in `W`, up to
paths in `W`. The official dual tree has the components of the preimages in a covering space. For a
covering map `p : E → M` with simply connected total space a class of paths corresponds to the end
of its lift from a point `w₀`, and this identifies the two trees.

## Main statements

* `Published2.Links.ThreeManifold.pieceEquiv`: the pieces over `W` are the components of the
  preimage of `W`, if this is locally path-connected.
* `Published2.Links.ThreeManifold.pieceComponent_side`: the two sides of an edge agree.
* `Published2.Links.ThreeManifold.cutGraphIso`: the tree of the proofs is the simple graph of the
  official dual tree.
* `Published2.Links.ThreeManifold.pieceComponent_port_side`,
  `Published2.Links.ThreeManifold.portCutGraphIso`: the same for the second copy in the proofs.
-/

open Set Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Published2.Links.ThreeManifold

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E] {p : E → M}
  (hp : IsCoveringMap p) {w₀ : E}

/-- The end of the lift of a path class, from the base point `w₀`. -/
noncomputable def liftEnd {x : M} (γ : Quotient (p w₀) x) : E :=
  hp.monodromy γ ⟨w₀, rfl⟩

/-- The end of the lift lies over the end of the path. -/
theorem proj_liftEnd {x : M} (γ : Quotient (p w₀) x) : p (liftEnd hp γ) = x :=
  (hp.monodromy γ ⟨w₀, rfl⟩).2

/-- A path that lies over `η` and starts at the end of the lift of `γ` ends at the end of the lift
of `γ` followed by `η`. -/
theorem liftEnd_trans {x y : M} (γ : Quotient (p w₀) x) (η : Path x y) {Γ : C(I, E)}
    (hΓ : ∀ t, p (Γ t) = η t) (h0 : Γ 0 = liftEnd hp γ) :
    liftEnd hp (γ.trans (qmk η)) = Γ 1 := by
  have h : hp.monodromy (γ.trans (qmk η)) ⟨w₀, rfl⟩ = _ := hp.monodromy_trans_apply γ (qmk η) _
  have h1 := (hp.eq_liftPath_iff' (Γ := Γ) (γ := η)
    (η.source.trans (proj_liftEnd hp γ).symm)).2 ⟨funext hΓ, h0⟩
  rw [liftEnd, h, h1]
  rfl

/-- Every point is the end of a lift. -/
theorem liftEnd_map {w : E} (Γ : Path w₀ w) :
    liftEnd hp ((qmk Γ).map ⟨p, hp.continuous⟩) = w :=
  congrArg Subtype.val (hp.monodromy_map (qmk Γ))

/-- In a simply connected covering space a path class is given by the end of its lift. -/
theorem liftEnd_injective [SimplyConnectedSpace E] {x : M} :
    Function.Injective (liftEnd hp : Quotient (p w₀) x → E) := fun γ δ h => by
  have h1 : hp.monodromy γ ⟨w₀, rfl⟩ = hp.monodromy δ ⟨w₀, rfl⟩ := Subtype.ext h
  have h2 : γ.trans δ.symm = δ.trans δ.symm := by
    refine hp.monodromy_injective_of_simplyConnected ⟨w₀, rfl⟩ ?_
    show hp.monodromy (γ.trans δ.symm) _ = hp.monodromy (δ.trans δ.symm) _
    rw [hp.monodromy_trans_apply, hp.monodromy_trans_apply, h1]
  have h3 := congrArg (fun r => r.trans δ) h2
  simpa [Path.Homotopic.Quotient.trans_assoc] using h3

variable (w₀)

/-- The component of the preimage of `W` that contains the ends of the lifts of a piece over `W`. -/
noncomputable def pieceComponent (W : Set M) :
    Canon.Piece (p w₀) W → ConnectedComponents (p ⁻¹' W : Set E) :=
  _root_.Quotient.lift (fun a => ConnectedComponents.mk
      ⟨liftEnd hp a.2, mem_preimage.2 ((proj_liftEnd hp a.2).symm ▸ a.1.2)⟩) fun a b ⟨η, h⟩ => by
    let Γ := hp.liftPath (η.map continuous_subtype_val) (liftEnd hp a.2)
      ((η.map continuous_subtype_val).source.trans (proj_liftEnd hp a.2).symm)
    have hΓ : ∀ t, p (Γ t) = η t := congrFun (hp.liftPath_lifts _ _ _)
    have h0 : Γ 0 = liftEnd hp a.2 := hp.liftPath_zero _ _ _
    have h1 := liftEnd_trans hp a.2 (η.map continuous_subtype_val) hΓ h0
    rw [← h] at h1
    let Γ' : Path (⟨liftEnd hp a.2, mem_preimage.2 ((proj_liftEnd hp a.2).symm ▸ a.1.2)⟩ :
        (p ⁻¹' W : Set E)) ⟨liftEnd hp b.2, mem_preimage.2 ((proj_liftEnd hp b.2).symm ▸ b.1.2)⟩ :=
      ⟨⟨fun t => ⟨Γ t, mem_preimage.2 ((hΓ t).symm ▸ (η t).2)⟩, by fun_prop⟩, Subtype.ext h0,
        Subtype.ext h1.symm⟩
    exact ConnectedComponents.coe_eq_coe'.2 (pathComponent_subset_component _ ⟨Γ'.symm⟩)

/-- The component of the piece of a path class. -/
theorem pieceComponent_of {W : Set M} {x : M} (hx : x ∈ W) (γ : Quotient (p w₀) x) :
    pieceComponent hp w₀ W (Canon.Piece.of hx γ) = ConnectedComponents.mk
      ⟨liftEnd hp γ, mem_preimage.2 ((proj_liftEnd hp γ).symm ▸ hx)⟩ :=
  rfl

variable [SimplyConnectedSpace E]

/-- The pieces over `W` are the components of its preimage, when this is locally
path-connected. -/
theorem bijective_pieceComponent (W : Set M) [LocallyPathConnectedSpace (p ⁻¹' W : Set E)] :
    Function.Bijective (pieceComponent hp w₀ W) := by
  constructor
  · intro u v h
    obtain ⟨x, hx, γ, rfl⟩ := u.exists_of
    obtain ⟨y, hy, δ, rfl⟩ := v.exists_of
    rw [pieceComponent_of, pieceComponent_of, ConnectedComponents.coe_eq_coe,
      connectedComponent_eq_iff_joined] at h
    obtain ⟨Γ⟩ := h
    let η : Path x y := ((Γ.map continuous_subtype_val).map hp.continuous).cast
      (proj_liftEnd hp γ).symm (proj_liftEnd hp δ).symm
    refine Canon.Piece.of_eq_of_iff.2 ⟨η, fun t => (Γ t).2, liftEnd_injective hp ?_⟩
    rw [liftEnd_trans hp γ η (Γ := (Γ.map continuous_subtype_val).toContinuousMap)
      (fun t => rfl) (by simp)]
    simp
  · intro c
    obtain ⟨⟨w, hw⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ⟨Canon.Piece.of hw ((qmk (PathConnectedSpace.somePath w₀ w)).map ⟨p, hp.continuous⟩), ?_⟩
    rw [pieceComponent_of]
    exact congrArg ConnectedComponents.mk (Subtype.ext (liftEnd_map hp _))

/-- The pieces over `W` and the components of its preimage. -/
noncomputable def pieceEquiv (W : Set M) [LocallyPathConnectedSpace (p ⁻¹' W : Set E)] :
    Canon.Piece (p w₀) W ≃ ConnectedComponents (p ⁻¹' W : Set E) :=
  Equiv.ofBijective _ (bijective_pieceComponent hp w₀ W)

omit [SimplyConnectedSpace E] in
/-- The two sides of an edge of the tree of the proofs are its official sides. -/
theorem pieceComponent_side (C : Canon.TwoSidedCut M) {a : ℝ} (ha : a ≠ 0)
    (e : Canon.Piece (p w₀) C.surface) :
    pieceComponent hp w₀ C.surfaceᶜ (C.side ha e) =
      DualTree.side (DualTree.liftBicollar (twoSidedCutEquiv M C).2 hp) a ha
        (pieceComponent hp w₀ C.surface e) := by
  obtain ⟨x, hx, γ, rfl⟩ := e.exists_of
  have hy : p (liftEnd hp γ) ∈ C.surface := (proj_liftEnd hp γ).symm ▸ hx
  have h : liftEnd hp (γ.trans (C.out ⟨x, hx⟩ a)) =
      DualTree.liftMap hp (twoSidedCutEquiv M C).2 (⟨liftEnd hp γ, hy⟩, a) := by
    rw [C.out_eq, liftEnd_trans hp γ _ (Γ := ⟨fun t : I =>
      DualTree.liftMap hp (twoSidedCutEquiv M C).2 (⟨liftEnd hp γ, hy⟩, t * a), by fun_prop⟩)]
    · simp
    · intro t
      refine (DualTree.proj_liftMap hp _ _).trans (congrArg C.collar (Prod.ext ?_ ?_))
      · exact Subtype.ext (proj_liftEnd hp γ)
      · show (t : ℝ) * a = AffineMap.lineMap (0 : ℝ) a (t : ℝ)
        simp [AffineMap.lineMap_apply]
    · simpa using DualTree.liftMap_zero hp (twoSidedCutEquiv M C).2 ⟨liftEnd hp γ, hy⟩
  rw [C.side_of, pieceComponent_of]
  exact congrArg ConnectedComponents.mk (Subtype.ext h)

omit [SimplyConnectedSpace E] in
/-- The same for the other copy of the notion of the proofs. -/
theorem pieceComponent_port_side (C : Port.TwoSidedCut M) {a : ℝ} (ha : a ≠ 0)
    (e : Port.Piece (p w₀) C.surface) :
    pieceComponent hp w₀ C.surfaceᶜ (C.side ha e) =
      DualTree.side (DualTree.liftBicollar (portTwoSidedCutEquiv M C).2 hp) a ha
        (pieceComponent hp w₀ C.surface e) :=
  pieceComponent_side hp w₀
    ⟨C.surface, C.collar, C.isCompact, C.isOpenEmbedding, C.collar_zero⟩ ha e

include hp in
omit [SimplyConnectedSpace E] in
/-- The preimage of a set with a bicollar is locally path-connected. -/
theorem locallyPathConnectedSpace_preimage [LocallyPathConnectedSpace M] {S : Set M}
    (c : (inclusionMap S).Bicollar) : LocallyPathConnectedSpace (p ⁻¹' S : Set E) := by
  have := hp.locallyPathConnectedSpace
  have := (DualTree.isOpenEmbedding_liftMap hp c).locallyPathConnectedSpace
  exact (isOpenMap_fst.isQuotientMap continuous_fst
    (Prod.fst_surjective (β := ℝ))).locallyPathConnectedSpace

variable [T2Space M] [LocallyPathConnectedSpace M]

/-- The edges of the tree of the proofs are those of the official dual tree. -/
noncomputable def edgeEquiv (C : Canon.TwoSidedCut M) :
    Canon.Piece (p w₀) C.surface ≃ ConnectedComponents (p ⁻¹' C.surface : Set E) :=
  have : LocallyPathConnectedSpace (p ⁻¹' C.surface : Set E) :=
    locallyPathConnectedSpace_preimage hp (twoSidedCutEquiv M C).2
  pieceEquiv hp w₀ C.surface

/-- The vertices of the tree of the proofs are those of the official dual tree. -/
noncomputable def vertexEquiv (C : Canon.TwoSidedCut M) :
    Canon.Piece (p w₀) C.surfaceᶜ ≃ ConnectedComponents ((p ⁻¹' C.surface)ᶜ : Set E) :=
  have := hp.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (p ⁻¹' C.surfaceᶜ : Set E) :=
    (C.isCompact.isClosed.isOpen_compl.preimage hp.continuous).locallyPathConnectedSpace
  pieceEquiv hp w₀ C.surfaceᶜ

/-- The ends of an edge of the tree of the proofs are the official ends of this edge. -/
theorem isLink_dualTree_iff (C : Canon.TwoSidedCut M) (e : Canon.Piece (p w₀) C.surface)
    (u v : Canon.Piece (p w₀) C.surfaceᶜ) :
    (DualTree.dualTree (twoSidedCutEquiv M C).2 hp).IsLink (edgeEquiv hp w₀ C e)
      (vertexEquiv hp w₀ C u) (vertexEquiv hp w₀ C v) ↔
      C.minus e = u ∧ C.plus e = v ∨ C.minus e = v ∧ C.plus e = u := by
  have h {a : ℝ} (ha : a ≠ 0) : vertexEquiv hp w₀ C (C.side ha e) =
      DualTree.side (DualTree.liftBicollar (twoSidedCutEquiv M C).2 hp) a ha
        (edgeEquiv hp w₀ C e) := pieceComponent_side hp w₀ C ha e
  rw [← (vertexEquiv hp w₀ C).apply_eq_iff_eq, ← (vertexEquiv hp w₀ C).apply_eq_iff_eq,
    ← (vertexEquiv hp w₀ C).apply_eq_iff_eq, ← (vertexEquiv hp w₀ C).apply_eq_iff_eq, h, h]
  exact Sym2.eq_iff

/-- The tree that the proofs build from a collared compact set in `M` is the simple graph of the
official dual tree, for every covering map to `M` with simply connected total space. -/
noncomputable def cutGraphIso (C : Canon.TwoSidedCut M) :
    C.graph (p w₀) ≃g (DualTree.dualTree (twoSidedCutEquiv M C).2 hp).toSimpleGraph where
  toEquiv := (vertexEquiv hp w₀ C).trans (Equiv.Set.univ _).symm
  map_rel_iff' {u v} := by
    refine Iff.trans (and_congr (not_congr ?_) ?_) (SimpleGraph.fromRel_adj _ u v).symm
    · exact (Equiv.apply_eq_iff_eq _)
    · refine ⟨fun ⟨e, he⟩ => ?_, fun h => ?_⟩
      · obtain ⟨e, rfl⟩ := (edgeEquiv hp w₀ C).surjective e
        exact ((isLink_dualTree_iff hp w₀ C e u v).1 he).imp (⟨e, ·⟩) (⟨e, ·⟩)
      · obtain ⟨e, he⟩ | ⟨e, he⟩ := h
        exacts [⟨_, (isLink_dualTree_iff hp w₀ C e u v).2 (.inl he)⟩,
          ⟨_, (isLink_dualTree_iff hp w₀ C e u v).2 (.inr he)⟩]

/-- The same for the other copy of the notion of the proofs. -/
noncomputable def portCutGraphIso (C : Port.TwoSidedCut M) :
    C.graph (p w₀) ≃g (DualTree.dualTree (portTwoSidedCutEquiv M C).2 hp).toSimpleGraph :=
  cutGraphIso hp w₀ ⟨C.surface, C.collar, C.isCompact, C.isOpenEmbedding, C.collar_zero⟩

end Published2.Links.ThreeManifold
