/-
The groups of the tori in a part of a closed manifold are flats.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.InnerMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.TorusSides

/-!
# The tori of a part of a closed manifold

A manifold with boundary is cut along a least family of tori.  The edges at a vertex of the tree
have different groups, and the group of each of these tori is its own centraliser.  This holds in
every closed union of the manifold as well, since a flat of a part of a union is a flat of the
union.

## Main results

* `UniversalPairing.IsSurfaceTree.isFlat_map`: flats of a part of a union are flats.
* `UniversalPairing.IsTorusSide.isSeparated`: the sides of the tori are known by their groups.
* `UniversalPairing.IsTorusSide.isFlat`: the groups of the edges are flats.
-/

open Function MulAction BordismB FieldTheoryResults.UniversalPairing LowDimensionalTopology.Splitting
open Canon (Piece TwoSidedCut)

namespace UniversalPairing

/-- **Flats of the group of a vertex** of the tree of a surface are flats. -/
theorem IsSurfaceTree.isFlat_map {G Γ V : Type*} [Group G] [Group Γ] [MulAction Γ V]
    {T : SimpleGraph V} (hT : IsSurfaceTree Γ T) {f : G →* Γ} (hf : Injective f) {v : V}
    (hv : f.range = stabilizer Γ v) {Q : Subgroup G} (hQ : IsFlat Q) : IsFlat (Q.map f) := by
  by_cases h : ∀ u : V, Q.map f ≤ stabilizer Γ u → u = v
  · exact hQ.map_of_forall hf hv h
  push Not at h
  obtain ⟨u, hu, huv⟩ := h
  have hQv : Q.map f ≤ stabilizer Γ v := fun x ⟨y, _, hy⟩ => hv.le ⟨y, hy⟩
  obtain ⟨w, hw, hwu⟩ := exists_adj_between hT.isTree huv.symm
  have hQw : Q.map f ≤ stabilizer Γ v ⊓ stabilizer Γ w := fun x hx =>
    ⟨hQv hx, smul_eq_of_between hT.isTree hT.adj_smul (hQv hx) (hu hx) hwu⟩
  have hcomm : ∀ x ∈ Q.map f, ∀ y ∈ Q.map f, Commute x y := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hQ.commute hx hy).map f
  rcases hT.isTorusGroup_or hw with hL | hL
  · -- the group of a torus of the surface
    have e : Q.map f = stabilizer Γ v ⊓ stabilizer Γ w := by
      refine le_antisymm hQw fun x hx => ?_
      obtain ⟨x, rfl⟩ := hv.ge hx.1
      refine ⟨x, hQ.mem fun y hy => hf ?_, rfl⟩
      rw [map_mul, map_mul]
      exact hL.commute (hQw ⟨y, hy, rfl⟩) hx
    exact e ▸ hT.isFlat_of_isTorusGroup hw hL
  · have := hL _ hQw hcomm
    exact absurd (isCyclic_of_surjective (Q.equivMapOfInjective f hf).symm (MulEquiv.surjective _))
      hQ.not_isCyclic

namespace IsTorusSide

variable {S : BordismB.ClosedOrientedManifold 2} {A : SigmaManifold S} {C : TwoSidedCut A.carrier}
  {a : A.carrier} {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}
  (h : IsTorusSide C g) [ConnectedSpace A.carrier] [Nonempty S.carrier]
  {v b c : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
include h

/-- **The edges at a vertex** that is no Klein vertex have different groups. -/
theorem eq_of_forall_smul_eq
    (hv : v ∈ h.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) h.vertex)
    (hb : h.tree.Adj v b) (hc : h.tree.Adj v c)
    (hbc : ∀ x : FundamentalGroup A.carrier a, x • v = v → x • b = b → x • c = c) : b = c := by
  have key : IsCuspVertex (FundamentalGroup A.carrier a) h.tree v → b = c := fun h1 => by
    obtain ⟨x, hx, ⟨hxv, hxb⟩, -⟩ := h.isTorusTree.exists_mk_ne hb (.mk 1)
    exact h1.eq_of_smul_eq hb hc hx hxv hxb (hbc x hxv hxb)
  rcases hv with hv | hv
  · rcases h.isLatticeVertex_or hv with h1 | ⟨t, h1⟩
    · exact key (h1.isCuspVertex h.isTorusTree)
    · by_contra hne
      obtain ⟨x, hx, ⟨hxv, hxb⟩, hxt⟩ := h.isTorusTree.exists_mk_ne hb (.mk t)
      exact hxt (h1.mk_eq_mk hb hc hne hx hxv hxb (hbc x hxv hxb))
  · exact key (h.isCuspVertex hv)

/-- **The sides of the tori are known by their groups**, also in every completion. -/
theorem isSeparated {W : Type*} {E : EdgeMarks _ W} (htree : E.tree = h.tree)
    (hinner : E.inner = h.inner)
    (houter : E.outer = boundaryVertices (FundamentalGroup A.carrier a) h.vertex) {X : Type}
    [Group X] {j : FundamentalGroup A.carrier a →* permLimit X} (hj : IsCompletionMap j) :
    E.IsSeparated j := by
  have := residuallyFinite_of_isIrreducible_carrier h.isIrreducible a
  obtain ⟨T, I, O, _, _, _⟩ := E
  obtain rfl : T = h.tree := htree
  obtain rfl : I = h.inner := hinner
  obtain rfl : O = _ := houter
  exact h.isTorusTree.isSeparated (fun v => h.isKleinVertex) (fun v w => h.mem_or_mem)
    (fun v hv b c => h.eq_of_forall_smul_eq hv) hj.injective
    (fun x v hv => hv.imp (h.smul_mem_inner x) (smul_mem_boundaryVertices x))
    fun v => h.separatesEdges hj

/-- The group of an edge is that of a torus. -/
theorem isTorusGroup {v w : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hvw : h.tree.Adj v w) : IsTorusGroup (stabilizer (FundamentalGroup A.carrier a) (v, w)) where
  commute x hx y hy := h.isTorusTree.commute_of_smul_eq
    (E := ⟨h.tree, ∅, ∅, id, Prod.fst, Prod.fst⟩) hvw hx hy
  exists_ne := by
    obtain ⟨x, hx, hx', -⟩ := h.isTorusTree.exists_mk_ne hvw (.mk 1)
    obtain ⟨y, hy, hy', hyx⟩ := h.isTorusTree.exists_mk_ne hvw (.mk x)
    exact ⟨y, Prod.ext hy'.1 hy'.2, x, Prod.ext hx'.1 hx'.2, hy, hx, hyx⟩

/-- **The groups of the edges are flats.** -/
theorem isFlat {v w : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hvw : h.tree.Adj v w) : IsFlat (stabilizer (FundamentalGroup A.carrier a) (v, w)) where
  not_isCyclic := (h.isTorusGroup hvw).not_isCyclic
  centralizer_eq := by
    have key : ∀ {v w}, h.tree.Adj v w →
        v ∈ h.inner ∪ boundaryVertices (FundamentalGroup A.carrier a) h.vertex → ∀ x,
          (∀ y : FundamentalGroup A.carrier a, y • (v, w) = (v, w) → Commute x y) →
            x • (v, w) = (v, w) := fun {v w} hvw hv x hx =>
      (h.isSeparated (E := ⟨h.tree, h.inner, _, id, Prod.fst, Prod.fst⟩) rfl rfl rfl
        isCompletionMap_toPermLimit).smul_eq ⟨hvw, hv⟩ hx
    refine le_antisymm (fun x hx => ?_) fun x hx y hy => (h.isTorusGroup hvw).commute hy hx
    have hx' : ∀ y : FundamentalGroup A.carrier a, y • (v, w) = (v, w) → Commute x y :=
      fun y hy => (hx y hy).symm
    rcases h.mem_or_mem hvw with hv | hw
    · exact key hvw hv x hx'
    · exact smul_swap_eq_iff.1 (key hvw.symm hw x fun y hy => hx' y (smul_swap_eq_iff.1 hy))

end IsTorusSide

end UniversalPairing
