/-
The tree of two closed sets whose intersection has a collar.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Push
import Canon.Bridge.Proofs.TwistedAlexander.SurfaceComponent
import Mathlib.Algebra.Group.Action.Sum

/-!
# The tree of a seam

Let a space be the union of two closed sets `K` and `L`, and let their intersection have a collar,
one side of which is in `K` and the other in `L`.  The vertices of the graph of the seam are the
pieces of the universal cover over `K` and over `L`, and the pieces over `K ∩ L` are its edges.  It
is a tree, on which the fundamental group acts.

## Main definitions

* `UniversalPairing.seamGraph K L x₀`: the graph.

## Main results

* `UniversalPairing.isTree_seamGraph`: it is a tree.
* `UniversalPairing.exists_path_push`: paths in `K` can be pushed off the seam.
-/

noncomputable section

open Set Topology Function
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open Canon.TreeSplitting (PreservesAdj)

namespace UniversalPairing

section Push

variable {M : Type*} [TopologicalSpace M] [T2Space M] {K : Set M} (C : TwoSidedCut M)

/-- Paths in a collared set between points off its boundary can be pushed off the boundary. -/
theorem exists_path_push (hK : ∀ s t, C.collar (s, t) ∈ K ↔ 0 ≤ t) {x y : M}
    (hx : x ∈ C.surfaceᶜ) (hy : y ∈ C.surfaceᶜ) (η : Path x y) (hη : ∀ t, η t ∈ K) :
    ∃ η' : Path x y, (∀ t, η' t ∈ C.surfaceᶜ) ∧ η'.Homotopic η := by
  obtain ⟨H, h0, hX, hkeep, h1⟩ := CyclicSurgery.exists_push C hK
  let f : C(M, M) := ⟨fun z => H (1, z), by fun_prop⟩
  let F : ContinuousMap.Homotopy (ContinuousMap.id M) f :=
    ⟨H, fun z => h0 z, fun _ => rfl⟩
  have hx0 : x ∈ K := η.source ▸ hη 0
  have hy0 : y ∈ K := η.target ▸ hη 1
  have htrack : ∀ z ∈ K, z ∈ C.surfaceᶜ → ∀ t, F.evalAt z t ∈ C.surfaceᶜ := fun z hz hzS t ht =>
    hzS ((hkeep t z hz ht) ▸ ht : z ∈ C.surface)
  refine ⟨((F.evalAt x).trans (η.map f.continuous)).trans (F.evalAt y).symm, fun t ht => ?_, ?_⟩
  · have hmem := mem_range_self (f :=
      ⇑(((F.evalAt x).trans (η.map f.continuous)).trans (F.evalAt y).symm)) t
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at hmem
    rcases hmem with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · exact htrack x hx0 hx s (hs ▸ ht)
    · exact h1 (η s) (hη s) (show f (η s) ∈ C.surface from hs ▸ ht)
    · exact htrack y hy0 hy s (hs ▸ ht)
  · have h := Path.Homotopic.map_trans_evalAt F η
    have h2 : ((η.map (ContinuousMap.id M).continuous).trans (F.evalAt y)).trans
        (F.evalAt y).symm |>.Homotopic η := by
      have e : η.map (ContinuousMap.id M).continuous = η := Path.ext rfl
      rw [e]
      refine (Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩ ?_)
      exact ((Path.Homotopic.refl η).hcomp ⟨(Path.Homotopy.reflTransSymm _).symm⟩).trans
        ⟨Path.Homotopy.transRefl η⟩
    exact ((h.hcomp (Path.Homotopic.refl _)).symm).trans h2

end Push

variable {M : Type*} [TopologicalSpace M]

/-- **The graph of two sets** that cover a space: the pieces over the sets, joined by the pieces
over what they have in common. -/
def seamGraph (K L : Set M) (x₀ : M) : SimpleGraph (Piece x₀ K ⊕ Piece x₀ L) :=
  SimpleGraph.fromRel fun u v => ∃ e : Piece x₀ (K ∩ L),
    u = .inl (Piece.ofSubset inter_subset_left e) ∧ v = .inr (Piece.ofSubset inter_subset_right e)

section Graph

variable {K L : Set M} {x₀ : M}

theorem seamGraph_adj_inl_inr {P : Piece x₀ K} {Q : Piece x₀ L} :
    (seamGraph K L x₀).Adj (.inl P) (.inr Q) ↔ ∃ e : Piece x₀ (K ∩ L),
      Piece.ofSubset inter_subset_left e = P ∧ Piece.ofSubset inter_subset_right e = Q := by
  simp [seamGraph, SimpleGraph.fromRel_adj, eq_comm]

@[simp]
theorem not_seamGraph_adj_inl_inl {P Q : Piece x₀ K} :
    ¬ (seamGraph K L x₀).Adj (.inl P) (.inl Q) := by
  simp [seamGraph, SimpleGraph.fromRel_adj]

@[simp]
theorem not_seamGraph_adj_inr_inr {P Q : Piece x₀ L} :
    ¬ (seamGraph K L x₀).Adj (.inr P) (.inr Q) := by
  simp [seamGraph, SimpleGraph.fromRel_adj]

variable (K L x₀) in
/-- The fundamental group acts on the graph. -/
theorem preservesAdj_seamGraph : PreservesAdj (FundamentalGroup M x₀) (seamGraph K L x₀) := by
  rintro g (P | P) (Q | Q) h
  · exact (not_seamGraph_adj_inl_inl h).elim
  · obtain ⟨e, rfl, rfl⟩ := seamGraph_adj_inl_inr.1 h
    exact seamGraph_adj_inl_inr.2 ⟨g • e, Piece.ofSubset_smul _ g e, Piece.ofSubset_smul _ g e⟩
  · obtain ⟨e, rfl, rfl⟩ := seamGraph_adj_inl_inr.1 h.symm
    exact (seamGraph_adj_inl_inr.2
      ⟨g • e, Piece.ofSubset_smul _ g e, Piece.ofSubset_smul _ g e⟩).symm
  · exact (not_seamGraph_adj_inr_inr h).elim

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]

/-- **The graph of two closed sets with a collared intersection is a tree.** -/
theorem isTree_seamGraph (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a)) (C : TwoSidedCut M) (hC : C.surface = K ∩ L)
    (hK : ∀ s t, C.collar (s, t) ∈ K ↔ 0 ≤ t) (hL : ∀ s t, C.collar (s, t) ∈ L ↔ t ≤ 0)
    (hKc : IsClosed K) (hLc : IsClosed L) (hcov : K ∪ L = univ) (x₀ : M) :
    (seamGraph K L x₀).IsTree := by
  classical
  have hside : ∀ {x}, x ∉ K → x ∈ L := fun {x} h =>
    ((hcov ▸ mem_univ x : x ∈ K ∪ L)).resolve_left h
  -- a path off the surface stays on its side
  have hstay : ∀ {x y : M} (η : Path x y), (∀ t, η t ∈ C.surfaceᶜ) → ∀ s t, η s ∈ K → η t ∈ K := by
    intro x y η hη s t hs
    by_contra ht
    obtain ⟨z, ⟨s, rfl⟩, hzK, hzL⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range η.continuous) K L hKc hLc (fun z _ => hcov ▸ mem_univ z)
      ⟨η s, mem_range_self s, hs⟩
      ⟨η t, mem_range_self t, hside ht⟩
    exact hη s (hC ▸ ⟨hzK, hzL⟩)
  -- the same collar, seen from the other side
  let C' : TwoSidedCut M :=
    { surface := C.surface
      collar := fun p => C.collar (p.1, -p.2)
      isCompact := C.isCompact
      isOpenEmbedding := C.isOpenEmbedding.comp
        ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
      collar_zero := fun s => by rw [neg_zero, C.collar_zero] }
  let ψ : Piece x₀ C.surfaceᶜ → Piece x₀ K ⊕ Piece x₀ L := Piece.lift
    (act := fun g v => g • v)
    { toFun := fun x _ p => if h : x ∈ K then .inl (Piece.of h p) else .inr (Piece.of (hside h) p)
      map_loop := fun x hx g p => by
        by_cases h : x ∈ K
        · simp only [dif_pos h, Sum.smul_inl, Piece.smul_of, inv_inv]
        · simp only [dif_neg h, Sum.smul_inr, Piece.smul_of, inv_inv]
      map_path := fun x y hx hy p η hη => by
        by_cases h : x ∈ K
        · have hK' : ∀ t, η t ∈ K := fun t => hstay η hη 0 t (η.source.symm ▸ h)
          have h' : y ∈ K := η.target ▸ hK' 1
          rw [dif_pos h, dif_pos h', Piece.of_trans h h' p η hK']
        · have hK' : ∀ t, η t ∉ K := fun t ht => h (η.source ▸ hstay η hη t 0 ht)
          have h' : y ∉ K := η.target ▸ hK' 1
          rw [dif_neg h, dif_neg h',
            Piece.of_trans (hside h) (hside h') p η fun t => hside (hK' t)] }
  have hψl : ∀ {x} (hx : x ∈ C.surfaceᶜ) (h : x ∈ K) (p : Quotient x₀ x),
      ψ (Piece.of hx p) = .inl (Piece.of h p) := fun hx h p => dif_pos h
  have hψr : ∀ {x} (hx : x ∈ C.surfaceᶜ) (h : x ∉ K) (p : Quotient x₀ x),
      ψ (Piece.of hx p) = .inr (Piece.of (hside h) p) := fun hx h p => dif_neg h
  -- the two sides of a piece of the surface
  have hplus : ∀ {x} (hx : x ∈ C.surface) (hx' : x ∈ K ∩ L) (p : Quotient x₀ x),
      ψ (C.plus (Piece.of hx p)) = .inl (Piece.of hx'.1 p) := fun {x} hx hx' p => by
    have h : C.collar (⟨x, hx⟩, 1) ∈ K := (hK _ _).2 zero_le_one
    refine (hψl _ h _).trans (congrArg Sum.inl ?_)
    rw [C.out_eq]
    refine Piece.of_trans hx'.1 h p _ fun t => (hK _ _).2 ?_
    rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
    linarith [t.2.1]
  have hminus : ∀ {x} (hx : x ∈ C.surface) (hx' : x ∈ K ∩ L) (p : Quotient x₀ x),
      ψ (C.minus (Piece.of hx p)) = .inr (Piece.of hx'.2 p) := fun {x} hx hx' p => by
    have h : C.collar (⟨x, hx⟩, -1) ∉ K := fun h => by linarith [(hK _ _).1 h]
    refine (hψr _ h _).trans (congrArg Sum.inr ?_)
    rw [C.out_eq]
    refine Piece.of_trans hx'.2 (hside h) p _ fun t => (hL _ _).2 ?_
    rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
    linarith [t.2.1]
  have hinj : Injective ψ := fun u v huv => by
    obtain ⟨x, hx, p, rfl⟩ := u.exists_of
    obtain ⟨y, hy, q, rfl⟩ := v.exists_of
    by_cases h : x ∈ K <;> by_cases h' : y ∈ K
    · rw [hψl hx h, hψl hy h', Sum.inl.injEq, Piece.of_eq_of_iff] at huv
      obtain ⟨η, hη, rfl⟩ := huv
      obtain ⟨η', hη', hηη⟩ := exists_path_push C hK hx hy η hη
      exact Piece.of_eq_of_iff.2 ⟨η', hη', congrArg _ (Path.Homotopic.Quotient.eq.2 hηη.symm)⟩
    · rw [hψl hx h, hψr hy h'] at huv
      exact (Sum.inl_ne_inr huv).elim
    · rw [hψr hx h, hψl hy h'] at huv
      exact (Sum.inr_ne_inl huv).elim
    · rw [hψr hx h, hψr hy h', Sum.inr.injEq, Piece.of_eq_of_iff] at huv
      obtain ⟨η, hη, rfl⟩ := huv
      obtain ⟨η', hη', hηη⟩ := exists_path_push C' (fun s t => (hL s (-t)).trans neg_nonpos)
        hx hy η hη
      exact Piece.of_eq_of_iff.2 ⟨η', hη', congrArg _ (Path.Homotopic.Quotient.eq.2 hηη.symm)⟩
  have hsurj : Surjective ψ := by
    rintro (P | P)
    · obtain ⟨x, hx, p, rfl⟩ := P.exists_of
      by_cases h : x ∈ C.surface
      · exact ⟨_, hplus h (hC ▸ h) p⟩
      · exact ⟨_, hψl h hx p⟩
    · obtain ⟨x, hx, p, rfl⟩ := P.exists_of
      by_cases h : x ∈ C.surface
      · exact ⟨_, hminus h (hC ▸ h) p⟩
      · exact ⟨_, hψr h (fun h' => h (hC ▸ ⟨h', hx⟩)) p⟩
  have hiso : ∀ {u v}, (seamGraph K L x₀).Adj (ψ u) (ψ v) ↔ (C.graph x₀).Adj u v := by
    have key : ∀ u v, (∃ e : Piece x₀ (K ∩ L), ψ u = .inl (Piece.ofSubset inter_subset_left e) ∧
        ψ v = .inr (Piece.ofSubset inter_subset_right e)) ↔ C.IsPositive v u := fun u v => by
      constructor
      · rintro ⟨e, h1, h2⟩
        obtain ⟨x, hx, p, rfl⟩ := e.exists_of
        have hx' : x ∈ C.surface := hC ▸ hx
        exact ⟨Piece.of hx' p, hinj ((hminus hx' hx p).trans h2.symm),
          hinj ((hplus hx' hx p).trans h1.symm)⟩
      · rintro ⟨e, rfl, rfl⟩
        obtain ⟨x, hx, p, rfl⟩ := e.exists_of
        have hx' : x ∈ K ∩ L := hC ▸ hx
        exact ⟨Piece.of hx' p, hplus hx hx' p, hminus hx hx' p⟩
    intro u v
    rw [C.graph_adj_iff hloc, ← key, ← key, seamGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => h.2.symm, fun h => ⟨fun e => ?_, h.symm⟩⟩
    rcases h with ⟨e', h1, h2⟩ | ⟨e', h1, h2⟩
    · exact Sum.inl_ne_inr (h1.symm.trans (e.symm.trans h2))
    · exact Sum.inl_ne_inr (h1.symm.trans (e.trans h2))
  exact (SimpleGraph.Iso.isTree_iff ⟨Equiv.ofBijective ψ ⟨hinj, hsurj⟩, hiso⟩).1
    (C.isTree_graph hloc)

end Graph

end UniversalPairing
