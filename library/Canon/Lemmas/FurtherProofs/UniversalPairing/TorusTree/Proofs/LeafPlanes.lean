/-
The boundary planes of a piece are the edges at its vertex, in a tree with leaves.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Leaves
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Ends

/-!
# Leaves over boundary components

A manifold is cut along a collared surface, and `B` is a closed set off the collar, for example a
part of the boundary.  Every lift of a component of `B` to the universal cover becomes a leaf, at
the vertex of the lifted piece that holds it.  Then the planes over the ends and over `B` in a piece
are the edges at its vertex.

## Main definitions

* `UniversalPairing.leafVertex`: the vertex of a leaf.

## Main results

* `UniversalPairing.exists_leafPlanes`: the planes are the edges.
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open Canon (Piece TwoSidedCut)
open NormalSurfaces.TorusUniqueness (cutSet)
open LowDimensionalTopology.Chambers

namespace UniversalPairing

variable {M : Type*} [TopologicalSpace M] {C : TwoSidedCut M} {B : Set M} {x₀ x : M}

/-- The lifted piece that holds a lifted component of `B`. -/
def leafVertex (x₀ : M) (hB : B ⊆ C.surfaceᶜ) : Piece x₀ B → Piece x₀ C.surfaceᶜ :=
  Piece.lift
    { toFun := fun z hz p => Piece.of (hB hz) p
      map_loop := fun z hz g p => by
        show _ = g⁻¹ • Piece.of (hB hz) p
        rw [Piece.smul_of, inv_inv]
      map_path := fun z w hz hw p η hη => Piece.of_trans (hB hz) (hB hw) p η fun t => hB (hη t) }

@[simp]
theorem leafVertex_of (hB : B ⊆ C.surfaceᶜ) {z : M} (hz : z ∈ B) (p : Quotient x₀ z) :
    leafVertex x₀ hB (Piece.of hz p) = Piece.of (hB hz) p := rfl

theorem leafVertex_smul (hB : B ⊆ C.surfaceᶜ) (g : FundamentalGroup M x₀) (b : Piece x₀ B) :
    leafVertex x₀ hB (g • b) = g • leafVertex x₀ hB b :=
  Piece.lift_smul _ g b

/-- A path off the collar or at its ends stays at the ends if it is there once. -/
theorem mem_pieceEnds_of_path [T2Space M] (hBc : IsClosed B) (hBC : Disjoint B (range C.collar))
    {z w : ↥(piece C x)} (η : Path z w)
    (hη : ∀ t, η t ∈ pieceEnds C x ∪ Subtype.val ⁻¹' B) {s : I} (hs : η s ∈ pieceEnds C x)
    (t : I) : η t ∈ pieceEnds C x := by
  have hends : IsClosed (C.collar '' {p | p.2 = 1 ∨ p.2 = -1}) := by
    have := isCompact_iff_compactSpace.1 C.isCompact
    have h1 : {p : C.surface × ℝ | p.2 = 1 ∨ p.2 = -1} = univ ×ˢ {1, -1} := by ext p; simp
    rw [h1]
    exact ((isCompact_univ.prod (toFinite _).isCompact).image
      C.isOpenEmbedding.continuous).isClosed
  by_contra ht
  obtain ⟨y, -, ⟨p, -, hp⟩, hy⟩ := isPreconnected_closed_iff.1 (isPreconnected_range η.continuous)
    _ _ (hends.preimage continuous_subtype_val) (hBc.preimage continuous_subtype_val)
    (range_subset_iff.2 hη) ⟨η s, ⟨s, rfl⟩, hs⟩ ⟨η t, ⟨t, rfl⟩, (hη t).resolve_left ht⟩
  exact disjoint_left.1 hBC hy ⟨p, hp⟩

/-- **The boundary planes of a piece are the edges at its vertex** in the tree with leaves. -/
theorem exists_leafPlanes [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hx : x ∈ cutSet C.collar)
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hinj : Canon.IsPi1Injective (piece C x)) (γ : Path x₀ x) (hBc : IsClosed B)
    (hBC : Disjoint B (range C.collar)) (hB : B ⊆ C.surfaceᶜ) :
    ∃ f : Piece (pieceBase hx) (pieceEnds C x ∪ Subtype.val ⁻¹' B) →
        Piece x₀ C.surfaceᶜ ⊕ Piece x₀ B,
      (∀ w, (addLeaves (C.graph x₀) (leafVertex x₀ hB)).Adj
        (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) (f w)) ∧
      Function.Injective f ∧
      (∀ a, (addLeaves (C.graph x₀) (leafVertex x₀ hB)).Adj
        (.inl (Piece.of (cutSet_subset_compl C hx) (qmk γ))) a → ∃ w, f w = a) ∧
      ∀ g w, f (g • w) = pieceHom hx γ g • f w := by
  classical
  obtain ⟨f, hf, hfinj, hfsurj, hfsmul⟩ := exists_endPlanes hx hloc hinj γ
  let val : C(↥(piece C x), M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmap : ∀ {y z w : ↥(piece C x)} (p : Quotient y z) (q : Quotient z w),
      (p.trans q).map val = (p.map val).trans (q.map val) := fun p q => by
    induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
      Path.Homotopic.Quotient.mk_trans]
    rfl
  let _ := MulAction.compHom (Piece x₀ C.surfaceᶜ ⊕ Piece x₀ B) (pieceHom hx γ)
  let L : Canon.Labelling (fun (g : FundamentalGroup ↥(piece C x) (pieceBase hx))
      (u : Piece x₀ C.surfaceᶜ ⊕ Piece x₀ B) => g • u) (pieceEnds C x ∪ Subtype.val ⁻¹' B) :=
    { toFun := fun z hz p => if h : z ∈ pieceEnds C x then .inl (f (Piece.of h p)) else
        .inr (Piece.of (hz.resolve_left h) ((qmk γ).trans (p.map val)))
      map_loop := fun z hz g p => by
        show _ = pieceHom hx γ g⁻¹ • (_ : Piece x₀ C.surfaceᶜ ⊕ Piece x₀ B)
        split_ifs with h
        · rw [Sum.smul_inl, ← hfsmul, Piece.smul_of, inv_inv]
        · rw [Sum.smul_inr, map_inv, Piece.smul_of, inv_inv, toPath_pieceHom, hmap]
          refine congrArg (fun q => Sum.inr (Piece.of _ q)) ?_
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
            ← Path.Homotopic.Quotient.trans_assoc (qmk γ).symm,
            Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      map_path := fun z w hz hw p η hη => by
        by_cases h : z ∈ pieceEnds C x
        · have h' := mem_pieceEnds_of_path hBc hBC η hη (s := 0) (η.source.symm ▸ h)
          have h1 : w ∈ pieceEnds C x := η.target ▸ h' 1
          rw [dif_pos h, dif_pos h1, Piece.of_trans h h1 p η h']
        · have h' : ∀ t, η t ∉ pieceEnds C x := fun t ht =>
            h (η.source ▸ mem_pieceEnds_of_path hBc hBC η hη ht 0)
          have h1 : w ∉ pieceEnds C x := η.target ▸ h' 1
          rw [dif_neg h, dif_neg h1, hmap, ← Path.Homotopic.Quotient.trans_assoc]
          exact congrArg Sum.inr (Piece.of_trans (show (z : M) ∈ B from hz.resolve_left h)
            (show (w : M) ∈ B from hw.resolve_left h1) _ (η.map continuous_subtype_val)
            fun t => (hη t).resolve_left (h' t)) }
  have hfoot : ∀ {z : ↥(piece C x)} (h : (z : M) ∈ B) (p : Quotient (pieceBase hx) z),
      Piece.of (hB h) ((qmk γ).trans (p.map val)) =
        Piece.of (cutSet_subset_compl C hx) (qmk γ) := fun {z} h p => by
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact Piece.of_trans (cutSet_subset_compl C hx) _ _ (p.map continuous_subtype_val)
      fun t => cutSet_subset_compl C (connectedComponentIn_subset _ _ (p t).2)
  have hcut : B ⊆ cutSet C.collar := fun y hy ⟨p, _, hp⟩ => disjoint_left.1 hBC hy ⟨p, hp⟩
  refine ⟨Piece.lift L, fun w => ?_, fun w w' hww => ?_, fun a ha => ?_,
    fun g w => Piece.lift_smul L g w⟩
  · obtain ⟨z, hz, p, rfl⟩ := w.exists_of
    rw [Piece.lift_of]
    by_cases h : z ∈ pieceEnds C x
    · rw [show L.toFun z hz p = .inl (f (Piece.of h p)) from dif_pos h]
      exact hf _
    · have hzB : (z : M) ∈ B := hz.resolve_left h
      rw [show L.toFun z hz p = .inr (Piece.of hzB ((qmk γ).trans (p.map val))) from dif_neg h]
      exact hfoot hzB p
  · obtain ⟨z, hz, p, rfl⟩ := w.exists_of
    obtain ⟨z', hz', p', rfl⟩ := w'.exists_of
    rw [Piece.lift_of, Piece.lift_of] at hww
    by_cases h : z ∈ pieceEnds C x <;> by_cases h' : z' ∈ pieceEnds C x
    · rw [show L.toFun z hz p = .inl (f (Piece.of h p)) from dif_pos h,
        show L.toFun z' hz' p' = .inl (f (Piece.of h' p')) from dif_pos h'] at hww
      obtain ⟨η, hη, e⟩ := Piece.of_eq_of_iff.1 (hfinj (Sum.inl_injective hww))
      exact Piece.of_eq_of_iff.2 ⟨η, fun t => .inl (hη t), e⟩
    · rw [show L.toFun z hz p = .inl (f (Piece.of h p)) from dif_pos h,
        show L.toFun z' hz' p' = .inr _ from dif_neg h'] at hww
      exact (Sum.inl_ne_inr hww).elim
    · rw [show L.toFun z hz p = .inr _ from dif_neg h,
        show L.toFun z' hz' p' = .inl _ from dif_pos h'] at hww
      exact (Sum.inr_ne_inl hww).elim
    · rw [show L.toFun z hz p = .inr _ from dif_neg h,
        show L.toFun z' hz' p' = .inr _ from dif_neg h'] at hww
      obtain ⟨η, hη, e⟩ := Piece.of_eq_of_iff.1 (Sum.inr_injective hww)
      have hηP := mem_piece_of_path z.2 η fun t => hcut (hη t)
      let η' : Path z z' := ⟨⟨fun t => ⟨η t, hηP t⟩, η.continuous.subtype_mk _⟩,
        Subtype.ext η.source, Subtype.ext η.target⟩
      refine Piece.of_eq_of_iff.2 ⟨η', fun t => .inr (hη t), eq_of_map_eq hinj _ _ ?_⟩
      refine trans_left_cancel (qmk γ) (e.trans ?_)
      rw [hmap, ← Path.Homotopic.Quotient.trans_assoc]
      rfl
  · rcases a with a | b
    · obtain ⟨w, rfl⟩ := hfsurj a ha
      obtain ⟨z, hz, p, rfl⟩ := w.exists_of
      exact ⟨Piece.of (.inl hz) p, dif_pos hz⟩
    · obtain ⟨y, hy, q, rfl⟩ := b.exists_of
      have ha' : Piece.of (cutSet_subset_compl C hx) (qmk γ) = Piece.of (hB hy) q := Eq.symm ha
      obtain ⟨η, hη, hq⟩ := Piece.of_eq_of_iff.1 ha'
      obtain ⟨η', hη', hh⟩ := exists_pushed C η hη hx (hcut hy)
      have hP := mem_piece_of_path (mem_connectedComponentIn hx) η' hη'
      let z : ↥(piece C x) := ⟨y, η'.target ▸ hP 1⟩
      let P : Path (pieceBase hx) z := ⟨⟨fun t => ⟨η' t, hP t⟩, η'.continuous.subtype_mk _⟩,
        Subtype.ext η'.source, Subtype.ext η'.target⟩
      have hz : z ∉ pieceEnds C x := fun ⟨p, _, hp⟩ => disjoint_left.1 hBC hy ⟨p, hp⟩
      have hz' : z ∈ pieceEnds C x ∪ Subtype.val ⁻¹' B := .inr hy
      refine ⟨Piece.of hz' (qmk P), ?_⟩
      refine (dif_neg hz).trans (congrArg (fun r => Sum.inr (Piece.of hy r)) ?_)
      exact (congrArg (qmk γ).trans (Path.Homotopic.Quotient.eq.2 hh)).trans hq.symm

end UniversalPairing
