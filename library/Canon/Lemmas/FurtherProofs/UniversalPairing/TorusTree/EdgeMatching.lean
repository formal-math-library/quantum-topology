/-
The edges of two trees of tori are matched in a common completion of the marks next to them.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.CuspVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.SideMatching

/-!
# Edges in a common completion of the marks next to them

The groups of two parts of closed manifolds have a common completion, over the marks and over the
pieces at the tori that see the marks on both sides.  Then every edge of the one tree of tori is
matched with an edge of the other tree: one element of the completion matches both ends and carries
the group of the torus onto that of a torus.

## Main results

* `UniversalPairing.IsMarkedCompletion.isSideMatching`: corresponding marks and pieces.
* `UniversalPairing.IsSideMatching.exists_matchesDarts`: every edge of the first tree.
* `UniversalPairing.IsSideMatching.exists_matchesDarts_right`: every edge of the second tree.
-/

open Function MulAction

namespace UniversalPairing

variable {Λ ι : Type} {Q P P' : Λ → Type} {L M : ι → Type*} [∀ k, Group (L k)] {X Y W W' : Type}
  [Group X] [Group Y] [MulAction X W] [MulAction Y W'] [∀ l, MulAction X (P l)]
  [∀ l, MulAction Y (P' l)] {A : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) X W P}
  {B : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) Y W' P'} {a : ∀ k, L k →* X}
  {b : ∀ k, L k →* Y} {m : ∀ k, M k → W} {n : ∀ k, M k → W'} {j : Y →* permLimit X}
  {q : ι → permLimit X}
  {β : ∀ k, (W' ⊕ Σ l, P' l) → OrbitQuotient (W ⊕ Σ l, P l) (permKernel X k)}
  {V V' : Type*} [MulAction X V] [MulAction Y V'] {E : EdgeMarks V W} {E' : EdgeMarks V' W'}
  {K : Set Λ} {o : ι → V} {o' : ι → V'}

theorem IsVertexMark.inl {R : Set V} {ν : V → W} (h : IsVertexMark X R ν) {U : Type}
    [MulAction X U] : IsVertexMark X R fun v => (.inl (ν v) : W ⊕ U) where
  smul_mem := h.smul_mem
  map_smul x _ hv := congrArg Sum.inl (h.map_smul x hv)
  injOn _ hv _ hw hvw := h.injOn hv hw (Sum.inl_injective hvw)

namespace IsMarkedCompletion

variable (h : IsMarkedCompletion A.total a (fun k z => .inl (m k z)) B.total b
  (fun k z => .inl (n k z)) j q β)
include h

/-- **Corresponding marks and pieces.** -/
theorem isSideMatching [Group.FG X] [Finite (orbitRel.Quotient X (W ⊕ Σ l, P l))]
    (hT : E.IsSeparated (toPermLimit X)) (hT' : E'.IsSeparated j) (hE : IsEdgeMarking A K E)
    (hE' : IsEdgeMarking B K E') (hm : IsVertexMark X E.inner E.mark)
    (hm' : IsVertexMark Y E'.inner E'.mark)
    (hl : ∀ v ∈ E.inner, ∃ x y : X, x • v = v ∧ y • v = v ∧ ¬ Commute (x * x) (y * y))
    (hl' : ∀ v ∈ E'.inner, ∃ x y : Y, x • v = v ∧ y • v = v ∧ ¬ Commute (x * x) (y * y))
    (ho : ∀ (k l : ι) (x : X), x • o k = o l →
      ∃ y : Y, y • o' k = o' l ∧ j y = q l * toPermLimit X x * (q k)⁻¹)
    (ho' : ∀ (k l : ι) (y : Y), y • o' k = o' l →
      ∃ x : X, x • o k = o l ∧ j y = q l * toPermLimit X x * (q k)⁻¹)
    (hEo : E.outer = boundaryVertices X o) (hEo' : E'.outer = boundaryVertices Y o')
    (hd : Disjoint E.inner E.outer) (hd' : Disjoint E'.inner E'.outer)
    (hout : ∀ k v, E.tree.Adj (o k) v → ∃ v', E'.tree.Adj (o' k) v' ∧
      Corresponds β (.inl (E'.near (o' k, v'))) (.inl (E.near (o k, v))) (q k) ∧
        CarriesStabilizer (toPermLimit X) j (o k, v) (o' k, v') (q k))
    (hout' : ∀ k v', E'.tree.Adj (o' k) v' → ∃ v, E.tree.Adj (o k) v ∧
      Corresponds β (.inl (E'.near (o' k, v'))) (.inl (E.near (o k, v))) (q k) ∧
        CarriesStabilizer (toPermLimit X) j (o k, v) (o' k, v') (q k)) :
    IsSideMatching (toPermLimit X) j A B K E E' (fun w w' p => Corresponds β (.inl w') (.inl w) p)
      (fun l w w' p => Corresponds β (.inr ⟨l, w'⟩) (.inr ⟨l, w⟩) p)
      fun v v' p => MatchesMarks β E.inner E'.inner (fun v => .inl (E.mark v))
        (fun v => .inl (E'.mark v)) v v' p ∨ MatchesBoundary j q o o' v v' p where
  tree_left := hT
  tree_right := hT'
  marks_left := hE
  marks_right := hE'
  injOn_left := hm.injOn
  injOn_right := hm'.injOn
  large_left := hl _
  large_right := hl' _
  points := by
    have h1 := h.isOrbitMatching (X := X) (Y := Y) (R := Set.univ) (R' := Set.univ) (ν := .inl)
      (ν' := .inl) ⟨fun _ _ _ => trivial, fun _ _ _ => rfl, Sum.inl_injective.injOn⟩
      ⟨fun _ _ _ => trivial, fun _ _ _ => rfl, Sum.inl_injective.injOn⟩
    convert h1 using 4
    simp [MatchesMarks]
  vertices := by
    rw [hEo] at hd ⊢
    rw [hEo'] at hd' ⊢
    exact (h.isOrbitMatching hm.inl hm'.inl).or (isOrbitMatching_matchesBoundary ho ho') hd hd'
  col_eq hp := (Sum.inl_injective (h.col_eq hp)).symm
  exists_left {l} w' := by
    obtain ⟨w | ⟨l', w⟩, p, hp⟩ := h.exists_corresponds (.inr ⟨l, w'⟩)
    · exact absurd (h.col_eq hp) Sum.inr_ne_inl
    · obtain rfl : l = l' := Sum.inr_injective (h.col_eq hp)
      exact ⟨w, p, hp⟩
  exists_right {l} w := by
    obtain ⟨w' | ⟨l', w'⟩, p, hp⟩ := h.exists_corresponds_right (.inr ⟨l, w⟩)
    · exact absurd (h.col_eq hp) Sum.inl_ne_inr
    · obtain rfl : l' = l := Sum.inr_injective (h.col_eq hp)
      exact ⟨w', p, hp⟩
  op {l w w' p} o hp := by
    have h1 := h.corresponds_op hp ⟨l, o⟩
    rwa [PieceMarking.total_op_inr, PieceMarking.total_op_inr] at h1
  val {l w w' p} c hp := by
    have h1 := h.map_val_eq hp ⟨l, c⟩
    rwa [PieceMarking.total_val_inr, PieceMarking.total_val_inr] at h1
  inner h1 h2 h3 := .inl ⟨h1, h2, h3⟩
  mem_outer := by
    rintro v v' p (⟨h1, h2, -⟩ | ⟨k, x, y, hx, hy, -⟩)
    · exact iff_of_false (fun h3 => hd.ne_of_mem h1 h3 rfl) fun h3 => hd'.ne_of_mem h2 h3 rfl
    · exact iff_of_true (hEo ▸ ⟨k, x, hx⟩) (hEo' ▸ ⟨k, y, hy⟩)
  outer_left {d} h1 h2 := by
    rw [hEo] at h2
    obtain ⟨k, x, hx⟩ := h2
    obtain ⟨v, rfl⟩ : ∃ v, d = x • (o k, v) :=
      ⟨x⁻¹ • d.2, Prod.ext hx.symm (smul_inv_smul _ _).symm⟩
    have h3 := (hT.smul x⁻¹ ⟨h1, hEo ▸ .inr ⟨k, x, rfl⟩⟩)
    rw [inv_smul_smul] at h3
    obtain ⟨v', h4, h5, h6⟩ := hout k v h3.1
    refine ⟨(o' k, v'), q k * (toPermLimit X x)⁻¹, ⟨h4, hEo' ▸ .inr ⟨k, 1, one_smul _ _⟩⟩, .inr ?_,
      ?_, (CarriesStabilizer.of_smul _ x _).symm.trans h6⟩
    · exact ⟨k, x, 1, rfl, one_smul _ _, by simp [one_mem]⟩
    · rw [hE.near_smul x h3.1 h3.2]
      simpa using h.corresponds_smul h5 1 x
  outer_right {d'} h1 h2 := by
    rw [hEo'] at h2
    obtain ⟨k, y, hy⟩ := h2
    obtain ⟨v', rfl⟩ : ∃ v', d' = y • (o' k, v') :=
      ⟨y⁻¹ • d'.2, Prod.ext hy.symm (smul_inv_smul _ _).symm⟩
    have h3 := hT'.smul y⁻¹ ⟨h1, hEo' ▸ .inr ⟨k, y, rfl⟩⟩
    rw [inv_smul_smul] at h3
    obtain ⟨v, h4, h5, h6⟩ := hout' k v' h3.1
    refine ⟨(o k, v), j y * q k, ⟨h4, hEo ▸ .inr ⟨k, 1, one_smul _ _⟩⟩, .inr ?_, ?_,
      h6.trans (.of_smul j y _)⟩
    · exact ⟨k, 1, y, one_smul _ _, rfl, by simp [one_mem]⟩
    · rw [hE'.near_smul y h3.1 h3.2]
      simpa using h.corresponds_smul h5 y 1

end IsMarkedCompletion

section Darts

variable {C : W → W' → permLimit X → Prop} {D : ∀ l, P l → P' l → permLimit X → Prop}
  {N : V → V' → permLimit X → Prop} (h : IsSideMatching (toPermLimit X) j A B K E E' C D N)
include h

/-- **Every edge of the first tree is matched with an edge.**  If there is no condition at the first
end, then the same element matches another neighbour of this end. -/
theorem IsSideMatching.exists_matchesDarts
    (hmem : ∀ a b, E.tree.Adj a b → a ∈ E.inner ∪ E.outer ∨ b ∈ E.inner ∪ E.outer) {d : V × V}
    (hd : E.tree.Adj d.1 d.2) : ∃ d' p, MatchesDarts j E.tree E'.tree (fun v v' p => N v v' p ∨
      v ∉ E.inner ∪ E.outer ∧ v' ∉ E'.inner ∪ E'.outer) d d' p ∧ (d.1 ∉ E.inner ∪ E.outer →
        ∃ c c', E.tree.Adj d.1 c ∧ c ≠ d.2 ∧ E'.tree.Adj d'.1 c' ∧ c' ≠ d'.2 ∧ N c c' p) := by
  obtain ⟨d', p, h1, h2, h3, h4, h5⟩ := h.exists_matches_edge hmem hd
  exact ⟨d', p, ⟨hd, h1, h2, h3, h4⟩, h5⟩

/-- **Every edge of the second tree is matched with an edge.** -/
theorem IsSideMatching.exists_matchesDarts_right
    (hmem : ∀ a b, E'.tree.Adj a b → a ∈ E'.inner ∪ E'.outer ∨ b ∈ E'.inner ∪ E'.outer)
    {d' : V' × V'} (hd : E'.tree.Adj d'.1 d'.2) : ∃ d p, MatchesDarts j E.tree E'.tree
      (fun v v' p => N v v' p ∨ v ∉ E.inner ∪ E.outer ∧ v' ∉ E'.inner ∪ E'.outer) d d' p := by
  obtain ⟨d, p, h1, h2, h3, h4, -⟩ := h.symm.exists_matches_edge hmem hd
  exact ⟨d, p⁻¹, h1, hd, h2.imp_right And.symm, h3.imp_right And.symm, h4.symm⟩

end Darts

end UniversalPairing
