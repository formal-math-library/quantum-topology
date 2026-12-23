/-
Finitely many kinds of pieces mark the tori and the vertices of a tree.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.CuspVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.SideMatching

/-!
# Finitely many kinds of pieces

The tori of a tree and the groups of some of its vertices are marked by labelled pieces, of any
number of kinds.  A group acts on the tree with finitely many orbits, so finitely many of these
kinds suffice, and any larger family will do as well.  If the groups of vertices of two trees are
marked by pieces of the same kinds, then the groups of corresponding vertices are conjugate in a
common completion.

## Main definitions

* `UniversalPairing.PieceMarking.comp`: the pieces of a family of kinds.
* `UniversalPairing.IsGroupMarking`: pieces that mark the groups of vertices.

## Main results

* `UniversalPairing.IsEdgeMarking.exists_finite`: the kinds of the pieces at the tori.
* `UniversalPairing.IsGroupMarking.exists_finite`: the kinds of the pieces of the vertices.
* `UniversalPairing.IsMarkedCompletion.exists_carriesStabilizer_of_isGroupMarking`: marked groups in
  a common completion.
-/

open Function MulAction

namespace UniversalPairing

section Kinds

/-- The pieces of the kinds `k i`. -/
def PieceMarking.comp {Λ κ : Type*} {O Q P : Λ → Type*} {C X W : Type*} [Group X] [MulAction X W]
    [∀ l, MulAction X (P l)] (A : PieceMarking O Q C X W P) (k : κ → Λ) :
    PieceMarking (fun i => O (k i)) (fun i => Q (k i)) C X W fun i => P (k i) where
  col := A.col
  op i := A.op (k i)
  val i := A.val (k i)
  col_smul := A.col_smul
  op_smul i := A.op_smul (k i)
  val_smul i := A.val_smul (k i)

/-- Points in finitely many orbits have finitely many kinds. -/
theorem exists_finite_kinds {X D Λ : Type*} [Group X] [MulAction X D] {R : D → Λ → Prop}
    (hR : ∀ (x : X) {d l}, R d l → R (x • d) l) {s : Set D} (hs : s.Finite) :
    ∃ t : Set Λ, t.Finite ∧ ∀ d, (∃ x : X, x • d ∈ s) → (∃ l, R d l) → ∃ l ∈ t, R d l := by
  have := (hs.subset (Set.sep_subset s fun d => ∃ l, R d l)).to_subtype
  choose f hf using fun d : {d ∈ s | ∃ l, R d l} => d.2.2
  refine ⟨Set.range f, Set.finite_range f, fun d ⟨x, hx⟩ ⟨l, hl⟩ =>
    ⟨_, ⟨⟨x • d, hx, l, hR x hl⟩, rfl⟩, ?_⟩⟩
  simpa using hR x⁻¹ (hf ⟨x • d, hx, l, hR x hl⟩)

end Kinds

section Edges

variable {Z X : Type} {V W Λ : Type*} {Q P : Λ → Type*} [Group Z] [Group X] [MulAction X V]
  [MulAction X W] [∀ l, MulAction X (P l)] {i : X →* permLimit Z}
  {A : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) X W P} {K : Set Λ} {E : EdgeMarks V W}
  {d e f : V × V}

omit [MulAction X W] in
/-- A torus has only two sides. -/
theorem EdgeMarks.IsSeparated.eq_of_isOpposite (h : E.IsSeparated i) (hde : E.IsOpposite d e)
    (hdf : E.IsOpposite d f) : f = e :=
  (h.eq_or_eq hde hdf.symm.isSide (h.stabilizer_eq hdf)).resolve_left fun h1 =>
    hdf.ne (congrArg Prod.fst h1).symm

omit [MulAction X W] in
/-- The action carries the two sides of a torus to those of a torus. -/
theorem EdgeMarks.IsSeparated.isOpposite_smul (h : E.IsSeparated i) (hde : E.IsOpposite d e)
    (x : X) : E.IsOpposite (x • d) (x • e) where
  adj_left := (h.smul x hde.isSide).1
  adj_right := (h.smul x hde.symm.isSide).1
  mem_left := (h.smul x hde.isSide).2
  mem_right := (h.smul x hde.symm.isSide).2
  ne h1 := hde.ne (smul_left_cancel x h1)
  swap_or := hde.swap_or.imp (fun h1 => by rw [h1]; rfl) fun ⟨h1, h2⟩ => by
    refine ⟨congrArg (x • ·) h1, fun h3 => h2 ?_⟩
    have h4 := (h.smul x⁻¹ (d := (x • d).swap) ⟨(h.smul x hde.isSide).1.symm, h3⟩).2
    rwa [show (x⁻¹ • (x • d).swap).1 = d.2 from inv_smul_smul x d.2] at h4

/-- The values of equivalent pieces. -/
theorem PieceMarking.range_val_smul {O : Λ → Type*} {C : Type*} (A : PieceMarking O Q C X W P)
    {l : Λ} {w : P l} {v : V} (h : Set.range (fun q => A.val l q w) = stabilizer X v) (x : X) :
    Set.range (fun q => A.val l q (x • w)) = stabilizer X (x • v) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.coe_map, ← h, ← Set.range_comp]
  exact congrArg Set.range (funext fun q => A.val_smul l q x w)

/-- What is seen at equivalent tori. -/
theorem IsEdgeMarking.far_smul (h : IsEdgeMarking A K E) (hde : E.IsOpposite d e) (x : X) :
    E.far A.col (x • d) (x • e) = x • E.far A.col d e := by
  rw [EdgeMarks.far, EdgeMarks.far, h.near_smul x hde.adj_right hde.mem_right, A.col_smul,
    h.torus_smul x hde.adj_left hde.mem_left]
  split_ifs <;> rfl

/-- **Finitely many kinds of pieces see all tori**, and so does every larger family of kinds. -/
theorem IsEdgeMarking.exists_finite (h : IsEdgeMarking A K E) (hT : E.IsSeparated i)
    (hE : ∃ s : Finset (V × V), ∀ a b, E.tree.Adj a b → ∃ x : X, (x • a, x • b) ∈ s) :
    ∃ t : Set Λ, t.Finite ∧ ∀ {κ : Type} (k : κ → Λ), t ⊆ Set.range k →
      IsEdgeMarking (A.comp k) (k ⁻¹' K) E := by
  obtain ⟨s, hs⟩ := hE
  let D (d : V × V) (l : Λ) : Prop := l ∈ K ∧ ∃ e, E.IsOpposite d e ∧ A.col (E.near d) = 1 ∧
    ∃ w : P l, Set.range (fun q => A.val l q w) = stabilizer X d ∧ A.op l false w = E.near d ∧
      A.op l true w = E.far A.col d e
  let F (d : V × V) (l : Λ) : Prop := l ∈ K ∧ ∃ e, E.IsOpposite d e ∧ A.col (E.near d) = 0 ∧
    ∃ w : P l, Set.range (fun q => A.val l q w) = stabilizer X d ∧
      (A.op l false w = E.near d ∧ A.op l true w = E.near e ∨
        A.op l false w = E.near e ∧ A.op l true w = E.near d)
  have hD : ∀ (x : X) {d l}, D d l → D (x • d) l := by
    rintro x d l ⟨hl, e, hde, hc, w, h1, h2, h3⟩
    have h4 := h.near_smul x hde.adj_left hde.mem_left
    exact ⟨hl, x • e, hT.isOpposite_smul hde x, by rw [h4, A.col_smul, hc], x • w,
      A.range_val_smul h1 x, by rw [A.op_smul, h2, h4], by rw [A.op_smul, h3, h.far_smul hde]⟩
  have hF : ∀ (x : X) {d l}, F d l → F (x • d) l := by
    rintro x d l ⟨hl, e, hde, hc, w, h1, h2⟩
    have h4 := h.near_smul x hde.adj_left hde.mem_left
    have h5 := h.near_smul x hde.adj_right hde.mem_right
    refine ⟨hl, x • e, hT.isOpposite_smul hde x, by rw [h4, A.col_smul, hc], x • w,
      A.range_val_smul h1 x, ?_⟩
    rw [A.op_smul, A.op_smul, h4, h5]
    exact h2.imp (And.imp (congrArg _) (congrArg _)) (And.imp (congrArg _) (congrArg _))
  obtain ⟨t, ht, htD⟩ := exists_finite_kinds hD s.finite_toSet
  obtain ⟨t', ht', htF⟩ := exists_finite_kinds hF s.finite_toSet
  refine ⟨t ∪ t', ht.union ht', fun {κ} k hk => ?_⟩
  exact {
    near_smul := h.near_smul
    torus_smul := h.torus_smul
    near_eq := h.near_eq
    solid := h.solid
    fibre := h.fibre
    leaf := h.leaf
    bare := h.bare
    exists_dart := fun {d e} hde hc => by
      obtain ⟨l, hlt, hl, e', hde', -, w, hw⟩ := htD d (hs _ _ hde.adj_left)
        ((h.exists_dart hde hc).imp fun l => And.imp_right fun hw => ⟨e, hde, hc, hw⟩)
      obtain ⟨i, rfl⟩ := hk (.inl hlt)
      obtain rfl := hT.eq_of_isOpposite hde hde'
      exact ⟨i, hl, w, hw⟩
    exists_torus := fun {d e} hde hc hc' hne => by
      obtain ⟨l, hlt, hl, e', hde', -, w, hw⟩ := htF d (hs _ _ hde.adj_left)
        ((h.exists_torus hde hc hc' hne).imp fun l => And.imp_right fun hw => ⟨e, hde, hc, hw⟩)
      obtain ⟨i, rfl⟩ := hk (.inr hlt)
      obtain rfl := hT.eq_of_isOpposite hde hde'
      exact ⟨i, hl, w, hw⟩
    exists_edge := fun {l} hl w => h.exists_edge hl w }

/-- There may be other kinds of pieces. -/
theorem IsEdgeMarking.of_comp {κ : Type*} {k : κ → Λ} {L : Set κ}
    (h : IsEdgeMarking (A.comp k) L E) : IsEdgeMarking A (k '' L) E where
  near_smul := h.near_smul
  torus_smul := h.torus_smul
  near_eq := h.near_eq
  solid := h.solid
  fibre := h.fibre
  leaf := h.leaf
  bare := h.bare
  exists_dart hde hc := by
    obtain ⟨l, hl, w, hw⟩ := h.exists_dart hde hc
    exact ⟨k l, ⟨l, hl, rfl⟩, w, hw⟩
  exists_torus hde hc hc' hne := by
    obtain ⟨l, hl, w, hw⟩ := h.exists_torus hde hc hc' hne
    exact ⟨k l, ⟨l, hl, rfl⟩, w, hw⟩
  exists_edge := by
    rintro _ ⟨l, hl, rfl⟩ w
    exact h.exists_edge hl w

end Edges

section Vertices

variable {X W : Type} {V Λ C : Type*} {Q P : Λ → Type*} [Group X] [MulAction X V] [MulAction X W]
  [∀ l, MulAction X (P l)]

/-- **Pieces that mark the groups of vertices**: each solid piece that is the mark of a vertex in
`R` is seen by a piece of a kind in `K`.  The pieces of these kinds which see the mark of a vertex
carry generators of its group. -/
structure IsGroupMarking (A : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) X W P) (K : Set Λ)
    (R : Set V) (ν : V → W) : Prop where
  exists_piece {v : V} : v ∈ R → A.col (ν v) = 1 → ∃ l ∈ K, ∃ w : P l, A.op l false w = ν v
  closure_val {l : Λ} {w : P l} {v : V} : l ∈ K → v ∈ R → A.op l false w = ν v →
    Subgroup.closure (Set.range fun q => A.val l q w) = stabilizer X v

/-- **Finitely many kinds of pieces mark the groups of vertices**, and so does every larger family
of kinds. -/
theorem IsGroupMarking.exists_finite [Finite (orbitRel.Quotient X V)]
    {A : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) X W P} {K : Set Λ} {R : Set V} {ν : V → W}
    (h : IsGroupMarking A K R ν) (hν : IsVertexMark X R ν) :
    ∃ t : Set Λ, t.Finite ∧ ∀ {κ : Type} (k : κ → Λ), t ⊆ Set.range k →
      IsGroupMarking (A.comp k) (k ⁻¹' K) R ν := by
  obtain ⟨t, ht, htD⟩ := exists_finite_kinds (X := X) (D := V) (R := fun v l => v ∈ R ∧ l ∈ K ∧
    ∃ w : P l, A.op l false w = ν v) (fun x v l => fun ⟨hv, hl, w, hw⟩ => ⟨hν.smul_mem x hv, hl,
      x • w, by rw [A.op_smul, hw, hν.map_smul x hv]⟩)
    (Set.finite_range fun q : orbitRel.Quotient X V => q.out)
  refine ⟨t, ht, fun {κ} k hk => ⟨fun {v} hv hc => ?_, fun {l w v} hl => h.closure_val hl⟩⟩
  obtain ⟨l, hlt, -, hl, w, hw⟩ := htD v
    ((orbitRel_apply.1 (Quotient.mk_out (s := orbitRel X V) v)).imp fun x hx => ⟨_, hx.symm⟩)
    ((h.exists_piece hv hc).imp fun l hl => ⟨hv, hl⟩)
  obtain ⟨i, rfl⟩ := hk hlt
  exact ⟨i, hl, w, hw⟩

/-- There may be other kinds of pieces. -/
theorem IsGroupMarking.of_comp {κ : Type*} {k : κ → Λ} {L : Set κ}
    {A : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) X W P} {R : Set V} {ν : V → W}
    (h : IsGroupMarking (A.comp k) L R ν) : IsGroupMarking A (k '' L) R ν where
  exists_piece hv hc := by
    obtain ⟨l, hl, w, hw⟩ := h.exists_piece hv hc
    exact ⟨k l, ⟨l, hl, rfl⟩, w, hw⟩
  closure_val := by
    rintro _ w v ⟨l, hl, rfl⟩ hv hw
    exact h.closure_val hl hv hw

end Vertices

section Completion

variable {Λ ι : Type} {Q P P' : Λ → Type} {L M : ι → Type*} [∀ k, Group (L k)] {X Y W W' : Type}
  [Group X] [Group Y] [MulAction X W] [MulAction Y W'] [∀ l, MulAction X (P l)]
  [∀ l, MulAction Y (P' l)] {A : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) X W P}
  {B : PieceMarking (fun _ : Λ => Bool) Q (Fin 3) Y W' P'} {a : ∀ k, L k →* X} {b : ∀ k, L k →* Y}
  {m : ∀ k, M k → W ⊕ Σ l, P l} {n : ∀ k, M k → W' ⊕ Σ l, P' l} {j : Y →* permLimit X}
  {q : ι → permLimit X}
  {β : ∀ k, (W' ⊕ Σ l, P' l) → OrbitQuotient (W ⊕ Σ l, P l) (permKernel X k)}
  {V V' : Type*} [MulAction X V] [MulAction Y V'] {K : Set Λ} {R : Set V} {R' : Set V'} {ν : V → W}
  {ν' : V' → W'}

/-- The values of a piece, as a point of the marked set, generate the same group. -/
theorem PieceMarking.closure_total_val {l : Λ} (w : P l) :
    Subgroup.closure (Set.range fun c => A.total.val c (.inr ⟨l, w⟩)) =
      Subgroup.closure (Set.range fun c => A.val l c w) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨⟨l', c⟩, rfl⟩
    by_cases hl : l = l'
    · subst hl
      dsimp only
      rw [A.total_val_inr]
      exact Subgroup.subset_closure ⟨c, rfl⟩
    · simp [PieceMarking.total, hl, one_mem]
  · rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    exact Subgroup.subset_closure ⟨⟨l, c⟩, A.total_val_inr c w⟩

/-- **Vertices whose groups are marked by pieces** of the same kinds: if a vertex corresponds to
some vertex, then one element matches it with a vertex and carries its group onto that of this
vertex. -/
theorem IsMarkedCompletion.exists_carriesStabilizer_of_isGroupMarking [Group.FG X]
    [Finite (orbitRel.Quotient X (W ⊕ Σ l, P l))]
    (h : IsMarkedCompletion A.total a m B.total b n j q β) (hA : IsGroupMarking A K R ν)
    (hB : IsGroupMarking B K R' ν') (hν' : IsVertexMark Y R' ν') {v : V} (hc : A.col (ν v) = 1)
    {v' : V'} {p : permLimit X}
    (hp : MatchesMarks β R R' (fun v => .inl (ν v)) (fun v => .inl (ν' v)) v v' p) :
    ∃ v' p, MatchesMarks β R R' (fun v => .inl (ν v)) (fun v => .inl (ν' v)) v v' p ∧
      CarriesStabilizer (toPermLimit X) j v v' p := by
  obtain ⟨hv, hv', hp⟩ := hp
  obtain ⟨l, hl, w, hw⟩ := hA.exists_piece hv hc
  refine h.exists_carriesStabilizer hv (w := .inr ⟨l, w⟩) (o := ⟨l, false⟩)
    (by rw [A.total_op_inr, hw]) (by rw [A.closure_total_val, hA.closure_val hl hv hw]) ?_
  rintro (w' | ⟨l', w'⟩) r hr
  · exact absurd (h.col_eq hr) Sum.inl_ne_inr
  · obtain rfl : l' = l := Sum.inr_injective (h.col_eq hr)
    have h1 := h.corresponds_op hr ⟨l', false⟩
    rw [A.total_op_inr, B.total_op_inr, hw] at h1
    obtain ⟨y, hy⟩ := h.exists_smul_eq hp h1
    have h2 : B.op l' false w' = ν' (y • v') :=
      (Sum.inl_injective hy).symm.trans (hν'.map_smul y hv').symm
    exact ⟨y • v', hν'.smul_mem y hv', by rw [B.total_op_inr, h2],
      by rw [B.closure_total_val, hB.closure_val hl (hν'.smul_mem y hv') h2]⟩

end Completion

end UniversalPairing
