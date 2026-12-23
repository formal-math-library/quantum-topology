/-
Isomorphisms of the groups of all Seifert vertices of two trees with marks.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.Weights
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.FreeVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.MarkedVertex

/-!
# The Seifert vertices of two trees of tori

Two groups act on trees of tori, and on points and pieces with a common completion.  The Seifert
vertices are points of one colour, and their exceptional fibres are pieces of one kind.  At every
Seifert vertex of the second tree a torus is visible, or there is a piece of a kind which knows the
invariants of the vertex and of its partner.  Then the groups of all Seifert vertices of the first
tree have isomorphisms that respect the matching.

## Main definitions

* `UniversalPairing.IsSeifertMarking`: Seifert vertices as points, and their exceptional fibres.
* `UniversalPairing.IsTypedKind`: a kind of pieces that knows the invariants of vertices.
* `UniversalPairing.HasTypedPiece`: a vertex with such a piece.

## Main results

* `UniversalPairing.IsMarkedCompletion.exists_respectsMatching_of_isSeifertVertex`
-/

open Function MulAction LowDimensionalTopology LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

section Side

variable {Λ : Type*} {O Q : Λ → Type} {C : Type} {P : Λ → Type} {X W : Type} {V : Type*} [Group X]
  [MulAction X W] [∀ l, MulAction X (P l)] [MulAction X V]

/-- **The marks of the Seifert vertices.**  The vertices in `R` are points, and those of the colour
`c` are the Seifert vertices.  The pieces of the kind `κ` at such a vertex are its exceptional
fibres: the elements that generate their centraliser and have a power in common with the fibre. -/
structure IsSeifertMarking (A : PieceMarking O Q C X W P) (c : C) {κ : Λ} (o : O κ) (r : Q κ)
    (T : SimpleGraph V) (R : Set V) (ν : V → W) : Prop where
  isVertexMark : IsVertexMark X R ν
  col_eq_iff {v} : v ∈ R → (A.col (ν v) = c ↔ ∃ t : X, IsSeifertVertex T v t)
  smul_eq {v} {t x : X} : v ∈ R → IsSeifertVertex T v t → x • PowerClass.mk t = .mk t →
    x • ν v = ν v
  exists_piece {v} {t x : X} : v ∈ R → IsSeifertVertex T v t → PowerClass.mk x = .mk t →
    Subgroup.centralizer {x} ≤ Subgroup.zpowers x → ∃ p, A.op κ o p = ν v ∧ A.val κ r p = x
  mk_val {v} {t : X} {p} : v ∈ R → IsSeifertVertex T v t → A.op κ o p = ν v →
    PowerClass.mk (A.val κ r p) = .mk t ∧
      Subgroup.centralizer {A.val κ r p} ≤ Subgroup.zpowers (A.val κ r p)
  injective : Injective (A.val κ r)

/-- **The pieces of one kind know the invariants of the vertices** that they see. -/
def IsTypedKind (ε : Bool) (g : ℕ) {s : ℕ} (α : Fin s → ℕ) (β : Fin s → ℤ)
    (A : PieceMarking O Q C X W P) (T : SimpleGraph V) (R : Set V) (ν : V → W) {l : Λ} (o : O l)
    (q q' : Q l) : Prop :=
  ∀ v ∈ R, ∀ p, A.op l o p = ν v → HasSeifertChart ε g α β T v (A.val l q p) (A.val l q' p)

end Side

section Exceptional

variable {Λ : Type} {O Q : Λ → Type} {C : Type} {P : Λ → Type} {X W : Type} {V : Type*} [Group X]
  [MulAction X W] [∀ l, MulAction X (P l)] [MulAction X V] {A : PieceMarking O Q C X W P} {c : C}
  {κ : Λ} {o : O κ} {r : Q κ} {T : SimpleGraph V} {R : Set V} {ν : V → W} {v : V}

/-- The stabiliser of the point of a vertex. -/
theorem IsVertexMark.stabilizer_inl (h : IsVertexMark X R ν) (hv : v ∈ R) :
    stabilizer X (.inl (ν v) : W ⊕ Σ l, P l) = stabilizer X v := by
  ext x
  rw [mem_stabilizer_iff, mem_stabilizer_iff, Sum.smul_inl, Sum.inl_injective.eq_iff,
    ← h.map_smul x hv]
  exact h.injOn.eq_iff (h.smul_mem x hv) hv

variable {ε : Bool} {g s n : ℕ} {α : Fin s → ℕ} {β : Fin s → ℤ}

/-- The exceptional fibres of a Seifert vertex are points of the marked set of all points and
pieces. -/
theorem IsSeifertMarking.marksExceptional (h : IsSeifertMarking A c o r T R ν) (hv : v ∈ R)
    {e : stabilizer X v ≃* BorderedGroup ε g n α β} (hL : SeifertBordered.IsLarge ε g n α)
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) (he : IsSeifertVertex T v (e.symm fibre : X)) :
    MarksExceptional A.total (.inr κ) ⟨κ, o⟩ ⟨κ, r⟩
      ((MulEquiv.subgroupCongr (h.isVertexMark.stabilizer_inl hv)).trans e) := by
  refine marksExceptional_of_powerClass hL hco (fun x hx => ?_) (fun x hx hc => ?_) ?_ ?_
  · exact congrArg Sum.inl (h.smul_eq hv he hx)
  · obtain ⟨p, hp, rfl⟩ := h.exists_piece hv he hx hc
    exact ⟨.inr ⟨κ, p⟩, rfl, (A.total_op_inr o p).trans (congrArg _ hp), A.total_val_inr r p⟩
  · rintro (w | ⟨l, p⟩) hl hp
    · cases hl
    · obtain rfl : l = κ := Sum.inr_injective hl
      rw [A.total_val_inr]
      exact h.mk_val hv he (Sum.inl_injective ((A.total_op_inr o p).symm.trans hp))
  · rintro (w | ⟨l, p⟩) (w' | ⟨l', p'⟩) hl hl' hp
    · cases hl
    · cases hl
    · cases hl'
    · obtain rfl : l = κ := Sum.inr_injective hl
      obtain rfl : l' = l := Sum.inr_injective hl'
      rw [A.total_val_inr, A.total_val_inr] at hp
      rw [h.injective hp]

end Exceptional

section Typed

variable {Λ : Type*} {O Q : Λ → Type} {C : Type} {P P' : Λ → Type} {X Y W W' : Type} {V V' : Type*}
  [Group X] [Group Y] [MulAction X W] [MulAction Y W'] [∀ l, MulAction X (P l)]
  [∀ l, MulAction Y (P' l)] [MulAction X V] [MulAction Y V']

/-- **A typed piece at a vertex**: a piece of a kind which knows the invariants of the vertices of
the first tree sees the vertex `v`, and it knows its invariants, too. -/
def HasTypedPiece (A : PieceMarking O Q C X W P) (B : PieceMarking O Q C Y W' P')
    (T : SimpleGraph V) (T' : SimpleGraph V') (R : Set V) (ν : V → W) (ν' : V' → W') (v : V') :
    Prop :=
  ∃ (l : Λ) (o : O l) (q q' : Q l) (ε : Bool) (g r : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ),
    IsTypedKind ε g α β A T R ν o q q' ∧ ∃ (p : P' l) (n : ℕ)
      (e : stabilizer Y v ≃* BorderedGroup ε g n α β) (a : Fin n → V') (m : Fin n) (s : ℤˣ) (k : ℤ),
        SeifertBordered.IsLarge ε g n α ∧ IsSeifertChart T' v e a ∧ B.op l o p = ν' v ∧
          (e.symm (fibre ^ (s : ℤ)) : Y) = B.val l q p ∧
            (e.symm (periph m ^ (s : ℤ) * fibre ^ k) : Y) = B.val l q' p

end Typed

section Sides

variable {Λ : Type} {O Q : Λ → Type} {C ι : Type} {L M : ι → Type*} [∀ i, Group (L i)]
  {P P' : Λ → Type} {X Y W W' : Type} {V V' : Type*} [Group X] [Group Y] [MulAction X W]
  [MulAction Y W'] [∀ l, MulAction X (P l)] [∀ l, MulAction Y (P' l)] [MulAction X V]
  [MulAction Y V'] {A : PieceMarking O Q C X W P} {B : PieceMarking O Q C Y W' P'}
  {T : SimpleGraph V} {T' : SimpleGraph V'} {R : Set V} {R' : Set V'} {ν : V → W} {ν' : V' → W'}
  {S : Set V} {S' : Set V'} {N : V → V' → permLimit X → Prop} {θ : ∀ i, L i →* X}
  {θ' : ∀ i, L i →* Y} {m : ∀ i, M i → W ⊕ Σ l, P l} {m' : ∀ i, M i → W' ⊕ Σ l, P' l}
  {j : Y →* permLimit X} {k : ι → permLimit X}
  {γ : ∀ k, (W' ⊕ Σ l, P' l) → OrbitQuotient (W ⊕ Σ l, P l) (permKernel X k)} {c : C} {κ : Λ}
  {o : O κ} {r : Q κ}

/-- **Isomorphisms of the groups of all Seifert vertices** that respect the matching. -/
theorem IsMarkedCompletion.exists_respectsMatching_of_isSeifertVertex [Group.FG X]
    [Finite (orbitRel.Quotient X (W ⊕ Σ l, P l))] [Group.ResiduallyFinite X]
    [Group.ResiduallyFinite Y] (h : IsMarkedCompletion A.total θ m B.total θ' m' j k γ)
    (hA : IsSeifertMarking A c o r T R ν) (hB : IsSeifertMarking B c o r T' R' ν')
    (hV : IsVertexMatching j T T' S S' N)
    (hd : IsDartMatching (toPermLimit X) j T T' (MatchesDarts j T T' N))
    (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
    (hadj' : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b))
    (hex : ∀ d : V × V, T.Adj d.1 d.2 → ∃ d' p, MatchesDarts j T T' N d d' p)
    (hex' : ∀ d' : V' × V', T'.Adj d'.1 d'.2 → ∃ d p, MatchesDarts j T T' N d d' p) (hR : R ⊆ S)
    (hN : ∀ {v v' p}, v ∈ R → (N v v' p ↔ v' ∈ R' ∧ Corresponds γ (.inl (ν' v')) (.inl (ν v)) p))
    (hP : ∀ v, SeesLargePrimes X T v) (hP' : ∀ v, SeesLargePrimes Y T' v)
    {v : V} (hv : v ∈ R) {t : X} (ht : IsSeifertVertex T v t)
    (htype : ∀ v' p, N v v' p → ∀ t : Y, IsSeifertVertex T' v' t →
      (∃ b, T'.Adj v' b ∧ SeesTorus Y T' v' b t) ∨ HasTypedPiece A B T T' {v} ν ν' v') :
    ∃ (v' : V') (φ : stabilizer X v ≃* stabilizer Y v'),
      RespectsMatching (toPermLimit X) j T (MatchesDarts j T T' N) φ := by
  have hj := h.isCompletionMap.injective
  obtain ⟨ε, g, s, n, α, β, e, a, hL, hco, rfl, ha⟩ := id ht.exists_chart
  obtain ⟨⟨v', b₀⟩, p, hp⟩ := hex (v, a ⟨0, hL.bordered⟩) (ha.adj _)
  obtain ⟨hv', hcor⟩ := (hN hv).1 hp.2.2.1
  obtain ⟨t', ht'⟩ := (hB.col_eq_iff hv').1
    ((Sum.inl_injective (h.col_eq hcor)).trans ((hA.col_eq_iff hv).2 ⟨_, ht⟩))
  refine ⟨v', ?_⟩
  rcases htype v' p hp.2.2.1 t' ht' with ⟨b, hb, hvis⟩ | hty
  · obtain ⟨ε', g', s', n', α', β', e', a', hL', hco', rfl, ha'⟩ := id ht'.exists_chart
    exact h.exists_respectsMatching_of_seesTorus hV hd hadj hadj' hex hex' hL hL' hco hco' (hR hv)
      hp.2.2.1 hcor ha ha' (hP v) (hP' v') (hA.isVertexMark.stabilizer_inl hv)
      (hB.isVertexMark.stabilizer_inl hv') (hA.marksExceptional hv hL hco ht)
      (hB.marksExceptional hv' hL' hco' ht') hb hvis
  · obtain ⟨l, o₁, q, q', ε', g', s', α', β', hl, z', n', e', a', i, u, d, hL', ha', hz', hq,
      hq'⟩ := hty
    -- the piece of the first tree that corresponds to the typed piece
    obtain ⟨w | ⟨l', z⟩, p₁, hp₁⟩ := h.exists_corresponds (.inr ⟨l, z'⟩)
    · exact (Sum.inr_ne_inl (h.col_eq hp₁)).elim
    obtain rfl : l = l' := Sum.inr_injective (h.col_eq hp₁)
    have h1 := h.corresponds_op hp₁ ⟨l, o₁⟩
    rw [B.total_op_inr, A.total_op_inr, hz'] at h1
    obtain ⟨x, hx⟩ := h1.exists_smul_eq hcor
    have hz : A.op l o₁ (x • z) = ν v := (A.op_smul _ _ _ _).trans (Sum.inl_injective hx)
    have h2 := h.corresponds_smul hp₁ 1 x
    have h3 := h.corresponds_smul h1 1 x
    rw [one_smul, hx] at h3
    rw [one_smul, Sum.smul_inr, Sigma.smul_mk] at h2
    have hval := fun q => h.map_val_eq h2 ⟨l, q⟩
    simp only [PieceMarking.total_val_inr] at hval
    exact hV.exists_respectsMatching_of_hasSeifertChart hd hadj hadj' h.isCompletionMap hj hex hex'
      hL' (hR hv) ((hN hv).2 ⟨hv', h3⟩) ha' (hP v) (hP' v') (hl v rfl _ hz) (hq ▸ hval q)
      (hq' ▸ hval q')

end Sides

end UniversalPairing
