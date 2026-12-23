/-
Lemmas only: pairings by sole free squares, assembled from pieces, and the pairs in a refined chain.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.BumpVertices
import Canon.Lemmas.FloerLinks.Detection.Forest.Pairing
import Canon.Lemmas.FloerLinks.Detection.Forest.RefinedBorder
import Canon.Lemmas.FloerLinks.Detection.Forest.SharePairing
import Canon.Lemmas.FloerLinks.Detection.Refinement.SoleFree

/-!
# Pairs by sole free squares

Two vertices off the curve can be mates when a square sole free at both has their edge.  Sets
paired by this relation unite to paired sets, and when all vertices off the curve are paired this
is a pairing of the chain (`FloerLinks.Detection.nonempty_vertexPairing`).  In a refined chain
neighbours inside a square, a point inside an edge and its inner neighbour in a square alone
there, and neighbours along an edge with such a square can be mates.

## Main definitions

* `FloerLinks.Detection.CanBeMates`

## Main results

* `FloerLinks.Detection.nonempty_vertexPairing`
* `FloerLinks.Detection.canBeMates_edgePoint`, `FloerLinks.Detection.canBeMates_cell`
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (OnCoarse coarseCube)

variable {ι : Type*} {S : Finset Vertex} {next : Equiv.Perm Vertex} {sq : ι → Square}
  {τ : ι → ℤˣ}

/-- Two vertices off the curve that a square sole free at both joins by a side. -/
def CanBeMates (S : Finset Vertex) (sq : ι → Square) (τ : ι → ℤˣ) (v w : Vertex) : Prop :=
  v ∉ S ∧ w ∉ S ∧ ∃ t, (sq t).boundary v w ≠ 0 ∧ IsSoleFreeAt sq τ t v ∧ IsSoleFreeAt sq τ t w

/-- Mates either way. -/
theorem CanBeMates.symm {v w : Vertex} (h : CanBeMates S sq τ v w) : CanBeMates S sq τ w v := by
  obtain ⟨hv, hw, t, hb, hfv, hfw⟩ := h
  exact ⟨hw, hv, t, by rw [boundary_swap]; exact neg_ne_zero.2 hb, hfw, hfv⟩

/-- A family of paired sets without common points has a paired union. -/
theorem hasMates_iUnion {α κ : Type*} {R : α → α → Prop} {P : κ → Set α}
    (h : ∀ i, HasMates R (P i)) (hdis : ∀ i j, ∀ x ∈ P i, x ∈ P j → i = j) :
    HasMates R (⋃ i, P i) := by
  classical
  choose m hm using h
  refine ⟨fun x => if hx : ∃ i, x ∈ P i then m hx.choose x else x, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  have hex : ∃ i, x ∈ P i := ⟨i, hi⟩
  obtain rfl : hex.choose = i := hdis _ _ x hex.choose_spec hi
  obtain ⟨hmem, hinv, hR, hne⟩ := hm _ x hi
  have hex' : ∃ j, m hex.choose x ∈ P j := ⟨_, hmem⟩
  have e : hex'.choose = hex.choose := hdis _ _ _ hex'.choose_spec hmem
  simp only [dif_pos hex, dif_pos hex']
  exact ⟨Set.mem_iUnion.2 ⟨_, hmem⟩, by rw [e, hinv], hR, hne⟩

/-- **Paired vertices give a pairing.**  The square of two mates is chosen on their unordered
pair. -/
theorem nonempty_vertexPairing [Nonempty ι] {V : Set Vertex}
    (hV : ∀ t, ∀ v ∈ squareVertices (sq t), v ∉ S → v ∈ V)
    (h : HasMates (CanBeMates S sq τ) V) : Nonempty (VertexPairing S sq τ) := by
  classical
  obtain ⟨m, hm⟩ := h
  let joins : Sym2 Vertex → ι → Prop := fun e t => ∀ a b, e = s(a, b) →
    (sq t).boundary a b ≠ 0 ∧ IsSoleFreeAt sq τ t a
  let pick : Sym2 Vertex → ι := fun e =>
    if he : ∃ t, joins e t then he.choose else Classical.arbitrary ι
  refine ⟨⟨m, fun v => pick s(v, m v), fun t v hv hvS => ?_⟩⟩
  obtain ⟨-, hinv, ⟨-, hwS, r, hb, hfv, hfw⟩, -⟩ := hm v (hV t v hv hvS)
  have he : ∃ r, joins s(v, m v) r := ⟨r, fun a b e => by
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hb, hfv⟩, ⟨by rw [boundary_swap]; exact neg_ne_zero.2 hb, hfw⟩]⟩
  refine ⟨hwS, hinv, ?_, ?_, ?_⟩
  · simp only [hinv, Sym2.eq_swap]
  · simp only [pick, dif_pos he]
    exact (he.choose_spec _ _ rfl).1
  · simp only [pick, dif_pos he]
    exact (he.choose_spec _ _ rfl).2

variable {k : ℕ} {y : ι × Fin k × Fin k}

/-- Inside an edge the parts of a square alone there are sole free. -/
theorem isSoleFreeAt_edgePoint (hsq : Function.Injective sq)
    (hac : ∀ v, Lattice.IsAcuteAt (Set.range sq) v) {a b : Vertex} {m : ℕ}
    (h : IsAloneAt sq τ y.1 a b) (hm : 0 < m) (hmk : m < k)
    (hv : edgePoint k a b m ∈ squareVertices (refinedSquare k sq y)) :
    IsSoleFreeAt (refinedSquare k sq) (fun x => τ x.1) y (edgePoint k a b m) := by
  have hab : Adjacent a b := adjacent_of_boundary_ne_zero (right_ne_zero_of_mul h.1)
  obtain ⟨P, c, n, hn, hnk, e, hends⟩ := exists_axis_point hab hm hmk
  rw [← e] at hv ⊢
  obtain ⟨hP, hon, hcube⟩ := edgePoint_axis_spec (a := c) P hn hnk
  refine isSoleFreeAt_refined_edge hsq (hac _) hP hon ?_ hv
  rw [hcube]
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h, IsAloneAt.comm.1 h]

/-- Inside a square its parts are sole free. -/
theorem isSoleFreeAt_subdivisionPoint (hsq : Function.Injective sq)
    (hac : ∀ v, Lattice.IsAcuteAt (Set.range sq) v) {p : ℕ × ℕ} (hp : IsInnerPoint k p)
    (hv : subdivisionPoint k (sq y.1) p ∈ squareVertices (refinedSquare k sq y)) :
    IsSoleFreeAt (refinedSquare k sq) (fun x => τ x.1) y (subdivisionPoint k (sq y.1) p) :=
  isSoleFreeAt_refined_inner hsq (hac _)
    (fun q hq => (onCoarse_subdivisionPoint_iff (s := sq y.1) hp q).1 hq) hv

variable [Fintype ι] {lo hi : Vertex} {lev : ι → ℕ}

/-- **Neighbours along an edge** can be mates through a square alone with its sign there, at a
coarse end a sole free one. -/
theorem canBeMates_edgePoint (h : IsSampledChain lo hi S next sq τ lev) {r : ι} {u w : Vertex}
    (halone : IsAloneAt sq τ r u w) (hc : curveChain S next u w = 0) {m : ℕ} (hm : m < k)
    (hu : m = 0 → u ∉ S ∧ IsSoleFreeAt sq τ r u)
    (hw : m + 1 = k → w ∉ S ∧ IsSoleFreeAt sq τ r w) :
    CanBeMates (refinedCurve k S next) (refinedSquare k sq) (fun x => τ x.1)
      (edgePoint k u w m) (edgePoint k u w (m + 1)) := by
  have hab : Adjacent u w := adjacent_of_boundary_ne_zero (right_ne_zero_of_mul halone.1)
  have hk : 0 < k := by omega
  obtain ⟨g, hg₁, hg₂, -⟩ := exists_pieceSection (sq := sq) (τ := τ)
    (⟨hab, m, hm, rfl, rfl⟩ : IsPiece k u w (edgePoint k u w m) (edgePoint k u w (m + 1)))
  have hne := hg₂ r
  have hb : (refinedSquare k sq (g r)).boundary (edgePoint k u w m) (edgePoint k u w (m + 1)) ≠ 0 :=
    right_ne_zero_of_mul (hne.trans_ne halone.1)
  have hv := mem_squareVertices_of_boundary_ne_zero hb
  have hv' : edgePoint k u w (m + 1) ∈ squareVertices (refinedSquare k sq (g r)) :=
    mem_squareVertices_of_boundary_ne_zero (by rwa [boundary_swap, neg_ne_zero])
  have key : ∀ n, n ≤ k → edgePoint k u w n ∈ squareVertices (refinedSquare k sq (g r)) →
      (n = 0 → u ∉ S ∧ IsSoleFreeAt sq τ r u) → (n = k → w ∉ S ∧ IsSoleFreeAt sq τ r w) →
      edgePoint k u w n ∉ refinedCurve k S next ∧
        IsSoleFreeAt (refinedSquare k sq) (fun x => τ x.1) (g r) (edgePoint k u w n) := by
    intro n hn hmem h0 hk'
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨huS, hf⟩ := h0 rfl
      rw [edgePoint_zero] at hmem ⊢
      obtain ⟨hall, hcube⟩ := scaled_spec hk u
      exact ⟨scaled_notMem_refinedCurve h.curve huS,
        isSoleFreeAt_refined_corner (h.acute _) hall (by rw [hcube, hg₁]; exact hf) hmem⟩
    rcases hn.eq_or_lt with rfl | hlt
    · obtain ⟨hwS, hf⟩ := hk' rfl
      rw [edgePoint_self] at hmem ⊢
      obtain ⟨hall, hcube⟩ := scaled_spec hk w
      exact ⟨scaled_notMem_refinedCurve h.curve hwS,
        isSoleFreeAt_refined_corner (h.acute _) hall (by rw [hcube, hg₁]; exact hf) hmem⟩
    · exact ⟨edgePoint_notMem_refinedCurve h.curve hab hc hpos hlt,
        isSoleFreeAt_edgePoint h.injective h.acute (by rw [hg₁]; exact halone) hpos hlt hmem⟩
  obtain ⟨h₁, h₂⟩ := key m hm.le hv hu fun e => absurd e hm.ne
  obtain ⟨h₃, h₄⟩ := key (m + 1) hm hv' (fun e => absurd e (Nat.succ_ne_zero m)) hw
  exact ⟨h₁, h₃, g r, hb, h₂, h₄⟩

/-- **Neighbours at a cell of a subdivided square** can be mates when each is inside the square
or inside a side where the square is alone with its sign. -/
theorem canBeMates_cell (h : IsSampledChain lo hi S next sq τ lev) {r : ι} {c p q : ℕ × ℕ}
    (hc₁ : c.1 < k) (hc₂ : c.2 < k) (hp : IsCellCorner c p) (hq : IsCellCorner c q)
    (hadj : Adjacent (subdivisionPoint k (sq r) p) (subdivisionPoint k (sq r) q))
    (hok : ∀ x, x = p ∨ x = q → IsInnerPoint k x ∨ ∃ u w m, 0 < m ∧ m < k ∧
      curveChain S next u w = 0 ∧ IsAloneAt sq τ r u w ∧
        subdivisionPoint k (sq r) x = edgePoint k u w m) :
    CanBeMates (refinedCurve k S next) (refinedSquare k sq) (fun x => τ x.1)
      (subdivisionPoint k (sq r) p) (subdivisionPoint k (sq r) q) := by
  set y : ι × Fin k × Fin k := (r, ⟨c.1, hc₁⟩, ⟨c.2, hc₂⟩)
  have hmem : ∀ x, IsCellCorner c x →
      subdivisionPoint k (sq r) x ∈ squareVertices (refinedSquare k sq y) := fun x hx => by
    obtain ⟨e₀, e₁, e₂, e₃⟩ :=
      Square.shift_vertices ⟨scaled k (sq r).base, (sq r).plane⟩ c.1 c.2
    simp only [y, refinedSquare, mem_squareVertices, e₀, e₁, e₂, e₃, subdivisionPoint]
    obtain ⟨e | e, e' | e'⟩ := hx <;> simp [e, e']
  have key : ∀ x, IsCellCorner c x → (x = p ∨ x = q) →
      subdivisionPoint k (sq r) x ∉ refinedCurve k S next ∧
        IsSoleFreeAt (refinedSquare k sq) (fun x => τ x.1) y (subdivisionPoint k (sq r) x) := by
    intro x hx hpq
    rcases hok x hpq with hin | ⟨u, w, m, hm, hmk, hc, halone, e⟩
    · exact ⟨(refinedPatch sq h.injective (by omega) ⟨S, next, τ, lev⟩ h.curve r).notMem x hin,
        isSoleFreeAt_subdivisionPoint (y := y) h.injective h.acute hin (hmem x hx)⟩
    · rw [e]
      exact ⟨edgePoint_notMem_refinedCurve h.curve
          (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul halone.1)) hc hm hmk,
        isSoleFreeAt_edgePoint (y := y) h.injective h.acute halone hm hmk (e ▸ hmem x hx)⟩
  exact ⟨(key p hp (.inl rfl)).1, (key q hq (.inr rfl)).1, y,
    boundary_ne_zero_of_adjacent (hmem p hp) (hmem q hq) hadj, (key p hp (.inl rfl)).2,
    (key q hq (.inr rfl)).2⟩

end FloerLinks.Detection
