/-
Lemmas only: the vertices of a middle chain fall into edge, single and square pieces.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.EdgePattern
import Canon.Lemmas.FloerLinks.Detection.Forest.InnerMates
import Canon.Lemmas.FloerLinks.Detection.Forest.MiddlePieces
import Canon.Lemmas.FloerLinks.Detection.Forest.MiddleShares
import Canon.Lemmas.FloerLinks.Detection.Forest.MiddleSpots

/-!
# The pieces of a middle chain

A *middle choice* (`FloerLinks.Detection.MiddleChoice`) records owners, bits, the places of the
single points on the edges refined nine times and the bumps of the squares.  It cuts the vertices
off the curve into pieces: for every edge its claimed ends and its points that are no singles, for
every wanting side its single with the inner neighbour, for every square its inner share.  There
is one for every chain with even owners (`FloerLinks.Detection.nonempty_middleChoice`), and no
two pieces meet (`FloerLinks.Detection.MiddleChoice.eq_of_mem_piece`).
-/

open Grid.Cubical Finset

namespace FloerLinks.Detection

open FloerLinks.Lattice (OnCoarse)

/-- A point of a subdivided square or above one of its spots. -/
def IsSquarePoint (x : (ℕ × ℕ) × Bool) : Prop :=
  IsInnerPoint 9 x.1 ∧ (x.2 = true → 2 ≤ x.1.1 ∧ x.1.1 ≤ 7 ∧ 2 ≤ x.1.2 ∧ x.1.2 ≤ 7)

variable {ι : Type*} {sq : ι → Square}

/-- The vertex of such a point. -/
def squarePointVertex (sq : ι → Square) (r : ι) (x : (ℕ × ℕ) × Bool) : Vertex :=
  spotPoint 9 (sq r) x.1 x.2

/-- Such points tell their square and place. -/
theorem eq_of_squarePointVertex_eq (hsq : Function.Injective sq) {r r' : ι}
    {x y : (ℕ × ℕ) × Bool} (hx : IsSquarePoint x) (hy : IsSquarePoint y)
    (e : squarePointVertex sq r x = squarePointVertex sq r' y) : r = r' ∧ x = y := by
  obtain ⟨⟨p₁, p₂⟩, off⟩ := x
  obtain ⟨⟨q₁, q₂⟩, off'⟩ := y
  have hdeep : ∀ {r r' : ι} {p q : ℕ × ℕ}, IsInnerPoint 9 p →
      (2 ≤ q.1 ∧ q.1 ≤ 7 ∧ 2 ≤ q.2 ∧ q.2 ≤ 7) →
      spotPoint 9 (sq r) p false ≠ spotPoint 9 (sq r') q true := fun {r r' p q} hp hq e => by
    have hon : OnCoarse 9 (spotPoint 9 (sq r') q true) (sq r).plane :=
      e ▸ (onCoarse_subdivisionPoint_iff hp _).2 rfl
    exact Bool.noConfusion (onCoarse_spotPoint hq.1 (by omega) hq.2.2.1 (by omega) hon).2
  cases off <;> cases off'
  · obtain ⟨rfl, h⟩ := eq_of_subdivisionPoint_eq hsq hx.1 hy.1 e
    exact ⟨rfl, Prod.ext h rfl⟩
  · exact absurd e (hdeep hx.1 (hy.2 rfl))
  · exact absurd e.symm (hdeep hy.1 (hx.2 rfl))
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hx.2 rfl
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hy.2 rfl
    obtain ⟨hs, hp, -⟩ := spotPoint_injective h₁ (by omega) h₃ (by omega) g₁ (by omega) g₃
      (by omega) e
    exact ⟨hsq hs, Prod.ext hp rfl⟩

/-- Such a point is not on an edge. -/
theorem squarePointVertex_ne_edgePoint {r : ι} {x : (ℕ × ℕ) × Bool} (hx : IsSquarePoint x)
    {u w : Vertex} (hab : Adjacent u w) {m : ℕ} (hm : m ≤ 9) :
    squarePointVertex sq r x ≠ edgePoint 9 u w m := by
  obtain ⟨p, off⟩ := x
  cases off
  · exact subdivisionPoint_ne_edgePoint hx.1 hab hm
  intro e
  obtain ⟨P, hP⟩ : ∃ P, OnCoarse 9 (edgePoint 9 u w m) P := by
    rcases Nat.eq_zero_or_pos m with rfl | hm₀
    · rw [edgePoint_zero]
      exact ⟨.xy, (scaled_spec (by omega) u).1 _⟩
    rcases hm.eq_or_lt with rfl | hlt
    · rw [edgePoint_self]
      exact ⟨.xy, (scaled_spec (by omega) w).1 _⟩
    obtain ⟨P, c, n, hn, hnk, e', -⟩ := exists_axis_point hab hm₀ hlt
    exact ⟨_, e' ▸ (edgePoint_axis_spec P hn hnk).2.1 true⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx.2 rfl
  exact Bool.noConfusion (onCoarse_spotPoint h₁ (by omega) h₃ (by omega) (e ▸ hP)).2

/-- The sides of a square are adjacent vertices. -/
theorem adjacent_sideEnds (s : Square) (e : CellSide) :
    Adjacent (sideEnds s e).1 (sideEnds s e).2 :=
  adjacent_of_boundary_ne_zero (boundary_sideEnds_ne_zero s e)

/-- No side runs backwards along another. -/
theorem sideEnds_ne_swap (s s' : Square) (e e' : CellSide) :
    sideEnds s e ≠ (sideEnds s' e').swap := fun h => by
  have := level_sideEnds s e
  have := level_sideEnds s' e'
  rw [h] at *
  simp only [Prod.fst_swap, Prod.snd_swap] at *
  omega

open Classical in
/-- Whether the end `u` of an edge is claimed on it. -/
noncomputable def claimBit (own : Vertex → Option ι) (sq : ι → Square) (u w : Vertex) : Bool :=
  decide (∃ r, Claims own sq r u w)

variable [Fintype ι]

open Classical in
/-- The places of the single points on the four sides of a square. -/
noncomputable def middleSingles (wants : Vertex → Vertex → Finset ι) (sq : ι → Square)
    (place : Vertex → Vertex → ι → ℕ) (r : ι) : Fin 4 → Option (Fin 4) := fun i =>
  if r ∈ wants (sideEnds (sq r) (roundSide i)).1 (sideEnds (sq r) (roundSide i)).2 then
    some (roundPlace i (place (sideEnds (sq r) (roundSide i)).1
      (sideEnds (sq r) (roundSide i)).2 r))
  else none

open Classical in
/-- Owners, bits, places of single points and bumps for a middle chain. -/
structure MiddleChoice (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square)
    (τ : ι → ℤˣ) where
  /-- The owners. -/
  own : Vertex → Option ι
  /-- The bits on interior edges. -/
  bit : Sym2 Vertex → ZMod 2
  /-- The places of the single points. -/
  place : Vertex → Vertex → ι → ℕ
  /-- The bumps of each square. -/
  bumps : ι → List (ℕ × ℕ)
  /-- Owners are sole free and off the curve. -/
  own_spec : ∀ v r, own v = some r → v ∉ S ∧ IsSoleFreeAt sq τ r v
  /-- Every vertex off the curve has one. -/
  own_isSome : ∀ t v, v ∈ squareVertices (sq t) → v ∉ S → (own v).isSome
  /-- Singles stand in the middle. -/
  place_mem : ∀ u w, ∀ r ∈ wanting S next sq τ own bit u w, 3 ≤ place u w r ∧ place u w r ≤ 6
  /-- Singles of different squares stand apart. -/
  place_injOn : ∀ u w, Set.InjOn (place u w) ↑(wanting S next sq τ own bit u w)
  /-- The rest of each edge is paired along it. -/
  edge_mates : ∀ u w, HasMates (fun m m' => m' = m + 1 ∨ m = m' + 1)
    {m | m ≤ 9 ∧ (m = 0 → claimBit own sq u w = true) ∧ (m = 9 → claimBit own sq w u = true) ∧
      ∀ r ∈ wanting S next sq τ own bit u w, m ≠ place u w r}
  /-- The bumps are inside. -/
  bumps_inner : ∀ r, ∀ b ∈ bumps r, IsInnerSpot 9 b
  /-- The bumps of a square are apart. -/
  bumps_apart : ∀ r, (bumps r).Pairwise AreApart
  /-- The inner shares are paired. -/
  share_mates : ∀ r, HasMates (ArePointNeighbours (bumps r))
    (innerShare (middleSingles (wanting S next sq τ own bit) sq place r) (bumps r))

variable {S : Finset Vertex} {next : Equiv.Perm Vertex} {τ : ι → ℤˣ} {lo hi : Vertex}
  {lev : ι → ℕ}

open Classical in
/-- **Chains with even owners have middle choices.** -/
theorem nonempty_middleChoice (h : IsSampledChain lo hi S next sq τ lev)
    (heven : HasEvenOwners S next sq τ) : Nonempty (MiddleChoice S next sq τ) := by
  obtain ⟨own, bit, hown, hsome, hbit⟩ := heven.exists_shares
  have hplaces := fun u w => exists_edgePlaces (wanting S next sq τ own bit u w)
    (claimBit own sq u w) (claimBit own sq w u) (card_wanting h hown u w).1 (by
      refine (card_wanting h hown u w).2.trans (congrArg (· % 2) ?_)
      by_cases h₁ : ∃ r, Claims own sq r u w <;> by_cases h₂ : ∃ r, Claims own sq r w u <;>
        simp [claimBit, h₁, h₂])
  choose place hrange hinjOn hedge using hplaces
  have hd : ∀ r, (singlePoints
      (middleSingles (wanting S next sq τ own bit) sq place r)).length % 2 = 0 := fun r => by
    refine Nat.even_iff.1 ((ZMod.natCast_eq_zero_iff_even).1 ?_)
    have hz : ∀ z : ZMod 2, (if z = 1 then 1 else 0) = z := by decide
    have hterm : ∀ i,
        (if (middleSingles (wanting S next sq τ own bit) sq place r i).isSome then (1 : ZMod 2)
          else 0) = wantedBit S next sq τ own bit r (sideEnds (sq r) (roundSide i)).1
            (sideEnds (sq r) (roundSide i)).2 := fun i => by
      rw [← hz (wantedBit S next sq τ own bit r _ _)]
      simp only [middleSingles, wanting, mem_filter, mem_univ, true_and]
      split_ifs <;> simp_all
    simp only [length_singlePoints, hterm, Fin.sum_univ_four]
    exact sum_wantedBit_eq_zero hown hbit r
  choose B hB hapart hboard using fun r =>
    exists_innerMates (middleSingles (wanting S next sq τ own bit) sq place r) (hd r)
  exact ⟨⟨own, bit, place, B, hown, hsome, hrange, hinjOn, hedge, hB, hapart, hboard⟩⟩

namespace MiddleChoice

variable (C : MiddleChoice S next sq τ)

/-- The squares that want a single point of an edge. -/
noncomputable def wants : Vertex → Vertex → Finset ι :=
  wanting S next sq τ C.own C.bit

/-- The place of the single point of a square on its side. -/
noncomputable def singleAt (r : ι) (i : Fin 4) : ℕ :=
  C.place (sideEnds (sq r) (roundSide i)).1 (sideEnds (sq r) (roundSide i)).2 r

/-- The square wants a single point of its side. -/
def HasSingle (r : ι) (i : Fin 4) : Prop :=
  r ∈ C.wants (sideEnds (sq r) (roundSide i)).1 (sideEnds (sq r) (roundSide i)).2

/-- The inner share of a square. -/
noncomputable def share (r : ι) : Set ((ℕ × ℕ) × Bool) :=
  innerShare (middleSingles C.wants sq C.place r) (C.bumps r)

/-- The edge is a side, read upwards, off the curve. -/
def IsOpenEdge (_ : MiddleChoice S next sq τ) (uw : Vertex × Vertex) : Prop :=
  (∃ r e, sideEnds (sq r) e = uw) ∧ curveChain S next uw.1 uw.2 = 0

/-- The pieces. -/
noncomputable def piece : (Vertex × Vertex) ⊕ (ι × Fin 4) ⊕ ι → Set Vertex
  | .inl uw => {v | C.IsOpenEdge uw ∧ ∃ m, m ≤ 9 ∧
      (m = 0 → claimBit C.own sq uw.1 uw.2 = true) ∧
      (m = 9 → claimBit C.own sq uw.2 uw.1 = true) ∧
      (∀ r ∈ C.wants uw.1 uw.2, m ≠ C.place uw.1 uw.2 r) ∧ v = edgePoint 9 uw.1 uw.2 m}
  | .inr (.inl (r, i)) => {v | C.HasSingle r i ∧
      (v = edgePoint 9 (sideEnds (sq r) (roundSide i)).1 (sideEnds (sq r) (roundSide i)).2
          (C.singleAt r i) ∨
        v = squarePointVertex sq r (inwardPoint i (C.singleAt r i), false))}
  | .inr (.inr r) => squarePointVertex sq r '' C.share r

/-- The singles listed in a square. -/
theorem mem_singles {r : ι} {p : ℕ × ℕ} :
    p ∈ singlePoints (middleSingles C.wants sq C.place r) ↔
      ∃ i, C.HasSingle r i ∧ p = inwardPoint i (C.singleAt r i) := by
  classical
  simp only [mem_singlePoints, middleSingles]
  refine exists_congr fun i => ?_
  by_cases hi : r ∈ C.wants (sideEnds (sq r) (roundSide i)).1 (sideEnds (sq r) (roundSide i)).2
  · simp [HasSingle, hi, inwardPoint, singleAt]
  · simp [HasSingle, hi]

/-- Singles stand in the middle of their sides. -/
theorem singleAt_mem {r : ι} {i : Fin 4} (h : C.HasSingle r i) :
    3 ≤ C.singleAt r i ∧ C.singleAt r i ≤ 6 :=
  C.place_mem _ _ r h

/-- The inner neighbour of a single is a point of the square, off the middles of its spots. -/
theorem inward_spec {r : ι} {i : Fin 4} (h : C.HasSingle r i) :
    IsSquarePoint (inwardPoint i (C.singleAt r i), false) ∧
      ∀ b ∈ C.bumps r, inwardPoint i (C.singleAt r i) ≠ (b.1 + 1, b.2 + 1) := by
  obtain ⟨hm, hm'⟩ := C.singleAt_mem h
  refine ⟨⟨(inwardPoint_spec i _ (by omega) hm).1, fun e => Bool.noConfusion e⟩, fun b hb e => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := C.bumps_inner r b hb
  have hring : ∀ i v : Fin 4, (sideInward i (3 + v)).1 ≤ 1 ∨ 8 ≤ (sideInward i (3 + v)).1 ∨
      (sideInward i (3 + v)).2 ≤ 1 ∨ 8 ≤ (sideInward i (3 + v)).2 := by decide
  have := hring i (roundPlace i (C.singleAt r i))
  rw [show sideInward i (3 + roundPlace i (C.singleAt r i)) = (b.1 + 1, b.2 + 1) from e] at this
  dsimp only at this
  omega

/-- A point of a spot, on it or raised, is a point of the square. -/
theorem isSquarePoint_spot {r : ι} {b p : ℕ × ℕ} (hb : b ∈ C.bumps r) (hp : p ∈ spotPoints b)
    (off : Bool) : IsSquarePoint (p, off) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := C.bumps_inner r b hb
  obtain ⟨p₁, p₂⟩ := p
  simp only [spotPoints, Finset.mem_product, Finset.mem_Icc] at hp
  exact ⟨⟨show 0 < p₁ by omega, show p₁ < 9 by omega, show 0 < p₂ by omega,
    show p₂ < 9 by omega⟩, fun _ => ⟨show 2 ≤ p₁ by omega, show p₁ ≤ 7 by omega,
      show 2 ≤ p₂ by omega, show p₂ ≤ 7 by omega⟩⟩

/-- Every point of a share is a point of the square. -/
theorem isSquarePoint_share {r : ι} {x : (ℕ × ℕ) × Bool} (hx : x ∈ C.share r) :
    IsSquarePoint x := by
  obtain ⟨⟨p₁, p₂⟩, off⟩ := x
  rcases hx with ⟨rfl, b, hb, hp⟩ | ⟨rfl, ⟨h₁, h₂, h₃, h₄⟩, -, -⟩
  · exact C.isSquarePoint_spot hb hp true
  · exact ⟨⟨Nat.lt_of_lt_of_le Nat.zero_lt_one h₁, Nat.lt_succ_of_le h₂,
      Nat.lt_of_lt_of_le Nat.zero_lt_one h₃, Nat.lt_succ_of_le h₄⟩, fun e => Bool.noConfusion e⟩

/-- An edge piece misses the pieces of the squares. -/
theorem notMem_square_piece {uw : Vertex × Vertex} {v : Vertex} (hv : v ∈ C.piece (.inl uw))
    (r : ι) : v ∉ C.piece (.inr (.inr r)) := by
  rintro ⟨x, hx, e⟩
  obtain ⟨⟨⟨r₀, e₀, he⟩, -⟩, m, hm, -, -, -, rfl⟩ := hv
  exact squarePointVertex_ne_edgePoint (C.isSquarePoint_share hx)
    (he ▸ adjacent_sideEnds (sq r₀) e₀) hm e

/-- An edge piece misses the singles. -/
theorem notMem_single_piece {uw : Vertex × Vertex} {v : Vertex} (hv : v ∈ C.piece (.inl uw))
    (ri : ι × Fin 4) : v ∉ C.piece (.inr (.inl ri)) := by
  obtain ⟨r, i⟩ := ri
  obtain ⟨⟨⟨r₀, e₀, he⟩, -⟩, m, hm, -, -, hne, rfl⟩ := hv
  rintro ⟨hr, e | e⟩
  · obtain ⟨hs, hs'⟩ := C.singleAt_mem hr
    rcases eq_or_eq_of_edgePoint_eq (adjacent_sideEnds (sq r) (roundSide i))
      (he ▸ adjacent_sideEnds (sq r₀) e₀) (by omega) (by omega) hm e.symm with
      ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, -⟩
    · have hr' : r ∈ C.wants uw.1 uw.2 := by
        rw [← h₁, ← h₂]
        exact hr
      refine hne r hr' ?_
      rw [← h₁, ← h₂]
      exact h₃.symm
    · exact sideEnds_ne_swap (sq r) (sq r₀) (roundSide i) e₀ (he.symm ▸ Prod.ext h₁ h₂)
  · exact squarePointVertex_ne_edgePoint (C.inward_spec hr).1
      (he ▸ adjacent_sideEnds (sq r₀) e₀) hm e.symm

/-- A single and a square share no point. -/
theorem notMem_share_of_single (hsq : Function.Injective sq) {ri : ι × Fin 4} {v : Vertex}
    (hv : v ∈ C.piece (.inr (.inl ri))) (r' : ι) : v ∉ C.piece (.inr (.inr r')) := by
  obtain ⟨r, i⟩ := ri
  obtain ⟨hr, hv⟩ := hv
  rintro ⟨x, hx, e⟩
  rcases hv with rfl | rfl
  · have := C.singleAt_mem hr
    exact squarePointVertex_ne_edgePoint (C.isSquarePoint_share hx)
      (adjacent_sideEnds (sq r) (roundSide i)) (by omega) e
  · obtain ⟨rfl, rfl⟩ :=
      eq_of_squarePointVertex_eq hsq (C.isSquarePoint_share hx) (C.inward_spec hr).1 e
    rcases hx with ⟨e', -⟩ | ⟨-, -, hns, -⟩
    · exact Bool.noConfusion e'
    · exact hns (C.mem_singles.2 ⟨i, hr, rfl⟩)

/-- Two edge pieces share no point. -/
theorem eq_of_mem_edge_pieces {uw uw' : Vertex × Vertex} {v : Vertex}
    (hv : v ∈ C.piece (.inl uw)) (hv' : v ∈ C.piece (.inl uw')) : uw = uw' := by
  obtain ⟨⟨⟨r₀, e₀, he⟩, -⟩, m, hm, h0, h9, -, rfl⟩ := hv
  obtain ⟨⟨⟨r₁, e₁, he'⟩, -⟩, m', hm', h0', h9', -, e⟩ := hv'
  obtain ⟨u, w⟩ := uw
  obtain ⟨u', w'⟩ := uw'
  have hab : Adjacent u w := by have := adjacent_sideEnds (sq r₀) e₀; rwa [he] at this
  have hab' : Adjacent u' w' := by have := adjacent_sideEnds (sq r₁) e₁; rwa [he'] at this
  dsimp only at *
  suffices key : (u = u' ∧ w = w') ∨ (u = w' ∧ w = u') by
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (show sideEnds (sq r₀) e₀ = (sideEnds (sq r₁) e₁).swap by rw [he, he']; rfl)
        (sideEnds_ne_swap _ _ _ _)
  have hclaim : ∀ {x y z : Vertex}, claimBit C.own sq x y = true →
      claimBit C.own sq x z = true → y = z := fun {x y z} h₁ h₂ => by
    simp only [claimBit, decide_eq_true_eq] at h₁ h₂
    obtain ⟨r, hr⟩ := h₁
    obtain ⟨r', hr'⟩ := h₂
    exact (hr.eq hr').2
  by_cases hint : 0 < m ∧ m < 9
  · rcases eq_or_eq_of_edgePoint_eq hab hab' hint.1 hint.2 hm' e with ⟨a₁, a₂, -⟩ | ⟨a₁, a₂, -⟩
    exacts [.inl ⟨a₁, a₂⟩, .inr ⟨a₁, a₂⟩]
  by_cases hint' : 0 < m' ∧ m' < 9
  · rcases eq_or_eq_of_edgePoint_eq hab' hab hint'.1 hint'.2 hm e.symm with
      ⟨a₁, a₂, -⟩ | ⟨a₁, a₂, -⟩
    exacts [.inl ⟨a₁.symm, a₂.symm⟩, .inr ⟨a₂.symm, a₁.symm⟩]
  have hinj : ∀ {x y : Vertex}, scaled 9 x = scaled 9 y → x = y := fun {x y} hxy => by
    have := congrArg (Lattice.coarseCube 9) hxy
    rwa [(scaled_spec (by omega) x).2, (scaled_spec (by omega) y).2] at this
  rcases (show m = 0 ∨ m = 9 by omega) with rfl | rfl <;>
    rcases (show m' = 0 ∨ m' = 9 by omega) with rfl | rfl <;>
    simp only [edgePoint_zero, edgePoint_self] at e <;> obtain rfl := hinj e
  exacts [.inl ⟨rfl, hclaim (h0 rfl) (h0' rfl)⟩, .inr ⟨rfl, hclaim (h0 rfl) (h9' rfl)⟩,
    .inr ⟨hclaim (h9 rfl) (h0' rfl), rfl⟩, .inl ⟨hclaim (h9 rfl) (h9' rfl), rfl⟩]

/-- Two singles share no point. -/
theorem eq_of_mem_single_pieces (hsq : Function.Injective sq) {ri ri' : ι × Fin 4} {v : Vertex}
    (hv : v ∈ C.piece (.inr (.inl ri))) (hv' : v ∈ C.piece (.inr (.inl ri'))) : ri = ri' := by
  obtain ⟨r, i⟩ := ri
  obtain ⟨r', i'⟩ := ri'
  obtain ⟨hr, e⟩ := hv
  obtain ⟨hr', e'⟩ := hv'
  obtain ⟨hm, hm'⟩ := C.singleAt_mem hr
  obtain ⟨hn, hn'⟩ := C.singleAt_mem hr'
  rcases e with rfl | rfl <;> rcases e' with e' | e'
  · rcases eq_or_eq_of_edgePoint_eq (adjacent_sideEnds (sq r) (roundSide i))
      (adjacent_sideEnds (sq r') (roundSide i')) (by omega) (by omega) (by omega) e' with
      ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, -⟩
    · have hr'' : r' ∈ C.wants (sideEnds (sq r) (roundSide i)).1
          (sideEnds (sq r) (roundSide i)).2 := by
        rw [a₁, a₂]
        exact hr'
      unfold singleAt at a₃
      rw [← a₁, ← a₂] at a₃
      obtain rfl := C.place_injOn _ _ hr hr'' a₃
      have hround : Function.Injective roundSide := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [roundSide]
      obtain rfl := hround (mk_sideEnds_injective (sq r) (show
        s((sideEnds (sq r) (roundSide i)).1, (sideEnds (sq r) (roundSide i)).2) =
          s((sideEnds (sq r) (roundSide i')).1, (sideEnds (sq r) (roundSide i')).2) by
            rw [a₁, a₂]))
      rfl
    · exact absurd (Prod.ext a₁ a₂)
        (sideEnds_ne_swap (sq r) (sq r') (roundSide i) (roundSide i'))
  · exact absurd e'.symm (squarePointVertex_ne_edgePoint (C.inward_spec hr').1
      (adjacent_sideEnds (sq r) (roundSide i)) (by omega))
  · exact absurd e' (squarePointVertex_ne_edgePoint (C.inward_spec hr).1
      (adjacent_sideEnds (sq r') (roundSide i')) (by omega))
  · obtain ⟨rfl, e''⟩ :=
      eq_of_squarePointVertex_eq hsq (C.inward_spec hr).1 (C.inward_spec hr').1 e'
    obtain ⟨rfl, -⟩ := inwardPoint_inj ⟨hm, hm'⟩ ⟨hn, hn'⟩ (congrArg Prod.fst e'')
    rfl

/-- **No two pieces meet.** -/
theorem eq_of_mem_piece (hsq : Function.Injective sq)
    (j j' : (Vertex × Vertex) ⊕ (ι × Fin 4) ⊕ ι) (v : Vertex) (hv : v ∈ C.piece j)
    (hv' : v ∈ C.piece j') : j = j' := by
  rcases j with uw | ri | r <;> rcases j' with uw' | ri' | r'
  · rw [C.eq_of_mem_edge_pieces hv hv']
  · exact absurd hv' (C.notMem_single_piece hv ri')
  · exact absurd hv' (C.notMem_square_piece hv r')
  · exact absurd hv (C.notMem_single_piece hv' ri)
  · rw [C.eq_of_mem_single_pieces hsq hv hv']
  · exact absurd hv' (C.notMem_share_of_single hsq hv r')
  · exact absurd hv (C.notMem_square_piece hv' r)
  · exact absurd hv (C.notMem_share_of_single hsq hv' r)
  · obtain ⟨x, hx, rfl⟩ := hv
    obtain ⟨y, hy, e⟩ := hv'
    rw [(eq_of_squarePointVertex_eq hsq (C.isSquarePoint_share hy) (C.isSquarePoint_share hx)
      e).1]

end MiddleChoice

end FloerLinks.Detection
