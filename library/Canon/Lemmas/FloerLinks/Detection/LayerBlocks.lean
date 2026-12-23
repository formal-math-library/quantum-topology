/-
Lemmas only: no cycle of dual arrows in planar blocks whose curve is rooted on their boundary.
-/
import Canon.Lemmas.FloerLinks.Detection.LayerWeights
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Planar blocks

A cycle of arrows between squares crosses free edges, each counted positively, and so gives a
nonzero cocycle on the squares of the lattice plane that contains it.  In a rectangle such a
cocycle is the difference of a function of the vertices that vanishes on the boundary
(`Grid.Cubical.eq_zero_of_closed_rectangle`).

If the squares are divided into rectangular blocks, every arrow between two blocks meets a
straight square and from every inner vertex of a block edges of the curve lead to the boundary of
the block, there is no cycle of arrows
(`Grid.Cubical.IsDualArrow.not_transGen_self_of_blocks`).  This is the case for tongues in the
refinement of coarse squares, whatever their shape inside each coarse square.
-/

open Relation

namespace Grid.Cubical

/-- A path of a relation is a finite sequence. -/
theorem exists_seq_of_transGen {α : Type*} {r : α → α → Prop} {a b : α} (h : TransGen r a b) :
    ∃ (N : ℕ) (c : ℕ → α), 0 < N ∧ c 0 = a ∧ c N = b ∧ ∀ i < N, r (c i) (c (i + 1)) := by
  induction h with
  | @single b hab =>
    exact ⟨1, fun i => if i = 0 then a else b, one_pos, by simp, by simp, fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa⟩
  | @tail b d hab hbd ih =>
    obtain ⟨N, c, hN, h₀, hc, hstep⟩ := ih
    refine ⟨N + 1, Function.update c (N + 1) d, by omega, ?_, by simp, fun i hi => ?_⟩
    · rw [Function.update_of_ne (by omega), h₀]
    · rw [Function.update_of_ne (show i ≠ N + 1 by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · rw [Function.update_of_ne (by omega)]
        exact hstep i hi'
      · rw [Function.update_self, hc]
        exact hbd

/-- **A cocycle of a rectangle is zero** if it vanishes on the boundary and from every inner
vertex edges on which it vanishes lead down to the boundary. -/
theorem eq_zero_of_closed_rectangle {a b : ℕ} (H V : ℕ → ℕ → ℤ)
    (hclosed : ∀ i < a, ∀ j < b, H i j + V (i + 1) j = H i (j + 1) + V i j)
    (hbottom : ∀ i < a, H i 0 = 0) (htop : ∀ i < a, H i b = 0)
    (hleft : ∀ j < b, V 0 j = 0) (hright : ∀ j < b, V a j = 0) (rank : ℕ → ℕ → ℕ)
    (hroot : ∀ i j, i + 1 < a → j + 1 < b →
      (rank i (j + 1) < rank (i + 1) (j + 1) ∧ H i (j + 1) = 0) ∨
      (rank (i + 2) (j + 1) < rank (i + 1) (j + 1) ∧ H (i + 1) (j + 1) = 0) ∨
      (rank (i + 1) j < rank (i + 1) (j + 1) ∧ V (i + 1) j = 0) ∨
      (rank (i + 1) (j + 2) < rank (i + 1) (j + 1) ∧ V (i + 1) (j + 1) = 0)) :
    (∀ i < a, ∀ j ≤ b, H i j = 0) ∧ ∀ i ≤ a, ∀ j < b, V i j = 0 := by
  set w : ℕ → ℕ → ℤ := fun i j => ∑ i' ∈ Finset.range i, H i' j with hw
  have hH : ∀ i j, w (i + 1) j = w i j + H i j := fun i j => Finset.sum_range_succ _ _
  have hV : ∀ i ≤ a, ∀ j < b, w i (j + 1) = w i j + V i j := by
    intro i hi j hj
    induction i with
    | zero => simp [hw, hleft j hj]
    | succ i ih =>
      have := hclosed i (by omega) j hj
      rw [hH, hH, ih (by omega)]
      linarith
  have hboundary : ∀ i j, i ≤ a → j ≤ b → (i = 0 ∨ i = a ∨ j = 0 ∨ j = b) → w i j = 0 := by
    intro i j hi hj h
    have h0 : ∀ i ≤ a, w i 0 = 0 := fun i hi =>
      Finset.sum_eq_zero fun i' hi' => hbottom i' ((Finset.mem_range.1 hi').trans_le hi)
    rcases h with rfl | rfl | rfl | rfl
    · simp [hw]
    · induction j with
      | zero => exact h0 _ le_rfl
      | succ j ih => rw [hV _ le_rfl j (by omega), ih (by omega), hright j (by omega), add_zero]
    · exact h0 i hi
    · exact Finset.sum_eq_zero fun i' hi' => htop i' ((Finset.mem_range.1 hi').trans_le hi)
  have hzero : ∀ N i j, rank i j < N → i ≤ a → j ≤ b → w i j = 0 := by
    intro N
    induction N with
    | zero => omega
    | succ N ih =>
      intro i j hN hi hj
      by_cases hbd : i = 0 ∨ i = a ∨ j = 0 ∨ j = b
      · exact hboundary i j hi hj hbd
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rcases hroot i j (by omega) (by omega) with ⟨hr, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩
      · rw [hH, ih _ _ (by omega) (by omega) hj, h, add_zero]
      · have := hH (i + 1) (j + 1)
        rw [ih (i + 2) _ (by omega) (by omega) hj, h, add_zero] at this
        exact this.symm
      · rw [hV _ hi j (by omega), ih _ _ (by omega) hi (by omega), h, add_zero]
      · have := hV (i + 1) hi (j + 1) (by omega)
        rw [ih _ (j + 2) (by omega) hi (by omega), h, add_zero] at this
        exact this.symm
  have hall : ∀ i j, i ≤ a → j ≤ b → w i j = 0 := fun i j => hzero _ i j (Nat.lt_succ_self _)
  refine ⟨fun i hi j hj => ?_, fun i hi j hj => ?_⟩
  · have := hH i j
    rw [hall _ j hi hj, hall i j (by omega) hj] at this
    linarith
  · have := hV i hi j hj
    rw [hall i _ hi hj, hall i j hi (by omega)] at this
    linarith

/-- The curve is antisymmetric in the ends of an edge. -/
theorem curveChain_swap (S : Finset Vertex) (next : Equiv.Perm Vertex) (u v : Vertex) :
    curveChain S next v u = -curveChain S next u v := by
  unfold curveChain
  omega

namespace Square

/-- A side of a square joins vertices of different parity, and the centre of the square is half a
step from its middle. -/
theorem side_of_boundary_ne_zero (s : Square) {u v : Vertex} (h : s.boundary u v ≠ 0) :
    u.level % 2 + v.level % 2 = 1 ∧
      (s.base.x + s.top.x - (u.x + v.x)).natAbs + (s.base.y + s.top.y - (u.y + v.y)).natAbs +
        (s.base.z + s.top.z - (u.z + v.z)).natAbs = 1 := by
  have hside : ∀ a b : Vertex, edgeChain a b u v ≠ 0 → (u = a ∧ v = b) ∨ (u = b ∧ v = a) :=
    fun a b hab => by
    by_contra hc
    rw [not_or] at hc
    exact hab (by rw [edgeChain, if_neg hc.1, if_neg hc.2, sub_zero])
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  have : ∃ a b : Vertex, edgeChain a b u v ≠ 0 ∧
      (a, b) ∈ [(Square.base ⟨⟨x, y, z⟩, p⟩, Square.middle₁ ⟨⟨x, y, z⟩, p⟩),
        (Square.middle₁ ⟨⟨x, y, z⟩, p⟩, Square.top ⟨⟨x, y, z⟩, p⟩),
        (Square.top ⟨⟨x, y, z⟩, p⟩, Square.middle₂ ⟨⟨x, y, z⟩, p⟩),
        (Square.middle₂ ⟨⟨x, y, z⟩, p⟩, Square.base ⟨⟨x, y, z⟩, p⟩)] := by
    by_contra hc
    push Not at hc
    apply h
    simp only [boundary]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rw [by_contra fun e => hc _ _ e (Or.inl ⟨rfl, rfl⟩),
      by_contra fun e => hc _ _ e (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      by_contra fun e => hc _ _ e (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      by_contra fun e => hc _ _ e (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
    rfl
  obtain ⟨a, b, hab, hmem⟩ := this
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hside a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases p <;> simp only [middle₁, middle₂, Square.top, Vertex.level] <;> omega

/-- The vertex of a plane at `i` steps along the first and `j` along the second axis of the
plane of a square, from its lowest vertex. -/
def corner (s : Square) (i j : ℕ) : Vertex :=
  match s.plane with
  | .xy => ⟨s.base.x + i, s.base.y + j, s.base.z⟩
  | .xz => ⟨s.base.x + i, s.base.y, s.base.z + j⟩
  | .yz => ⟨s.base.x, s.base.y + i, s.base.z + j⟩

/-- The square moved by `i` and `j` steps along the axes of its plane. -/
def shift (s : Square) (i j : ℕ) : Square := ⟨s.corner i j, s.plane⟩

/-- The vertices of a moved square. -/
theorem shift_vertices (s : Square) (i j : ℕ) :
    (s.shift i j).base = s.corner i j ∧ (s.shift i j).middle₁ = s.corner (i + 1) j ∧
      (s.shift i j).middle₂ = s.corner i (j + 1) ∧
      (s.shift i j).top = s.corner (i + 1) (j + 1) := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  cases p <;> simp [shift, corner, middle₁, middle₂, Square.top] <;> omega

/-- The centres of moved squares with one side in common, in the doubled coordinates of the
plane: the side lies in the middle between two positions. -/
theorem two_centres {p q p₁ q₁ p₂ q₂ U W c c₁ c₂ : ℤ}
    (h : (2 * p + 1 - U).natAbs + (2 * q + 1 - W).natAbs + c.natAbs = 1)
    (h₁ : (2 * p₁ + 1 - U).natAbs + (2 * q₁ + 1 - W).natAbs + c₁.natAbs = 1)
    (h₂ : (2 * p₂ + 1 - U).natAbs + (2 * q₂ + 1 - W).natAbs + c₂.natAbs = 1)
    (hne : ¬ (p₁ = p₂ ∧ q₁ = q₂)) : (p = p₁ ∧ q = q₁) ∨ (p = p₂ ∧ q = q₂) := by
  rcases Int.emod_two_eq U with hU | hU
  · have k : ∀ p q c : ℤ, (2 * p + 1 - U).natAbs + (2 * q + 1 - W).natAbs + c.natAbs = 1 →
        (2 * p + 1 - U = 1 ∨ 2 * p + 1 - U = -1) ∧ 2 * q + 1 = W := fun p q c h => by omega
    have := k _ _ _ h
    have := k _ _ _ h₁
    have := k _ _ _ h₂
    omega
  · have k : ∀ p q c : ℤ, (2 * p + 1 - U).natAbs + (2 * q + 1 - W).natAbs + c.natAbs = 1 →
        (2 * q + 1 - W = 1 ∨ 2 * q + 1 - W = -1) ∧ 2 * p + 1 = U := fun p q c h => by omega
    have := k _ _ _ h
    have := k _ _ _ h₁
    have := k _ _ _ h₂
    omega

/-- The doubled centre of a moved square in the coordinates of its plane. -/
theorem exists_centre_eq (s : Square) {u v : Vertex} :
    ∃ U W c : ℤ, ∀ p q : ℕ, (s.shift p q).boundary u v ≠ 0 ∨ (s.shift p q).boundary v u ≠ 0 →
      (2 * (p : ℤ) + 1 - U).natAbs + (2 * (q : ℤ) + 1 - W).natAbs + c.natAbs = 1 := by
  have key : ∀ p q : ℕ, (s.shift p q).boundary u v ≠ 0 ∨ (s.shift p q).boundary v u ≠ 0 →
      ((s.shift p q).base.x + (s.shift p q).top.x - (u.x + v.x)).natAbs +
          ((s.shift p q).base.y + (s.shift p q).top.y - (u.y + v.y)).natAbs +
          ((s.shift p q).base.z + (s.shift p q).top.z - (u.z + v.z)).natAbs = 1 := by
    rintro p q (h | h) <;> have := (side_of_boundary_ne_zero _ h).2 <;> omega
  obtain ⟨⟨x, y, z⟩, pl⟩ := s
  cases pl
  · exact ⟨u.x + v.x - 2 * x, u.y + v.y - 2 * y, 2 * z - (u.z + v.z), fun p q h => by
      have := key p q h
      simp only [shift, corner, Square.top] at this
      omega⟩
  · exact ⟨u.x + v.x - 2 * x, u.z + v.z - 2 * z, 2 * y - (u.y + v.y), fun p q h => by
      have := key p q h
      simp only [shift, corner, Square.top] at this
      omega⟩
  · exact ⟨u.y + v.y - 2 * y, u.z + v.z - 2 * z, 2 * x - (u.x + v.x), fun p q h => by
      have := key p q h
      simp only [shift, corner, Square.top] at this
      omega⟩

/-- In the plane of a square, at most two moved squares have one side in common. -/
theorem shift_eq_or_eq (s : Square) {p q p₁ q₁ p₂ q₂ : ℕ} {u v : Vertex}
    (h : (s.shift p q).boundary u v ≠ 0) (h₁ : (s.shift p₁ q₁).boundary u v ≠ 0)
    (h₂ : (s.shift p₂ q₂).boundary u v ≠ 0) (hne : ¬ (p₁ = p₂ ∧ q₁ = q₂)) :
    (p = p₁ ∧ q = q₁) ∨ (p = p₂ ∧ q = q₂) := by
  obtain ⟨U, W, c, hc⟩ := s.exists_centre_eq (u := u) (v := v)
  have := two_centres (hc p q (Or.inl h)) (hc p₁ q₁ (Or.inl h₁)) (hc p₂ q₂ (Or.inl h₂)) (by omega)
  omega

/-- An edge on the boundary of a rectangle is a side of at most one of its squares. -/
theorem shift_unique_of_outer (s : Square) {a b p q p' q' m n m' n' : ℕ}
    (hedge : (p' = p + 1 ∧ q' = q ∧ (q = 0 ∨ q = b)) ∨ (p' = p ∧ q' = q + 1 ∧ (p = 0 ∨ p = a)))
    (hm : m < a) (hn : n < b) (hm' : m' < a) (hn' : n' < b)
    (h : (s.shift m n).boundary (s.corner p q) (s.corner p' q') ≠ 0 ∨
      (s.shift m n).boundary (s.corner p' q') (s.corner p q) ≠ 0)
    (h' : (s.shift m' n').boundary (s.corner p q) (s.corner p' q') ≠ 0 ∨
      (s.shift m' n').boundary (s.corner p' q') (s.corner p q) ≠ 0) :
    m = m' ∧ n = n' := by
  have key : ∀ m n : ℕ, (s.shift m n).boundary (s.corner p q) (s.corner p' q') ≠ 0 ∨
      (s.shift m n).boundary (s.corner p' q') (s.corner p q) ≠ 0 →
      ((s.shift m n).base.x + (s.shift m n).top.x -
            ((s.corner p q).x + (s.corner p' q').x)).natAbs +
          ((s.shift m n).base.y + (s.shift m n).top.y -
            ((s.corner p q).y + (s.corner p' q').y)).natAbs +
          ((s.shift m n).base.z + (s.shift m n).top.z -
            ((s.corner p q).z + (s.corner p' q').z)).natAbs = 1 := by
    rintro m n (h | h)
    · exact (side_of_boundary_ne_zero _ h).2
    · have := (side_of_boundary_ne_zero _ h).2
      omega
  have d := key m n h
  have d' := key m' n' h'
  clear key h h'
  obtain ⟨⟨x, y, z⟩, pl⟩ := s
  cases pl <;> simp only [shift, corner, Square.top] at d d' <;> omega

end Square

variable {ι : Type*} {S : Finset Vertex} {next : Equiv.Perm Vertex} {sq : ι → Square}
  {τ : ι → ℤˣ} {lev : ι → ℕ}

open Classical in
/-- **No cycle in planar blocks.**  The squares are divided by `κ` into rectangles `rect β` of
`a β` times `b β` squares, every arrow between two blocks meets a straight square, and from every
inner vertex of a block an edge of the curve leads to a vertex of less rank. -/
theorem IsDualArrow.not_transGen_self_of_blocks {β : Type*} (hsq : Function.Injective sq)
    (κ : ι → β) (rect : β → Square) (a b : β → ℕ)
    (hblock : ∀ t, ∃ i < a (κ t), ∃ j < b (κ t), sq t = (rect (κ t)).shift i j)
    (hcross : ∀ t t', IsDualArrow S next sq τ lev t t' → κ t ≠ κ t' →
      IsStraight S next sq lev t ∨ IsStraight S next sq lev t')
    (rank : β → ℕ → ℕ → ℕ)
    (hroot : ∀ c i j, i + 1 < a c → j + 1 < b c →
      ∃ i' j', ((i' = i ∧ j' = j + 1) ∨ (i' = i + 2 ∧ j' = j + 1) ∨ (i' = i + 1 ∧ j' = j) ∨
          (i' = i + 1 ∧ j' = j + 2)) ∧ rank c i' j' < rank c (i + 1) (j + 1) ∧
        curveChain S next ((rect c).corner i' j') ((rect c).corner (i + 1) (j + 1)) ≠ 0)
    (t₀ : ι) : ¬ TransGen (IsDualArrow S next sq τ lev) t₀ t₀ := by
  intro hcyc
  obtain ⟨N, c, hN, hc₀, hcN, hstep⟩ := exists_seq_of_transGen hcyc
  -- every square of the cycle is entered and left, so the cycle lies in one block
  have hout : ∀ i ≤ N, ∃ r, IsDualArrow S next sq τ lev (c i) r := fun i hi => by
    rcases hi.lt_or_eq with hi' | rfl
    · exact ⟨_, hstep i hi'⟩
    · exact ⟨_, by rw [hcN, ← hc₀]; exact hstep 0 hN⟩
  have hin : ∀ i ≤ N, ∃ r, IsDualArrow S next sq τ lev r (c i) := fun i hi => by
    rcases i with - | i
    · refine ⟨c (N - 1), ?_⟩
      have := hstep (N - 1) (by omega)
      rwa [show N - 1 + 1 = N by omega, hcN, ← hc₀] at this
    · exact ⟨_, hstep i (by omega)⟩
  have hκ : ∀ i ≤ N, κ (c i) = κ (c 0) := fun i hi => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      by_contra hne
      rcases hcross _ _ (hstep i (by omega)) (Ne.symm hne) with hs | hs
      · obtain ⟨r, hr⟩ := hin i (by omega)
        exact hs.false_of_arrows hr (hstep i (by omega))
      · obtain ⟨r, hr⟩ := hout (i + 1) hi
        exact hs.false_of_arrows (hstep i (by omega)) hr
  choose u v hedge using fun i : Fin N => (hstep i i.2).2
  set C := κ (c 0)
  set R := rect C
  have hpos : ∀ i ≤ N, ∃ p < a C, ∃ q < b C, sq (c i) = R.shift p q := fun i hi => by
    obtain ⟨p, hp, q, hq, e⟩ := hblock (c i)
    rw [hκ i hi] at hp hq e
    exact ⟨p, hp, q, hq, e⟩
  -- the two squares at the edge of one step of the cycle
  have hne : ∀ i : Fin N, (sq (c i)).boundary (u i) (v i) ≠ 0 ∧
      (sq (c (i + 1))).boundary (u i) (v i) ≠ 0 ∧ c i ≠ c (i + 1) := fun i => by
    obtain ⟨-, -, -, h₁, h₂⟩ := hedge i
    refine ⟨fun e => by simp [e] at h₁, fun e => by simp [e] at h₂, fun e => ?_⟩
    rw [← e, h₁] at h₂
    norm_num at h₂
  have hdouble : ∀ (i : Fin N) (p q : ℕ), (R.shift p q).boundary (u i) (v i) ≠ 0 →
      R.shift p q = sq (c i) ∨ R.shift p q = sq (c (i + 1)) := fun i p q h => by
    obtain ⟨p₁, -, q₁, -, e₁⟩ := hpos i i.2.le
    obtain ⟨p₂, -, q₂, -, e₂⟩ := hpos (i + 1) i.2
    obtain ⟨h₁, h₂, hcc⟩ := hne i
    have hpq : ¬ (p₁ = p₂ ∧ q₁ = q₂) := fun hh => hcc (hsq (by rw [e₁, e₂, hh.1, hh.2]))
    rw [e₁] at h₁ ⊢
    rw [e₂] at h₂ ⊢
    have := R.shift_eq_or_eq h h₁ h₂ hpq
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl rfl, Or.inr rfl]
  -- the cocycle of the cycle
  set g : Vertex → Vertex → ℤ := fun x y => ∑ i : Fin N, edgeChain x y (u i) (v i) with hg
  have hswap : ∀ x y, g y x = -g x y := fun x y => by
    simp only [hg, edgeChain_swap x y, Finset.sum_neg_distrib]
  have hclosed : ∀ p q, g (R.corner p q) (R.corner (p + 1) q) +
      g (R.corner (p + 1) q) (R.corner (p + 1) (q + 1)) +
      g (R.corner (p + 1) (q + 1)) (R.corner p (q + 1)) +
      g (R.corner p (q + 1)) (R.corner p q) = 0 := fun p q => by
    obtain ⟨e₀, e₁, e₂, e₃⟩ := R.shift_vertices p q
    have hsum : ∑ i : Fin N, (R.shift p q).boundary (u i) (v i) = 0 := by
      by_cases hx : ∃ x, sq x = R.shift p q
      · obtain ⟨x, hx⟩ := hx
        have key : ∀ i : Fin N, (τ x : ℤ) * (R.shift p q).boundary (u i) (v i) =
            (if x = c i then 1 else 0) - (if x = c (i + 1) then 1 else 0) := fun i => by
          obtain ⟨-, -, -, h₁, h₂⟩ := hedge i
          by_cases h : (R.shift p q).boundary (u i) (v i) = 0
          · have : ∀ r : ι, (sq r).boundary (u i) (v i) ≠ 0 → x ≠ r := fun r hr e => hr (by
              rw [← e, hx, h])
            rw [h, if_neg (this _ (hne i).1), if_neg (this _ (hne i).2.1)]
            ring
          · rcases hdouble i p q h with e | e <;> rw [← hx] at e ⊢
            · obtain rfl := hsq e
              rw [if_pos rfl, if_neg (hne i).2.2, h₁, sub_zero]
            · obtain rfl := hsq e
              rw [if_pos rfl, if_neg fun e' => (hne i).2.2 e'.symm, h₂]
              norm_num
        have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => key i)
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
          (fun i => (if x = c i then (1 : ℤ) else 0) - if x = c (i + 1) then 1 else 0),
          Finset.sum_range_sub' (fun i => if x = c i then (1 : ℤ) else 0), hcN, hc₀,
          sub_self] at this
        exact (mul_eq_zero.1 this).resolve_left (Units.ne_zero _)
      · refine Finset.sum_eq_zero fun i _ => by_contra fun h => ?_
        rcases hdouble i p q h with e | e <;> exact hx ⟨_, e.symm⟩
    simp only [Square.boundary, e₀, e₁, e₂, e₃, Finset.sum_add_distrib] at hsum
    exact hsum
  have hmid : ∀ x y, g x y ≠ 0 → ∃ i : Fin N, (u i = x ∧ v i = y) ∨ (u i = y ∧ v i = x) :=
    fun x y h => by
    by_contra hc
    push Not at hc
    exact h (Finset.sum_eq_zero fun i _ => by
      rw [edgeChain, if_neg fun e => (hc i).1 e.1 e.2, if_neg fun e => (hc i).2 e.1 e.2, sub_zero])
  -- an edge of the cycle has a square on either side in the block
  have hinner : ∀ x y, g x y ≠ 0 → ∃ p q p' q', p < a C ∧ q < b C ∧ p' < a C ∧ q' < b C ∧
      ¬ (p = p' ∧ q = q') ∧ ((R.shift p q).boundary x y ≠ 0 ∨ (R.shift p q).boundary y x ≠ 0) ∧
        ((R.shift p' q').boundary x y ≠ 0 ∨ (R.shift p' q').boundary y x ≠ 0) := fun x y h => by
    obtain ⟨i, hi⟩ := hmid x y h
    obtain ⟨p, hp, q, hq, e⟩ := hpos i i.2.le
    obtain ⟨p', hp', q', hq', e'⟩ := hpos (i + 1) i.2
    obtain ⟨h₁, h₂, hcc⟩ := hne i
    rw [e] at h₁
    rw [e'] at h₂
    refine ⟨p, q, p', q', hp, hq, hp', hq',
      fun hh => hcc (hsq (by rw [e, e', hh.1, hh.2])), ?_⟩
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨Or.inl h₁, Or.inl h₂⟩, ⟨Or.inr h₁, Or.inr h₂⟩]
  have houter : ∀ p q p' q', ((p' = p + 1 ∧ q' = q ∧ (q = 0 ∨ q = b C)) ∨
      (p' = p ∧ q' = q + 1 ∧ (p = 0 ∨ p = a C))) → g (R.corner p q) (R.corner p' q') = 0 := by
    intro p q p' q' hcase
    by_contra h
    obtain ⟨m, n, m', n', hm, hn, hm', hn', hmn, h₁, h₂⟩ := hinner _ _ h
    exact hmn (R.shift_unique_of_outer hcase hm hn hm' hn' h₁ h₂)
  have hcurve : ∀ x y, curveChain S next x y ≠ 0 → g x y = 0 := fun x y hxy => by_contra fun h => by
    obtain ⟨i, hi⟩ := hmid x y h
    obtain ⟨-, hc', -⟩ := hedge i
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy hc'
    · rw [curveChain_swap, hc', neg_zero] at hxy
      exact hxy rfl
  obtain ⟨hH, hV⟩ := eq_zero_of_closed_rectangle (a := a C) (b := b C)
    (fun i j => g (R.corner i j) (R.corner (i + 1) j))
    (fun i j => g (R.corner i j) (R.corner i (j + 1)))
    (fun i _ j _ => by
      have := hclosed i j
      rw [hswap (R.corner i (j + 1)) (R.corner (i + 1) (j + 1)),
        hswap (R.corner i j) (R.corner i (j + 1))] at this
      linarith)
    (fun i _ => houter _ _ _ _ (Or.inl ⟨rfl, rfl, Or.inl rfl⟩))
    (fun i _ => houter _ _ _ _ (Or.inl ⟨rfl, rfl, Or.inr rfl⟩))
    (fun j _ => houter _ _ _ _ (Or.inr ⟨rfl, rfl, Or.inl rfl⟩))
    (fun j _ => houter _ _ _ _ (Or.inr ⟨rfl, rfl, Or.inr rfl⟩))
    (rank C) (fun i j hi hj => by
      obtain ⟨i', j', hij, hr, hne'⟩ := hroot C i j hi hj
      have h₀ := hcurve _ _ hne'
      have h₁ : g (R.corner (i + 1) (j + 1)) (R.corner i' j') = 0 := by rw [hswap, h₀, neg_zero]
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨hr, h₀⟩, Or.inr (Or.inl ⟨hr, h₁⟩), Or.inr (Or.inr (Or.inl ⟨hr, h₀⟩)),
        Or.inr (Or.inr (Or.inr ⟨hr, h₁⟩))])
  -- but the first edge of the cycle is counted positively
  obtain ⟨hu₀, -, -, h₁, -⟩ := hedge ⟨0, hN⟩
  have hb₀ := (hne ⟨0, hN⟩).1
  have hg₀ : g (u ⟨0, hN⟩) (v ⟨0, hN⟩) ≠ 0 := by
    have hterm : ∀ i : Fin N, edgeChain (u ⟨0, hN⟩) (v ⟨0, hN⟩) (u i) (v i) =
        if u i = u ⟨0, hN⟩ ∧ v i = v ⟨0, hN⟩ then 1 else 0 := fun i => by
      rw [edgeChain, if_neg (c := u i = v ⟨0, hN⟩ ∧ v i = u ⟨0, hN⟩), sub_zero]
      rintro ⟨e, -⟩
      have := (Square.side_of_boundary_ne_zero _ hb₀).1
      have := (hedge i).1
      rw [e] at this
      omega
    refine ne_of_gt (Finset.sum_pos' (fun i _ => ?_) ⟨⟨0, hN⟩, Finset.mem_univ _, ?_⟩) <;>
      rw [hterm]
    · split_ifs <;> norm_num
    · simp
  obtain ⟨p, hp, q, hq, e⟩ := hpos 0 hN.le
  obtain ⟨e₀, e₁, e₂, e₃⟩ := R.shift_vertices p q
  apply hg₀
  have hb : (R.shift p q).boundary (u ⟨0, hN⟩) (v ⟨0, hN⟩) ≠ 0 := by rw [← e]; exact hb₀
  have hsides : ∀ x y, g x y = 0 → edgeChain x y (u ⟨0, hN⟩) (v ⟨0, hN⟩) ≠ 0 →
      g (u ⟨0, hN⟩) (v ⟨0, hN⟩) = 0 := fun x y hxy hne' => by
    rcases Classical.em (u ⟨0, hN⟩ = x ∧ v ⟨0, hN⟩ = y) with ⟨rfl, rfl⟩ | h1
    · exact hxy
    · rcases Classical.em (u ⟨0, hN⟩ = y ∧ v ⟨0, hN⟩ = x) with ⟨rfl, rfl⟩ | h2
      · rw [hswap, hxy, neg_zero]
      · exact absurd (by rw [edgeChain, if_neg h1, if_neg h2, sub_zero]) hne'
  simp only [Square.boundary, e₀, e₁, e₂, e₃] at hb
  by_contra hcon
  refine hb ?_
  rw [by_contra fun h => hcon (hsides _ _ (hH p hp q hq.le) h),
    by_contra fun h => hcon (hsides _ _ (hV (p + 1) hp q hq) h),
    by_contra fun h => hcon (hsides _ _ (by rw [hswap, hH p hp (q + 1) hq, neg_zero]) h),
    by_contra fun h => hcon (hsides _ _ (by rw [hswap, hV p hp.le q hq, neg_zero]) h)]
  rfl

end Grid.Cubical
