import Canon.KLR.BraidingBimodule
import Canon.Lemmas.KLR.WStendhalPicture.Events
import Canon.Lemmas.KLR.WStendhalPicture.Rows

/-!
# Moves through a crossing of two red strands

Three strands that cross each other once do so in one of two orders. When at most one of them is
black, the two stacks of crossings are the two sides of a move of `w`-Stendhal diagrams, and every
such move arises in this way.
-/

universe u

namespace KLR

open StendhalDiagram (left right)
open WStendhalDiagram (Piece IsStack CrossingMove redCross)
open KLRAlgebra (Seq lo hi)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I} {i : Seq ν}

namespace WStrandRow

/-- A run of three events. -/
theorem Run.of_draws {r r₁ r₂ r₃ : WStrandRow l ν} {e e' e'' : Sym2 (Strand l ν)}
    {p p' p'' : Piece lam ν} (h : Draws i r e p r₁) (h' : Draws i r₁ e' p' r₂)
    (h'' : Draws i r₂ e'' p'' r₃) : Run i r [e, e', e''] [p'', p', p] r₃ :=
  .cons h (.cons h' (.cons h'' (.nil _)))

section

variable {s u t : StrandRow l ν} {m : Fin (l - 1)} (σ : Equiv.Perm (Fin l))

/-- A black strand that passes a red one is on its right at first and on its left in the end. -/
theorem pos_lt_of_step {m : Fin l} (ho : u.order = s.order)
    (hs : (s.triple i : StendhalTriple lam ν).Step m (u.triple i)) :
    pos ⟨s, σ⟩ (Sum.inl (σ m)) < pos ⟨s, σ⟩ (Sum.inr (s.order hs.strand)) ∧
      pos ⟨u, σ⟩ (Sum.inr (s.order hs.strand)) < pos ⟨u, σ⟩ (Sum.inl (σ m)) := by
  constructor
  · refine (pos_map ⟨s, σ⟩ (Sum.inl m)).trans_lt ((s.pos_red_lt_black _ _).2 ?_)
    rw [id, Equiv.symm_apply_apply]
    exact le_rfl
  · refine ((u.pos_black_lt_red _ _).2 ?_).trans_eq (pos_map ⟨u, σ⟩ (Sum.inl m)).symm
    rw [id, ho, Equiv.symm_apply_apply]
    exact (Nat.lt_succ_self _).trans_eq hs.2.1.symm

/-- A black strand that passes two neighbouring red strands. -/
theorem strand_eq (hsu : u.order = s.order)
    (hs : (s.triple i : StendhalTriple lam ν).Step (hi m) (u.triple i))
    (hu : (u.triple i : StendhalTriple lam ν).Step (lo m) (t.triple i))
    (hk : s.kappa (lo m) = s.kappa (hi m)) : s.order hs.strand = u.order hu.strand := by
  have h1 : u.kappa (lo m) = s.kappa (lo m) := hs.2.2 _ (StrandRow.lo_ne_hi m)
  rw [hsu]
  exact congrArg s.order (Fin.ext (congrArg Fin.val (hk.symm.trans h1.symm) :))

/-- A black strand passes two neighbouring red strands, with no black strand between them before or
after. -/
theorem kappa_iff_of_step {s u t : StendhalTriple lam ν} (hs : s.Step (hi m) u)
    (hu : u.Step (lo m) t) :
    s.kappa (lo m) = s.kappa (hi m) ↔ t.kappa (lo m) = t.kappa (hi m) := by
  have h1 := congrArg Fin.val (hs.2.2 _ (StrandRow.lo_ne_hi m))
  have h2 := congrArg Fin.val (hu.2.2 _ (StrandRow.lo_ne_hi m).symm)
  have h3 := hs.2.1
  have h4 := hu.2.1
  rw [Fin.ext_iff, Fin.ext_iff]
  omega

/-- The crossings of a black strand with two neighbouring red strands and of these with each
other. -/
theorem draws_of_step (hsu : u.order = s.order) (hut : t.order = u.order)
    (hs : (s.triple i : StendhalTriple lam ν).Step (hi m) (u.triple i))
    (hu : (u.triple i : StendhalTriple lam ν).Step (lo m) (t.triple i))
    (hk : s.kappa (lo m) = s.kappa (hi m)) :
    Draws (lam := lam) i ⟨s, σ⟩ s(Sum.inl (σ (hi m)), Sum.inr (s.order hs.strand))
        (Sum.inl (left (hi m) (s.triple i) (u.triple i))) ⟨u, σ⟩ ∧
      Draws (lam := lam) i ⟨u, σ⟩ s(Sum.inl (σ (lo m)), Sum.inr (s.order hs.strand))
        (Sum.inl (left (lo m) (u.triple i) (t.triple i))) ⟨t, σ⟩ ∧
      Draws (lam := lam) i ⟨u, σ⟩ s(Sum.inl (σ (hi m)), Sum.inr (s.order hs.strand))
        (Sum.inl (right (hi m) (s.triple i) (u.triple i))) ⟨s, σ⟩ ∧
      Draws (lam := lam) i ⟨t, σ⟩ s(Sum.inl (σ (lo m)), Sum.inr (s.order hs.strand))
        (Sum.inl (right (lo m) (u.triple i) (t.triple i))) ⟨u, σ⟩ ∧
      Draws (lam := lam) i ⟨s, σ⟩ s(Sum.inl (σ (lo m)), Sum.inl (σ (hi m)))
        (redCross m (s.triple i)) ⟨s, (Equiv.swap (lo m) (hi m)).trans σ⟩ ∧
      Draws (lam := lam) i ⟨t, σ⟩ s(Sum.inl (σ (lo m)), Sum.inl (σ (hi m)))
        (redCross m (t.triple i)) ⟨t, (Equiv.swap (lo m) (hi m)).trans σ⟩ := by
  have h := strand_eq hsu hs hu hk
  refine ⟨.inl σ (.left s u _ hsu hs), ?_, .inl σ (.right s u _ hsu hs), ?_, .redCross s σ m hk,
    .redCross t σ m ((kappa_iff_of_step hs hu).1 hk)⟩
  · rw [h]
    exact .inl σ (.left u t _ hut hu)
  · rw [h]
    exact .inl σ (.right u t _ hut hu)

/-- A black strand on the right of two red ones crosses them, before or after they cross. -/
theorem exists_run_right (hsu : u.order = s.order) (hut : t.order = u.order)
    (hs : (s.triple i : StendhalTriple lam ν).Step (hi m) (u.triple i))
    (hu : (u.triple i : StendhalTriple lam ν).Step (lo m) (t.triple i))
    (hk : s.kappa (lo m) = s.kappa (hi m)) {x y z : Strand l ν} (hx : x = Sum.inl (σ (lo m)))
    (hy : y = Sum.inl (σ (hi m))) (hz : z = Sum.inr (s.order hs.strand)) :
    ∃ r' : WStrandRow l ν, Run (lam := lam) i ⟨s, σ⟩ [s(x, y), s(x, z), s(y, z)]
        [Sum.inl (left (lo m) (u.triple i) (t.triple i)),
          Sum.inl (left (hi m) (s.triple i) (u.triple i)), redCross m (s.triple i)] r' ∧
      Run (lam := lam) i ⟨s, σ⟩ [s(y, z), s(x, z), s(x, y)]
        [redCross m (t.triple i), Sum.inl (left (lo m) (u.triple i) (t.triple i)),
          Sum.inl (left (hi m) (s.triple i) (u.triple i))] r' := by
  subst hx hy hz
  obtain ⟨h1, h2, -, -, h5, h6⟩ := draws_of_step σ hsu hut hs hu hk
  have h' := draws_of_step ((Equiv.swap (lo m) (hi m)).trans σ) hsu hut hs hu hk
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h'
  obtain ⟨h1', h2', -, -, -, -⟩ := h'
  exact ⟨_, Run.of_draws h5 h1' h2', Run.of_draws h1 h2 h6⟩

/-- A black strand on the left of two red ones crosses them, before or after they cross. -/
theorem exists_run_left (hsu : u.order = s.order) (hut : t.order = u.order)
    (hs : (s.triple i : StendhalTriple lam ν).Step (hi m) (u.triple i))
    (hu : (u.triple i : StendhalTriple lam ν).Step (lo m) (t.triple i))
    (hk : s.kappa (lo m) = s.kappa (hi m)) {x y z : Strand l ν}
    (hx : x = Sum.inr (s.order hs.strand)) (hy : y = Sum.inl (σ (lo m)))
    (hz : z = Sum.inl (σ (hi m))) :
    ∃ r' : WStrandRow l ν, Run (lam := lam) i ⟨t, σ⟩ [s(x, y), s(x, z), s(y, z)]
        [redCross m (s.triple i), Sum.inl (right (hi m) (s.triple i) (u.triple i)),
          Sum.inl (right (lo m) (u.triple i) (t.triple i))] r' ∧
      Run (lam := lam) i ⟨t, σ⟩ [s(y, z), s(x, z), s(x, y)]
        [Sum.inl (right (hi m) (s.triple i) (u.triple i)),
          Sum.inl (right (lo m) (u.triple i) (t.triple i)), redCross m (t.triple i)] r' := by
  subst hx hy hz
  obtain ⟨-, -, h3, h4, h5, h6⟩ := draws_of_step σ hsu hut hs hu hk
  have h' := draws_of_step ((Equiv.swap (lo m) (hi m)).trans σ) hsu hut hs hu hk
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h'
  obtain ⟨-, -, h3', h4', -, -⟩ := h'
  rw [Sym2.eq_swap (a := Sum.inr _), Sym2.eq_swap (a := Sum.inr _) (b := Sum.inl (σ (hi m)))]
  exact ⟨_, Run.of_draws h4 h3 h5, Run.of_draws h6 h4' h3'⟩

/-- A black strand between two red ones crosses them, the left one or the right one first. -/
theorem exists_run_middle (hsu : u.order = s.order) (hut : t.order = u.order)
    (hs : (s.triple i : StendhalTriple lam ν).Step (hi m) (u.triple i))
    (hu : (u.triple i : StendhalTriple lam ν).Step (lo m) (t.triple i))
    (hk : s.kappa (lo m) = s.kappa (hi m)) {x y z : Strand l ν} (hx : x = Sum.inl (σ (lo m)))
    (hy : y = Sum.inr (s.order hs.strand)) (hz : z = Sum.inl (σ (hi m))) :
    ∃ r' : WStrandRow l ν, Run (lam := lam) i ⟨u, σ⟩ [s(x, y), s(x, z), s(y, z)]
        [Sum.inl (right (lo m) (u.triple i) (t.triple i)), redCross m (t.triple i),
          Sum.inl (left (lo m) (u.triple i) (t.triple i))] r' ∧
      Run (lam := lam) i ⟨u, σ⟩ [s(y, z), s(x, z), s(x, y)]
        [Sum.inl (left (hi m) (s.triple i) (u.triple i)), redCross m (s.triple i),
          Sum.inl (right (hi m) (s.triple i) (u.triple i))] r' := by
  subst hx hy hz
  obtain ⟨-, h2, h3, -, h5, h6⟩ := draws_of_step σ hsu hut hs hu hk
  have h' := draws_of_step ((Equiv.swap (lo m) (hi m)).trans σ) hsu hut hs hu hk
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h'
  obtain ⟨h1', -, -, h4', -, -⟩ := h'
  rw [Sym2.eq_swap (a := Sum.inr _)]
  exact ⟨_, Run.of_draws h2 h6 h4', Run.of_draws h3 h5 h1'⟩

/-- Three neighbouring red strands cross each other in one of two orders. -/
theorem exists_run_red {m' : Fin (l - 1)} (hm : hi m = lo m') (hk : s.kappa (lo m) = s.kappa (hi m))
    (hk' : s.kappa (lo m') = s.kappa (hi m')) {x y z : Strand l ν} (hx : x = Sum.inl (σ (lo m)))
    (hy : y = Sum.inl (σ (hi m))) (hz : z = Sum.inl (σ (hi m'))) :
    ∃ r' : WStrandRow l ν,
      Run (lam := lam) i ⟨s, σ⟩ [s(x, y), s(x, z), s(y, z)]
        [redCross (lam := lam) m (s.triple i), redCross m' (s.triple i), redCross m (s.triple i)]
        r' ∧
      Run (lam := lam) i ⟨s, σ⟩ [s(y, z), s(x, z), s(x, y)]
        [redCross (lam := lam) m' (s.triple i), redCross m (s.triple i), redCross m' (s.triple i)]
        r' := by
  subst hx hy hz
  have h0 := StrandRow.lo_ne_hi m
  have h1 := StrandRow.lo_ne_hi m'
  have h2 : lo m ≠ hi m' := fun h => by
    have := Fin.mk.inj_iff.1 h
    have := Fin.mk.inj_iff.1 hm
    omega
  have hd (σ : Equiv.Perm (Fin l)) := Draws.redCross (lam := lam) (i := i) s σ m hk
  have hd' (σ : Equiv.Perm (Fin l)) := Draws.redCross (lam := lam) (i := i) s σ m' hk'
  rw [← hm] at h1 hd'
  generalize lo m = a, hi m = b, hi m' = c at *
  have e1 : (Equiv.swap a b).trans ((Equiv.swap b c).trans ((Equiv.swap a b).trans σ)) =
      (Equiv.swap b c).trans ((Equiv.swap a b).trans ((Equiv.swap b c).trans σ)) := by
    have h3 := Equiv.swap_mul_swap_mul_swap h0 h2
    rw [Equiv.swap_comm c a, ← Equiv.swap_mul_swap_mul_swap h1.symm h2.symm, Equiv.swap_comm b a,
      Equiv.swap_comm c b] at h3
    exact Equiv.ext fun k => congrArg σ (DFunLike.congr_fun h3.symm k)
  have h3 := hd' ((Equiv.swap a b).trans σ)
  have h4 := hd ((Equiv.swap b c).trans ((Equiv.swap a b).trans σ))
  have h5 := hd ((Equiv.swap b c).trans σ)
  have h6 := hd' ((Equiv.swap a b).trans ((Equiv.swap b c).trans σ))
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne h0 h2, Equiv.swap_apply_of_ne_of_ne h2.symm h1.symm] at h3 h4 h5 h6
  rw [← e1] at h6
  exact ⟨_, Run.of_draws (hd σ) h3 h4, Run.of_draws (hd' σ) h5 h6⟩

end

variable {r r' r'' : WStrandRow l ν} {E E' : List (Piece lam ν)} {p : Piece lam ν}

/-- Two red strands that cross are neighbours. -/
theorem Draws.exists_red {a b : Fin l} (h : Draws i r s(Sum.inl a, Sum.inl b) p r')
    (hab : r.pos (Sum.inl a) < r.pos (Sum.inl b)) :
    ∃ m, a = r.red (lo m) ∧ b = r.red (hi m) ∧ r.kappa (lo m) = r.kappa (hi m) := by
  rcases p with p | ⟨m, s⟩
  · obtain ⟨e, h1, -, h2⟩ := h.of_inl
    exact (map_ne_red h1 _ _ _ h2.symm).elim
  · obtain ⟨-, -, h1, h2⟩ := Draws.of_redCross (m := m) (s := s) h
    rcases Sym2.eq_iff.1 h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨m, Sum.inl.inj h3, Sum.inl.inj h4, h2⟩
    · have h5 := r.pos_map (Sum.inl (lo m))
      have h6 := r.pos_map (Sum.inl (hi m))
      simp only [Sum.map_inl] at h5 h6
      rw [h3, h4, h5, h6, StrandRow.pos_red_lt_red] at hab
      exact absurd hab (Nat.lt_succ_self m).not_gt

/-- A black strand and a red one that cross are neighbours. -/
theorem Draws.exists_step {a : Fin l} {b : Fin (Multiset.card ν)}
    (h : Draws i r s(Sum.inl a, Sum.inr b) p r') : r'.red = r.red ∧ ∃ m, a = r.red m ∧
      ((r'.order = r.order ∧ r.pos (Sum.inl a) < r.pos (Sum.inr b) ∧
          ∃ hs : (r.triple i : StendhalTriple lam ν).Step m (r'.triple i), b = r.order hs.strand) ∨
        (r.order = r'.order ∧ r.pos (Sum.inr b) < r.pos (Sum.inl a) ∧
          ∃ hs : (r'.triple i : StendhalTriple lam ν).Step m (r.triple i),
            b = r'.order hs.strand)) := by
  generalize he : s(Sum.inl a, Sum.inr b) = e at h
  cases h with
  | @inl r r' e p σ h =>
    cases h with
    | dot _ j => simp at he
    | cross _ j h => simp at he
    | left _ _ m ho h =>
      obtain ⟨rfl, rfl⟩ : a = σ m ∧ b = r.order h.strand := by simpa using he
      exact ⟨rfl, m, rfl, Or.inl ⟨ho, (pos_lt_of_step σ ho h).1, h, rfl⟩⟩
    | right _ _ m ho h =>
      obtain ⟨rfl, rfl⟩ : a = σ m ∧ b = r'.order h.strand := by simpa using he
      exact ⟨rfl, m, rfl, Or.inr ⟨ho, (pos_lt_of_step σ ho h).2, h, rfl⟩⟩
  | redCross r σ m h => simp at he

/-- The first two events of a run. -/
theorem Run.exists_draws {e e' : Sym2 (Strand l ν)} {M : List (Sym2 (Strand l ν))}
    (h : Run i r (e :: e' :: M) E r') : ∃ (p p' : Piece lam ν) (r₁ r₂ : WStrandRow l ν),
      Draws i r e p r₁ ∧ Draws i r₁ e' p' r₂ := by
  cases h with
  | cons h hM =>
    cases hM with
    | cons h' _ => exact ⟨_, _, _, _, h, h'⟩

/-- An event keeps the order of two strands that do not cross in it. -/
theorem Draws.pos_lt_iff {e : Sym2 (Strand l ν)} (h : Draws i r e p r') {x y : Strand l ν}
    (hxy : s(x, y) ≠ e) : r.pos x < r.pos y ↔ r'.pos x < r'.pos y := by
  rcases h.adjacent with ⟨rfl, -⟩ | ⟨s, t, rfl, ha⟩
  · exact .rfl
  · exact ha.lt_iff_of_ne x y hxy

/-- Three neighbouring strands, at most one of them black, cross each other in the two possible
orders: the stacks are the two sides of a move. -/
theorem crossingMove_of_run {x y z : Strand l ν} (hxy : r.pos x < r.pos y)
    (hyz : r.pos y < r.pos z) (hb : [x, y, z].countP Sum.isRight ≤ 1)
    (h : Run i r [s(x, y), s(x, z), s(y, z)] E r')
    (h' : Run i r [s(y, z), s(x, z), s(x, y)] E' r'') :
    CrossingMove E E' ∨ CrossingMove E' E := by
  obtain ⟨p₁, p₂, r₁, r₂, h1, h2⟩ := h.exists_draws
  obtain ⟨q₁, q₂, s₁, s₂, h1', h2'⟩ := h'.exists_draws
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
  · obtain ⟨m, hx, hy, hk⟩ := h1.exists_red hxy
    obtain ⟨m', hy', hz, hk'⟩ := h1'.exists_red hyz
    have hm : hi m = lo m' := r.red.injective (hy.symm.trans hy')
    obtain ⟨_, h3, h3'⟩ := exists_run_red (lam := lam) (i := i) r.red hm hk hk'
      (congrArg Sum.inl hx) (congrArg Sum.inl hy) (congrArg Sum.inl hz)
    obtain ⟨rfl, -⟩ := h.unique h3
    obtain ⟨rfl, -⟩ := h'.unique h3'
    exact Or.inl (Or.inr (Or.inr (Or.inr ⟨m, m', _, hm, hk, hk', rfl, rfl⟩)))
  · obtain ⟨m, hx, hy, hk⟩ := h1.exists_red hxy
    obtain ⟨hr, m', hy', ⟨ho, -, hs, hz⟩ | ⟨-, hlt, -⟩⟩ := h1'.exists_step
    swap
    · exact absurd hlt hyz.not_gt
    have hxz := (h1'.pos_lt_iff (x := Sum.inl x) (y := Sum.inr z) fun e => hxy.ne (by simp_all)).1
      (hxy.trans hyz)
    obtain ⟨-, m'', hx', ⟨ho', -, hu, -⟩ | ⟨-, hlt, -⟩⟩ := h2'.exists_step
    swap
    · exact absurd hlt hxz.not_gt
    obtain rfl : m' = hi m := r.red.injective (hy'.symm.trans hy)
    rw [hr] at hx'
    obtain rfl : m'' = lo m := r.red.injective (hx'.symm.trans hx)
    obtain ⟨_, h3, h3'⟩ := exists_run_right r.red ho ho' hs hu hk (congrArg Sum.inl hx)
      (congrArg Sum.inl hy) (congrArg Sum.inr hz)
    obtain ⟨rfl, -⟩ := h.unique h3
    obtain ⟨rfl, -⟩ := h'.unique h3'
    exact Or.inl (Or.inl ⟨m, _, _, _, hs, hu, rfl, rfl⟩)
  · rw [Sym2.eq_swap] at h1'
    obtain ⟨-, m₁, hx, ⟨ho, -, hu, hy⟩ | ⟨-, hlt, -⟩⟩ := h1.exists_step
    swap
    · exact absurd hlt hxy.not_gt
    obtain ⟨-, m₂, hz, ⟨-, hlt, -⟩ | ⟨ho', -, hs, hy'⟩⟩ := h1'.exists_step
    · exact absurd hlt hyz.not_gt
    -- the two red strands are neighbours
    have h3 : (r.kappa m₁ : ℕ) = s₁.kappa m₂ := by
      have := r.order.injective (hy.symm.trans (hy'.trans (by rw [ho'])))
      exact (congrArg Fin.val this :)
    have h4 : (r.kappa m₂ : ℕ) = s₁.kappa m₂ + 1 := hs.2.1
    have h5 : (r₁.kappa m₁ : ℕ) = r.kappa m₁ + 1 := hu.2.1
    have h6 : m₁ < m₂ := by
      by_contra! hle
      have : (r.kappa m₂ : ℕ) ≤ r.kappa m₁ := r.kappa.monotone hle
      omega
    have h7 : (m₂ : ℕ) = m₁ + 1 := by
      refine le_antisymm ?_ h6
      by_contra! hlt
      obtain ⟨k, hk⟩ : ∃ k : Fin l, (k : ℕ) = m₁ + 1 := ⟨⟨m₁ + 1, by omega⟩, rfl⟩
      have h8 : r₁.kappa k = r.kappa k := hu.2.2 k fun e => by omega
      have h9 : r.kappa k = s₁.kappa k := hs.2.2 k fun e => by omega
      have h10 : r₁.kappa m₁ ≤ r₁.kappa k := r₁.kappa.monotone (by rw [Fin.le_def]; omega)
      rw [h8, h9] at h10
      have h11 : (r₁.kappa m₁ : ℕ) ≤ s₁.kappa m₂ :=
        h10.trans (s₁.kappa.monotone (by rw [Fin.le_def]; omega))
      omega
    obtain ⟨m, rfl, rfl⟩ : ∃ m : Fin (l - 1), lo m = m₁ ∧ hi m = m₂ :=
      ⟨⟨m₁, by omega⟩, Fin.ext rfl, Fin.ext h7.symm⟩
    have hk : s₁.kappa (lo m) = s₁.kappa (hi m) := by
      refine Eq.trans ?_ (Fin.ext h3)
      exact (hs.2.2 _ (StrandRow.lo_ne_hi m)).symm
    obtain ⟨_, h8, h8'⟩ := exists_run_middle r.red ho' ho hs hu hk (congrArg Sum.inl hx)
      (congrArg Sum.inr hy') (congrArg Sum.inl hz)
    obtain ⟨rfl, -⟩ := h.unique h8
    obtain ⟨rfl, -⟩ := h'.unique h8'
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨m, _, _, _, hs, hu, rfl, rfl⟩)))
  · simp [List.countP_cons] at hb
  · obtain ⟨m, hy, hz, hk⟩ := h1'.exists_red hyz
    rw [Sym2.eq_swap] at h1 h2
    obtain ⟨hr, m', hy', ⟨-, hlt, -⟩ | ⟨ho, -, hu, -⟩⟩ := h1.exists_step
    · exact absurd hlt hxy.not_gt
    have hxz := (h1.pos_lt_iff (x := Sum.inr x) (y := Sum.inl z) fun e => hyz.ne (by simp_all)).1
      (hxy.trans hyz)
    obtain ⟨-, m'', hz', ⟨-, hlt, -⟩ | ⟨ho', -, hs, hx⟩⟩ := h2.exists_step
    · exact absurd hlt hxz.not_gt
    obtain rfl : m' = lo m := r.red.injective (hy'.symm.trans hy)
    rw [hr] at hz'
    obtain rfl : m'' = hi m := r.red.injective (hz'.symm.trans hz)
    obtain ⟨_, h3, h3'⟩ := exists_run_left r.red ho' ho hs hu ((kappa_iff_of_step hs hu).2 hk)
      (congrArg Sum.inr hx) (congrArg Sum.inl hy) (congrArg Sum.inl hz)
    obtain ⟨rfl, -⟩ := h.unique h3
    obtain ⟨rfl, -⟩ := h'.unique h3'
    exact Or.inr (Or.inr (Or.inl ⟨m, _, _, _, hs, hu, rfl, rfl⟩))
  · simp [List.countP_cons] at hb
  · simp [List.countP_cons] at hb
  · simp [List.countP_cons] at hb

end WStrandRow

open WStrandRow in
/-- The two sides of a move are stacks of the crossings of three strands, at most one of them
black, in the two possible orders. -/
theorem WStendhalDiagram.CrossingMove.exists_run {r : WStrandRow l ν} {E E' : List (Piece lam ν)}
    (h : CrossingMove E E') {t : StendhalTriple lam ν}
    (hE : IsStack E (r.triple i) t ∨ IsStack E' (r.triple i) t) :
    ∃ (x y z : Strand l ν) (r' : WStrandRow l ν), r.pos x < r.pos y ∧ r.pos y < r.pos z ∧
      [x, y, z].countP Sum.isRight ≤ 1 ∧
        (WStrandRow.Run i r [s(x, y), s(x, z), s(y, z)] E r' ∧
            WStrandRow.Run i r [s(y, z), s(x, z), s(x, y)] E' r' ∨
          WStrandRow.Run i r [s(x, y), s(x, z), s(y, z)] E' r' ∧
            WStrandRow.Run i r [s(y, z), s(x, z), s(x, y)] E r') := by
  obtain ⟨r, σ⟩ := r
  have hp {m m' : Fin l} (hm : m < m') :
      pos ⟨r, σ⟩ (Sum.inl (σ m)) < pos ⟨r, σ⟩ (Sum.inl (σ m')) :=
    (fits_pos ⟨r, σ⟩).strictMono hm
  have hl (m : Fin (l - 1)) : lo m < hi m := Nat.lt_succ_self _
  rcases h with ⟨m, S, U, T, hs, hu, rfl, rfl⟩ | ⟨m, S, U, T, hs, hu, rfl, rfl⟩ |
    ⟨m, S, U, T, hs, hu, rfl, rfl⟩ | ⟨m, m', S, hm, hk, hk', rfl, rfl⟩
  · obtain ⟨rfl, hk⟩ : r.triple i = S ∧ S.kappa (lo m) = S.kappa (hi m) := hE.elim
      (fun h => ⟨h.2.2.2.2.2.2, h.2.2.2.2.1⟩)
      fun h => ⟨h.2.2.2.2.2.2, (kappa_iff_of_step hs hu).2 h.1⟩
    obtain ⟨u, ho, rfl⟩ := StrandRow.exists_row (r := r) (i := i) hs.1
    obtain ⟨v, ho', rfl⟩ := StrandRow.exists_row (r := u) (i := i) hu.1
    obtain ⟨r', h⟩ := exists_run_right σ ho ho' hs hu hk rfl rfl rfl
    exact ⟨_, _, _, r', hp (hl m), (pos_lt_of_step σ ho hs).1, by simp [List.countP_cons],
      Or.inl h⟩
  · obtain ⟨rfl, hk⟩ : r.triple i = T ∧ S.kappa (lo m) = S.kappa (hi m) := hE.elim
      (fun h => ⟨h.2.2.2.2.2.2, (kappa_iff_of_step hs hu).2 h.2.2.2.2.1⟩)
      fun h => ⟨h.2.2.2.2.2.2, h.1⟩
    obtain ⟨u, ho, rfl⟩ := StrandRow.exists_row (r := r) (i := i) hu.1.symm
    obtain ⟨v, ho', rfl⟩ := StrandRow.exists_row (r := u) (i := i) hs.1.symm
    obtain ⟨r', h⟩ := exists_run_left σ ho'.symm ho.symm hs hu hk rfl rfl rfl
    refine ⟨_, _, _, r', ?_, hp (hl m), by simp [List.countP_cons], Or.inr h⟩
    rw [strand_eq ho'.symm hs hu hk]
    exact (pos_lt_of_step σ ho.symm hu).2
  · obtain ⟨rfl, hk⟩ : r.triple i = U ∧ S.kappa (lo m) = S.kappa (hi m) := hE.elim
      (fun h => ⟨h.2.2.2.2.2.2, (kappa_iff_of_step hs hu).2 h.2.2.1⟩)
      fun h => ⟨h.2.2.2.2.2.2, h.2.2.1⟩
    obtain ⟨u, ho, rfl⟩ := StrandRow.exists_row (r := r) (i := i) hs.1.symm
    obtain ⟨v, ho', rfl⟩ := StrandRow.exists_row (r := r) (i := i) hu.1
    obtain ⟨r', h⟩ := exists_run_middle σ ho.symm ho' hs hu hk rfl rfl rfl
    refine ⟨_, _, _, r', ?_, (pos_lt_of_step σ ho.symm hs).2, by simp [List.countP_cons], Or.inl h⟩
    rw [strand_eq ho.symm hs hu hk]
    exact (pos_lt_of_step σ ho' hu).1
  · obtain rfl : r.triple i = S := hE.elim (fun h => h.2.2.2.2.2.2) fun h => h.2.2.2.2.2.2
    obtain ⟨r', h⟩ := exists_run_red (lam := lam) (i := i) σ hm hk hk' rfl rfl rfl
    exact ⟨_, _, _, r', hp (hl m), hm ▸ hp (hl m'), by simp, Or.inl h⟩

end KLR
