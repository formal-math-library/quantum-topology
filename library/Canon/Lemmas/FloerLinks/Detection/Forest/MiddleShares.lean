/-
Lemmas only: which squares take single points of which edges in the middle chain.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.DoorChart
import Canon.Lemmas.FloerLinks.Detection.Forest.EvenOwners

/-!
# Single points on edges

Every vertex off the curve has an owner, and claims for it the first point of the side that
follows it round the owner.  By bits on the interior edges a square wants an odd number of points
from some of its sides, and then takes a single point of such a side besides pairs along it.  A
square wants this from evenly many sides, at most two squares from one edge, and only squares
alone with their sign there; on every edge they are as many, modulo `2`, as the claims.

## Main definitions

* `FloerLinks.Detection.Claims`, `FloerLinks.Detection.wantedBit`

## Main results

* `FloerLinks.Detection.sum_wantedBit_eq_zero`: evenly many wanted sides.
* `FloerLinks.Detection.card_wanting`: the squares that want from one edge.
-/

open Grid.Cubical Finset

namespace FloerLinks.Detection

variable {ι : Type*} {S : Finset Vertex} {next : Equiv.Perm Vertex} {sq : ι → Square}
  {τ : ι → ℤˣ}

/-- The corner that follows the given one round a square. -/
def followingCorner (s : Square) (v : Vertex) : Vertex :=
  if v = s.base then s.middle₁ else if v = s.middle₁ then s.top else
    if v = s.top then s.middle₂ else s.base

/-- The square owns `u` and claims the first point from it towards `w`. -/
def Claims (own : Vertex → Option ι) (sq : ι → Square) (r : ι) (u w : Vertex) : Prop :=
  own u = some r ∧ followingCorner (sq r) u = w

open Classical in
/-- Whether a square wants an odd number of points of an edge besides the claimed ones. -/
noncomputable def wantedBit (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square)
    (τ : ι → ℤˣ) (own : Vertex → Option ι) (b : Sym2 Vertex → ZMod 2) (r : ι) (u w : Vertex) :
    ZMod 2 :=
  (if Claims own sq r u w then 1 else 0) + (if Claims own sq r w u then 1 else 0) +
    if IsInteriorSide S next sq τ r u w then b s(u, w) else 0

/-- The corners of a square are different. -/
theorem corners_ne (s : Square) :
    s.base ≠ s.middle₁ ∧ s.base ≠ s.top ∧ s.base ≠ s.middle₂ ∧ s.middle₁ ≠ s.top ∧
      s.middle₁ ≠ s.middle₂ ∧ s.top ≠ s.middle₂ := by
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  cases P <;> simp [Square.middle₁, Square.middle₂, Square.top]

/-- The second end of a side is one step above the first. -/
theorem level_sideEnds (s : Square) (e : CellSide) :
    (sideEnds s e).2.level = (sideEnds s e).1.level + 1 := by
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  cases P <;> cases e <;>
    simp [sideEnds, Square.middle₁, Square.middle₂, Square.top, Vertex.level] <;> ring

/-- The sides of a square are different edges. -/
theorem mk_sideEnds_injective (s : Square) :
    Function.Injective fun e => s((sideEnds s e).1, (sideEnds s e).2) := by
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  intro e e' h
  cases e <;> cases e' <;> first
    | rfl
    | (cases P <;>
        simp [sideEnds, Square.middle₁, Square.middle₂, Square.top] at h)

/-- The following corner ends a side. -/
theorem boundary_followingCorner {s : Square} {v : Vertex} (hv : v ∈ squareVertices s) :
    s.boundary v (followingCorner s v) ≠ 0 := by
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  rw [mem_squareVertices] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> cases P <;>
    simp [followingCorner, Square.boundary, edgeChain, Square.middle₁, Square.middle₂, Square.top]

/-- A square is at the vertices it is free at. -/
theorem IsFreeAt.mem_squareVertices {r : ι} {v : Vertex} (h : IsFreeAt sq τ r v) :
    v ∈ squareVertices (sq r) := by
  obtain ⟨o, p, e, -⟩ := h
  exact Detection.mem_squareVertices.2 (e ▸ Lattice.vertex_octantFace v o p)

variable {own : Vertex → Option ι} {b : Sym2 Vertex → ZMod 2} {r : ι} {u w : Vertex}

/-- Claims are made at one edge by one square. -/
theorem Claims.eq {r' : ι} {w' : Vertex} (h : Claims own sq r u w) (h' : Claims own sq r' u w') :
    r = r' ∧ w = w' := by
  obtain rfl := Option.some.inj (h.1.symm.trans h'.1)
  exact ⟨rfl, h.2.symm.trans h'.2⟩

variable [Fintype ι] {lo hi : Vertex} {lev : ι → ℕ}

/-- **A claiming square is alone with its sign** on the edge, which is off the curve. -/
theorem Claims.isAloneAt (h : IsSampledChain lo hi S next sq τ lev)
    (hown : ∀ v r, own v = some r → v ∉ S ∧ IsSoleFreeAt sq τ r v) (hc : Claims own sq r u w) :
    u ∉ S ∧ (sq r).boundary u w ≠ 0 ∧ IsAloneAt sq τ r u w := by
  obtain ⟨hu, hf⟩ := hown u r hc.1
  have hb : (sq r).boundary u w ≠ 0 :=
    hc.2 ▸ boundary_followingCorner hf.isFreeAt.mem_squareVertices
  exact ⟨hu, hb, h.isAloneAt_of_isFreeAt hu hf.isFreeAt (mul_ne_zero (Units.ne_zero _) hb)⟩

omit [Fintype ι] in
/-- An interior edge has two squares with opposite signs, so both are alone. -/
theorem IsInteriorSide.isAloneAt {lev : ι → ℕ}
    (hedges : ∀ u v t, curveChain S next u v = 0 → edgeSign sq τ t u v ≠ 0 →
      ∃ r r', lev r = lev r' ∧ edgeSign sq τ r u v ≠ 0 ∧
        edgeSign sq τ r' u v = -edgeSign sq τ r u v)
    (hi : IsInteriorSide S next sq τ r u w) : IsAloneAt sq τ r u w := by
  obtain ⟨hc, hr, r', hne, hr', hall⟩ := hi
  obtain ⟨s, s', -, hs, hs'⟩ := hedges u w r hc hr
  refine ⟨hr, fun x hx => by_contra fun hxr => ?_⟩
  obtain rfl : x = r' := (hall x (hx.trans_ne hr)).resolve_left hxr
  rcases hall s hs with rfl | rfl <;> rcases hall s' (by omega) with rfl | rfl <;> omega

/-- A square that wants from an edge is alone there with its sign. -/
theorem isAloneAt_of_wantedBit (h : IsSampledChain lo hi S next sq τ lev)
    (hown : ∀ v r, own v = some r → v ∉ S ∧ IsSoleFreeAt sq τ r v)
    (hb : wantedBit S next sq τ own b r u w ≠ 0) :
    curveChain S next u w = 0 ∧ IsAloneAt sq τ r u w := by
  classical
  by_cases h₁ : Claims own sq r u w
  · obtain ⟨hu, -, ha⟩ := h₁.isAloneAt h hown
    exact ⟨curveChain_eq_zero_of_notMem h.curve (.inl hu), ha⟩
  by_cases h₂ : Claims own sq r w u
  · obtain ⟨hw, -, ha⟩ := h₂.isAloneAt h hown
    exact ⟨curveChain_eq_zero_of_notMem h.curve (.inr hw), IsAloneAt.comm.1 ha⟩
  by_cases h₃ : IsInteriorSide S next sq τ r u w
  · refine ⟨h₃.1, h₃.isAloneAt (lev := lev) fun u v t hc ht => ?_⟩
    obtain ⟨s, s', hl, hs, hs', -⟩ := h.edges u v t hc ht
    exact ⟨s, s', hl, hs, hs'⟩
  exact absurd (by simp [wantedBit, h₁, h₂, h₃]) hb

open Classical in
/-- The squares that want from an edge. -/
noncomputable def wanting (S : Finset Vertex) (next : Equiv.Perm Vertex) (sq : ι → Square)
    (τ : ι → ℤˣ) (own : Vertex → Option ι) (b : Sym2 Vertex → ZMod 2) (u w : Vertex) :
    Finset ι :=
  univ.filter fun r => wantedBit S next sq τ own b r u w = 1

open Classical in
/-- **At most two squares want from an edge, as many modulo `2` as claim on it.** -/
theorem card_wanting (h : IsSampledChain lo hi S next sq τ lev)
    (hown : ∀ v r, own v = some r → v ∉ S ∧ IsSoleFreeAt sq τ r v) (u w : Vertex) :
    (wanting S next sq τ own b u w).card ≤ 2 ∧
      (wanting S next sq τ own b u w).card % 2 =
        ((if ∃ r, Claims own sq r u w then 1 else 0) +
          if ∃ r, Claims own sq r w u then 1 else 0) % 2 := by
  set W := wanting S next sq τ own b u w with hW
  have hzmod : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hsum : (W.card : ZMod 2) = ∑ r, wantedBit S next sq τ own b r u w := by
    rw [hW, wanting, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun r _ => ?_
    rcases hzmod (wantedBit S next sq τ own b r u w) with e | e <;> simp [e]
  -- at most two squares are alone with their sign
  have htwo : W.card ≤ 2 := by
    rcases W.eq_empty_or_nonempty with e | ⟨x, hx⟩
    · simp [e]
    have hal : ∀ y ∈ W, IsAloneAt sq τ y u w := fun y hy =>
      (isAloneAt_of_wantedBit h hown (by rw [(mem_filter.1 hy).2]; exact one_ne_zero)).2
    refine le_trans ?_ (Finset.card_le_two (a := (1 : ℤ)) (b := -1))
    refine card_le_card_of_injOn (fun r => edgeSign sq τ r u w) (fun y hy => ?_) fun y hy z hz e =>
      ((hal y hy).2 z e.symm).symm
    simpa using edgeSign_eq_one_or (hal y hy).1
  refine ⟨htwo, ?_⟩
  have hclaim : ∀ u w : Vertex, (∑ r, if Claims own sq r u w then (1 : ZMod 2) else 0) =
      if ∃ r, Claims own sq r u w then 1 else 0 := fun u w => by
    split_ifs with hex
    · obtain ⟨r, hr⟩ := hex
      rw [sum_eq_single r (fun x _ hx => if_neg fun hx' => hx (hx'.eq hr).1)
        fun h => absurd (mem_univ _) h, if_pos hr]
    · exact sum_eq_zero fun r _ => if_neg fun hr => hex ⟨r, hr⟩
  have hint : (∑ r, if IsInteriorSide S next sq τ r u w then b s(u, w) else 0) = 0 := by
    by_cases hex : ∃ r, IsInteriorSide S next sq τ r u w
    · obtain ⟨r, hc, hr, r', hne, hr', hall⟩ := hex
      have key : univ.filter (fun x => IsInteriorSide S next sq τ x u w) = {r, r'} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        refine ⟨fun hx => hall x hx.2.1, ?_⟩
        rintro (rfl | rfl)
        exacts [⟨hc, hr, r', hne, hr', hall⟩,
          ⟨hc, hr', r, hne.symm, hr, fun y hy => (hall y hy).symm⟩]
      rw [← sum_filter, key, sum_pair hne.symm]
      exact CharTwo.add_self_eq_zero _
    · push Not at hex
      exact sum_eq_zero fun r _ => if_neg (hex r)
  have e : (W.card : ZMod 2) = (((if ∃ r, Claims own sq r u w then 1 else 0) +
      if ∃ r, Claims own sq r w u then 1 else 0 : ℕ) : ZMod 2) := by
    simp only [hsum, wantedBit, sum_add_distrib, hclaim, hint, add_zero]
    push_cast
    rfl
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 e

open Classical in
/-- **Every square wants from evenly many sides.** -/
theorem sum_wantedBit_eq_zero
    (hown : ∀ v r, own v = some r → v ∉ S ∧ IsSoleFreeAt sq τ r v)
    (hb : ∀ r, ((((univ.biUnion fun t => squareVertices (sq t)) \ S).filter
      fun v => own v = some r).card : ZMod 2) + ∑ e ∈ interiorSides S next sq τ r, b e = 0)
    (r : ι) :
    wantedBit S next sq τ own b r (sideEnds (sq r) .bottom).1 (sideEnds (sq r) .bottom).2 +
      wantedBit S next sq τ own b r (sideEnds (sq r) .right).1 (sideEnds (sq r) .right).2 +
      wantedBit S next sq τ own b r (sideEnds (sq r) .top).1 (sideEnds (sq r) .top).2 +
      wantedBit S next sq τ own b r (sideEnds (sq r) .left).1 (sideEnds (sq r) .left).2 = 0 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := corners_ne (sq r)
  refine Eq.trans ?_ (hb r)
  -- the owned corners
  have hcard : ((((univ.biUnion fun t => squareVertices (sq t)) \ S).filter
      fun v => own v = some r).card : ZMod 2) =
      (if own (sq r).base = some r then 1 else 0) + (if own (sq r).middle₁ = some r then 1 else 0) +
        (if own (sq r).top = some r then 1 else 0) +
        if own (sq r).middle₂ = some r then 1 else 0 := by
    rw [show ((univ.biUnion fun t => squareVertices (sq t)) \ S).filter
        (fun v => own v = some r) = (squareVertices (sq r)).filter fun v => own v = some r by
      ext v
      simp only [mem_filter, mem_sdiff, mem_biUnion, mem_univ, true_and, and_congr_left_iff]
      exact fun hv => ⟨fun _ => (hown v r hv).2.isFreeAt.mem_squareVertices,
        fun hm => ⟨⟨r, hm⟩, (hown v r hv).1⟩⟩]
    rw [card_filter, Nat.cast_sum, squareVertices, sum_insert (by simp [n₁, n₂, n₃]),
      sum_insert (by simp [n₄, n₅]), sum_insert (by simp [n₆]), sum_singleton]
    push_cast
    ring
  -- the interior sides
  have hint : ∑ e ∈ interiorSides S next sq τ r, b e =
      ∑ e ∈ ({.bottom, .right, .top, .left} : Finset CellSide),
        if IsInteriorSide S next sq τ r (sideEnds (sq r) e).1 (sideEnds (sq r) e).2 then
          b s((sideEnds (sq r) e).1, (sideEnds (sq r) e).2) else 0 := by
    rw [← sum_filter, ← sum_image (g := fun e => s((sideEnds (sq r) e).1, (sideEnds (sq r) e).2))
      fun e _ e' _ h => mk_sideEnds_injective _ h]
    refine (sum_congr ?_ fun _ _ => rfl)
    ext z
    induction z using Sym2.ind with
    | h x y =>
      simp only [mk_mem_interiorSides, mem_image, mem_filter]
      constructor
      · intro hi
        obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_sideEnds_eq (right_ne_zero_of_mul hi.2.1)
        exacts [⟨e, ⟨by cases e <;> simp, hi⟩, rfl⟩,
          ⟨e, ⟨by cases e <;> simp, hi.comm⟩, Sym2.eq_swap⟩]
      · rintro ⟨e, ⟨-, hi⟩, he⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hi, hi.comm]
  rw [hcard, hint, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
    sum_singleton]
  simp only [wantedBit, Claims, followingCorner, sideEnds, n₁, n₂, n₄, n₅, n₁.symm,
    n₂.symm, n₃.symm, n₄.symm, n₅.symm, n₆.symm, if_true, if_false, and_true, and_false]
  ring

end FloerLinks.Detection
