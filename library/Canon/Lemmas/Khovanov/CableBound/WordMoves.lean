/-
Bigons, curls and smoothings in words in Morse position.
-/
import Canon.Lemmas.Khovanov.CableBound.Planar

/-!
# Bigons, curls and smoothings in words

Two opposite crossings of the same neighbouring strands cancel, a curl is removed with a shift
of the bidegree by `(1, 3)` up or down, and the rank at a crossing is bounded by those of its
two smoothings.

## Main results

* `KhovanovB.PlatWord.moves_bigon`
* `KhovanovB.PlatWord.moves_curl_peak`, `KhovanovB.PlatWord.moves_curl_valley`
* `KhovanovB.PlatWord.exists_resolution`
-/

namespace KhovanovB

open Function Equiv PermCube

namespace PlatWord

variable {α : Type*}

/-- The vertical smoothing of a crossing joins each strand to the one below it. -/
theorem glued_vertical (o v : Bool) (a b c d : α) :
    Glued (!v) (quadOf o v a b c d) ↔ a = c ∧ b = d := by
  cases o <;> cases v <;> simp [quadOf, eq_comm, and_comm]

/-- The horizontal smoothing of a crossing joins the two strands above and the two below. -/
theorem glued_horizontal (o v : Bool) (a b c d : α) :
    Glued v (quadOf o v a b c d) ↔ a = b ∧ c = d := by
  cases o <;> cases v <;> simp [quadOf, eq_comm]

/-- Readings of a part at a place split off the strands to its left. -/
theorem Reads.exists_local {p₀ : Piece} {p : List Piece} {i : ℕ} {l N : List α}
    {C : Multiset (Quad α)} {m : List α}
    (h : Reads false ((p₀ :: p).map (Piece.shift i)) l N C m) :
    ∃ A l' m', A.length = i ∧ l = A ++ l' ∧ m = A ++ m' ∧ Reads i.bodd (p₀ :: p) l' N C m' := by
  obtain ⟨A, l', hA, rfl⟩ := h.exists_eq_append
  obtain ⟨m', rfl, hm⟩ := (reads_shift i hA).1 h
  exact ⟨A, l', m', hA, rfl, rfl, by simpa using hm⟩

theorem reads_of_local {p : List Piece} {i : ℕ} {A l N : List α} {C : Multiset (Quad α)}
    {m : List α} (hA : A.length = i) (h : Reads i.bodd p l N C m) :
    Reads false (p.map (Piece.shift i)) (A ++ l) N C (A ++ m) :=
  (reads_shift i hA).2 ⟨m, rfl, by simpa using h⟩

theorem exists_eq_append_two {β : Type*} {i : ℕ} {A B : List α} {a b : α} {L : List β}
    (hA : A.length = i) (hl : L.length = (A ++ a :: b :: B).length) :
    ∃ A' a' b' B', A'.length = i ∧ L = A' ++ a' :: b' :: B' := by
  simp only [List.length_append, List.length_cons, hA] at hl
  obtain ⟨A', T, hA', rfl⟩ : ∃ A' T, A'.length = i ∧ L = A' ++ T :=
    ⟨L.take i, L.drop i, by simp; omega, (List.take_append_drop i L).symm⟩
  rcases T with _ | ⟨a', _ | ⟨b', B'⟩⟩
  · simp [hA'] at hl
  · simp [hA'] at hl
  · exact ⟨A', a', b', B', hA', rfl⟩

theorem reads_bigon {o v : Bool} {l N : List α} {C : Multiset (Quad α)} {m : List α} :
    Reads o [.cross 0 v, .cross 0 (!v)] l N C m ↔ ∃ a b c d e f B, l = a :: b :: B ∧
      N = [c, d, e, f] ∧ C = quadOf o v a b c d ::ₘ {quadOf o (!v) c d e f} ∧
      m = e :: f :: B := by
  simp only [Reads, step_cross_zero]
  constructor
  · rintro ⟨_, _, _, _, _, ⟨a, b, c, d, B, rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
      ⟨c', d', e, f, B', h, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨a, b, c, d, e, f, B, rfl, rfl, by simp, rfl⟩
  · rintro ⟨a, b, c, d, e, f, B, rfl, rfl, rfl, rfl⟩
    exact ⟨[c, d], _, _, [e, f], _, ⟨a, b, c, d, B, rfl, rfl, rfl, rfl⟩, ⟨[e, f], _, _, [], 0,
      ⟨c, d, e, f, B, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, by simp⟩

/-- **Two opposite crossings cancel.** -/
theorem moves_bigon (i : ℕ) (v : Bool) : Moves [.cross i v, .cross i (!v)] [] 0 := by
  intro w₁ w₂ m C hC
  obtain ⟨l, N₀, C₀, k, R, h0, hcode, hcut⟩ := hC.cut
  rw [show [Piece.cross i v, Piece.cross i (!v)] =
    [Piece.cross 0 v, Piece.cross 0 (!v)].map (Piece.shift i) from rfl] at h0
  obtain ⟨A, l', k', hA, rfl, rfl, hloc⟩ := h0.exists_local
  obtain ⟨a, b, c, d, e, f, B, rfl, rfl, rfl, rfl⟩ := reads_bigon.1 hloc
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := by
    have h := congrArg Multiset.card hcode
    simp [PermCube.code] at h
    exact ⟨m - 2, by omega⟩
  obtain ⟨E, κ, κ', hne, hκ, hκ', hfκ, hfκ', hcases, hkeep, hE⟩ :=
    exists_erasing₂ (q := quadOf i.bodd v a b c d) (q' := quadOf i.bodd (!v) c d e f) (R := R)
      (by rw [hcode]; simp) (!v) v
  have g1 := E.glued_cls (d := κ) fun x => (hkeep x).1
  have g2 := E.glued_cls (d := κ') fun x => (hkeep x).2
  rw [hκ, hfκ, map_quadOf, glued_vertical] at g1
  rw [hκ', hfκ', map_quadOf] at g2
  have g2' := (glued_vertical i.bodd (!v) (E.cls c) (E.cls d) (E.cls e) (E.cls f)).1
    (by rwa [Bool.not_not])
  refine ⟨n, E.cube, hcut E.cube E.cls [] [] 0 ?_ ?_ E.fixed_cube ?_ ?_ ?_, fun i' k' => ?_⟩
  · simp [g1.1, g1.2, g2'.1, g2'.2]
  · simpa using hE
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [g1.1, g1.2, g2'.1, g2'.2]
  · exact fun y => Or.inl (Quot.exists_rep y)
  · rintro β L M D K hl ⟨rfl, rfl, rfl⟩
    obtain ⟨A', a', b', B', hA', rfl⟩ := exists_eq_append_two hA hl
    refine ⟨[a', b', a', b'], _, reads_of_local hA'
      (reads_bigon.2 ⟨a', b', a', b', a', b', B', rfl, rfl, rfl, rfl⟩), fun φ hL hN => ?_⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hN
    rw [List.map_append, List.map_cons, List.map_cons] at hL
    obtain ⟨-, hab⟩ := List.append_inj hL (by simp [hA, hA'])
    simp only [List.cons.injEq] at hab
    obtain ⟨φ', hφ'⟩ := E.exists_lift hC.fixed φ fun x hx => by
      rcases hcases x with rfl | rfl | ⟨y, hy⟩
      · rw [hκ, hfκ, map_quadOf, glued_vertical]
        exact ⟨hab.1.trans hN.1.symm, hab.2.1.trans hN.2.1.symm⟩
      · rw [hκ', hfκ', map_quadOf]
        have := (glued_vertical i.bodd (!v) (φ c) (φ d) (φ e) (φ f)).2
          ⟨hN.1.trans hN.2.2.1.symm, hN.2.1.trans hN.2.2.2.symm⟩
        rwa [Bool.not_not] at this
      · exact absurd hy (hx y)
    exact ⟨φ', hφ', rfl⟩
  -- the small circle
  · suffices h : ∃ (p q : Fin (n + 2)) (X Y : C.Pt), p ≠ q ∧
        (∀ x, x = p ∨ x = q ∨ ∃ y, E.keep y = x) ∧ (∀ y, E.keep y ≠ p ∧ E.keep y ≠ q) ∧
        E.fixed p = false ∧ E.fixed q = true ∧ X ∉ ({c, d} : Set C.Pt) ∧ Y ∉ ({c, d} : Set C.Pt) ∧
        (∀ s, s p = true → s q = false → C.step s c = d ∧ C.step s d = c) ∧
        ((C.fst p ∈ ({c, d} : Set C.Pt) ∧ C.snd p = X) ∨
          (C.snd p ∈ ({c, d} : Set C.Pt) ∧ C.fst p = X)) ∧
        ((C.fst q ∈ ({c, d} : Set C.Pt) ∧ C.snd q = Y) ∨
          (C.snd q ∈ ({c, d} : Set C.Pt) ∧ C.fst q = Y)) ∧
        ∀ z, z ≠ p → z ≠ q → C.fst z ∉ ({c, d} : Set C.Pt) ∧ C.snd z ∉ ({c, d} : Set C.Pt) by
      obtain ⟨p, q, X, Y, hpq, hcs, hk, hp, hq, hX, hY, hW, hP, hQ, ho⟩ := h
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero]
      refine E.rank_eq_of_bigon rfl hpq hcs hk hp hq (Set.insert_nonempty c {d}) hX hY
        (fun s h1 h2 x hx => ?_) (fun s h1 h2 x hx y hy => ?_) hP hQ ho i' k'
      · rcases hx with rfl | rfl <;> simp [(hW s h1 h2).1, (hW s h1 h2).2]
      · have hcd : (C.step s).SameCycle c d := ⟨1, by simp [(hW s h1 h2).1]⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [Perm.SameCycle.refl _ _, hcd, hcd.symm, Perm.SameCycle.refl _ _]
    -- the inner arcs: one enters each of the two crossings
    have inner : ∀ x ∈ ({c, d} : Set C.Pt),
        (∃ w, C.mark (κ, w) = x) ∨ ∃ w, C.mark (κ', w) = x := by
      intro x hx
      cases ho : i.bodd <;> cases v <;>
        simp only [quadOf, ho, Bool.not_true, Bool.not_false, cond_true, cond_false] at hκ hκ' <;>
          rcases quad_cases hκ with ⟨e1, -, e3, -⟩ | ⟨e1, -, e3, -⟩ <;>
            rcases quad_cases hκ' with ⟨e1', -, e3', -⟩ | ⟨e1', -, e3', -⟩ <;>
              rcases hx with rfl | rfl <;>
                first
                  | exact Or.inl ⟨_, e1⟩
                  | exact Or.inl ⟨_, e3⟩
                  | exact Or.inr ⟨_, e1'⟩
    have others : ∀ z, z ≠ κ → z ≠ κ' → ∀ x ∈ ({c, d} : Set C.Pt),
        C.fst z ≠ x ∧ C.snd z ≠ x := by
      intro z hz hz' x hx
      rcases inner x hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨fun h => hz (Prod.mk.inj (C.mark_injective h)).1,
          fun h => hz (Prod.mk.inj (C.mark_injective h)).1⟩
      · exact ⟨fun h => hz' (Prod.mk.inj (C.mark_injective h)).1,
          fun h => hz' (Prod.mk.inj (C.mark_injective h)).1⟩
    cases ho : i.bodd <;> cases v <;>
      simp only [quadOf, ho, Bool.not_true, Bool.not_false, cond_true, cond_false]
        at hκ hκ' hfκ hfκ'
    -- the strands are in the order `a b`, `c d`, `e f`; `o = false`: `d` enters `κ`, `c` `κ'`
    · obtain ⟨h1, h2, h3, h4⟩ := ne_of_quad hne hκ hκ'
      refine ⟨κ', κ, f, a, hne.symm, fun x => (hcases x).elim (fun h => Or.inr (Or.inl h))
        (fun h => h.elim Or.inl fun h => Or.inr (Or.inr h)), fun y => ⟨(hkeep y).2, (hkeep y).1⟩,
        hfκ', hfκ, by simp [h4.symm, (ne_of_quad_self hκ').symm], by
          simp [h1, ne_of_quad_self hκ], fun s s1 s2 => ?_, ?_, ?_,
        fun z z1 z2 => ⟨fun hz => (others z z2 z1 _ hz).1 rfl,
          fun hz => (others z z2 z1 _ hz).2 rfl⟩⟩
      · obtain ⟨-, sd⟩ := step_of_quad hκ s
        obtain ⟨sc, -⟩ := step_of_quad hκ' s
        simp [sd, sc, s1, s2]
      · rcases quad_cases hκ' with ⟨e1, -, e3, -⟩ | ⟨e1, -, e3, -⟩ <;> simp [e1, e3]
      · rcases quad_cases hκ with ⟨e1, -, e3, -⟩ | ⟨e1, -, e3, -⟩ <;> simp [e1, e3]
    · obtain ⟨h1, h2, h3, h4⟩ := ne_of_quad hne hκ hκ'
      refine ⟨κ, κ', a, f, hne, hcases, hkeep, hfκ, hfκ', by
          simp [h1, ne_of_quad_self hκ], by simp [h4.symm, (ne_of_quad_self hκ').symm],
        fun s s1 s2 => ?_, ?_, ?_,
        fun z z1 z2 => ⟨fun hz => (others z z1 z2 _ hz).1 rfl,
          fun hz => (others z z1 z2 _ hz).2 rfl⟩⟩
      · obtain ⟨-, sd⟩ := step_of_quad hκ s
        obtain ⟨sc, -⟩ := step_of_quad hκ' s
        simp [sd, sc, s1, s2]
      · rcases quad_cases hκ with ⟨e1, -, e3, -⟩ | ⟨e1, -, e3, -⟩ <;> simp [e1, e3]
      · rcases quad_cases hκ' with ⟨e1, -, e3, -⟩ | ⟨e1, -, e3, -⟩ <;> simp [e1, e3]
    · obtain ⟨h1, h2, h3, h4⟩ := ne_of_quad hne hκ hκ'
      refine ⟨κ', κ, e, b, hne.symm, fun x => (hcases x).elim (fun h => Or.inr (Or.inl h))
        (fun h => h.elim Or.inl fun h => Or.inr (Or.inr h)), fun y => ⟨(hkeep y).2, (hkeep y).1⟩,
        hfκ', hfκ, by simp [h4.symm, (ne_of_quad_self hκ').symm], by
          simp [h1, ne_of_quad_self hκ], fun s s1 s2 => ?_, ?_, ?_,
        fun z z1 z2 => ⟨fun hz => (others z z2 z1 _ hz).1 rfl,
          fun hz => (others z z2 z1 _ hz).2 rfl⟩⟩
      · obtain ⟨-, sc⟩ := step_of_quad hκ s
        obtain ⟨sd, -⟩ := step_of_quad hκ' s
        simp [sd, sc, s1, s2]
      · rcases quad_cases hκ' with ⟨e1, -, e3, -⟩ | ⟨e1, -, e3, -⟩ <;> simp [e1, e3]
      · rcases quad_cases hκ with ⟨e1, -, e3, -⟩ | ⟨e1, -, e3, -⟩ <;> simp [e1, e3]
    · obtain ⟨h1, h2, h3, h4⟩ := ne_of_quad hne hκ hκ'
      refine ⟨κ, κ', b, e, hne, hcases, hkeep, hfκ, hfκ', by
          simp [h1, ne_of_quad_self hκ], by simp [h4.symm, (ne_of_quad_self hκ').symm],
        fun s s1 s2 => ?_, ?_, ?_,
        fun z z1 z2 => ⟨fun hz => (others z z1 z2 _ hz).1 rfl,
          fun hz => (others z z1 z2 _ hz).2 rfl⟩⟩
      · obtain ⟨-, sc⟩ := step_of_quad hκ s
        obtain ⟨sd, -⟩ := step_of_quad hκ' s
        simp [sd, sc, s1, s2]
      · rcases quad_cases hκ with ⟨e1, -, e3, -⟩ | ⟨e1, -, e3, -⟩ <;> simp [e1, e3]
      · rcases quad_cases hκ' with ⟨e1, -, e3, -⟩ | ⟨e1, -, e3, -⟩ <;> simp [e1, e3]

theorem reads_curl_peak {o v : Bool} {l N : List α} {C : Multiset (Quad α)} {m : List α} :
    Reads o [.peak 0, .cross 0 v] l N C m ↔ ∃ x c d, N = [x, c, d] ∧
      C = {quadOf o v x x c d} ∧ m = c :: d :: l := by
  simp only [Reads, step_peak_zero, step_cross_zero]
  constructor
  · rintro ⟨_, _, _, _, _, ⟨x, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
      ⟨a, b, c, d, B, h, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, c, d, rfl, by simp, rfl⟩
  · rintro ⟨x, c, d, rfl, rfl, rfl⟩
    exact ⟨[x], _, _, [c, d], _, ⟨x, rfl, rfl, rfl⟩, ⟨[c, d], _, _, [], 0,
      ⟨x, x, c, d, l, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, by simp⟩

theorem reads_curl_valley {o v : Bool} {l N : List α} {C : Multiset (Quad α)} {m : List α} :
    Reads o [.cross 0 v, .valley 0] l N C m ↔ ∃ a b z, l = a :: b :: m ∧ N = [z, z] ∧
      C = {quadOf o v a b z z} := by
  simp only [Reads, step_valley_zero, step_cross_zero]
  constructor
  · rintro ⟨_, _, _, _, _, ⟨a, b, c, d, B, rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
      ⟨z, rfl, rfl, h⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨a, b, _, rfl, rfl, by simp⟩
  · rintro ⟨a, b, z, rfl, rfl, rfl⟩
    exact ⟨[z, z], _, _, [], 0, ⟨a, b, z, z, m, rfl, rfl, rfl, rfl⟩, ⟨[], 0, _, [], 0,
      ⟨z, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, by simp⟩

/-- The shift of the bidegree when a curl is removed. -/
def curlShift (v : Bool) : ℤ × ℤ := if v then (-1, -3) else (1, 3)

/-- **A curl over a maximum.** -/
theorem moves_curl_peak (i : ℕ) (v : Bool) :
    Moves [.peak i, .cross i v] [.peak i] (curlShift v) := by
  intro w₁ w₂ m C hC
  obtain ⟨l, N₀, C₀, k, R, h0, hcode, hcut⟩ := hC.cut
  rw [show [Piece.peak i, Piece.cross i v] =
    [Piece.peak 0, Piece.cross 0 v].map (Piece.shift i) from rfl] at h0
  obtain ⟨A, l', k', hA, rfl, rfl, hloc⟩ := h0.exists_local
  obtain ⟨x, c, d, rfl, rfl, rfl⟩ := reads_curl_peak.1 hloc
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
    have h := congrArg Multiset.card hcode
    simp [PermCube.code] at h
    exact ⟨m - 1, by omega⟩
  obtain ⟨κ, hκ, hE⟩ := exists_erasing₁ (q := quadOf i.bodd v x x c d) (R := R)
    (by rw [hcode]; simp)
  let E : Erasing C n := ⟨κ.succAbove, Fin.succAbove_right_injective, fun _ => !v⟩
  have hcases : ∀ z, z = κ ∨ ∃ y, E.keep y = z := fun z => by
    rcases Fin.eq_self_or_eq_succAbove κ z with h | ⟨y, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, h.symm⟩
  have hkeep : ∀ y, E.keep y ≠ κ := fun y => Fin.succAbove_ne κ y
  have g := E.glued_cls hkeep
  rw [hκ, map_quadOf, show E.fixed κ = !v from rfl, glued_vertical] at g
  refine ⟨n, E.cube, hcut E.cube E.cls _ [E.cls c] 0 ?_ ?_ E.fixed_cube ?_ ?_ ?_, fun i' k' => ?_⟩
  · refine (show [Piece.peak i] = [Piece.peak 0].map (Piece.shift i) from rfl) ▸ ?_
    simp only [List.map_append]
    exact reads_of_local (by simpa using hA)
      (reads_singleton.2 (step_peak_zero.2 ⟨E.cls c, rfl, rfl, by simp [← g.1, g.2]⟩))
  · simpa using hE (!v) E rfl
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    refine List.mem_append_right _ (List.mem_singleton.2 ?_)
    rcases hy with rfl | rfl | rfl
    exacts [g.1, rfl, g.2.symm.trans g.1]
  · exact fun y => Or.inl (Quot.exists_rep y)
  · intro β L M D K hl hM
    rw [show [Piece.peak i] = [Piece.peak 0].map (Piece.shift i) from rfl] at hM
    obtain ⟨A', L', K', hA', rfl, rfl, hloc'⟩ := hM.exists_local
    obtain ⟨y, rfl, rfl, rfl⟩ := step_peak_zero.1 (reads_singleton.1 hloc')
    refine ⟨[y, y, y], _, reads_of_local hA' (reads_curl_peak.2 ⟨y, y, y, rfl, rfl, rfl⟩),
      fun φ _ hN => ?_⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hN
    obtain ⟨φ', hφ'⟩ := E.exists_lift hC.fixed φ fun z hz => by
      rcases hcases z with rfl | ⟨y', hy⟩
      · rw [hκ, map_quadOf, show E.fixed z = !v from rfl, glued_vertical]
        exact ⟨hN.1.trans hN.2.1.symm, hN.1.trans hN.2.2.symm⟩
      · exact absurd hy (hz y')
    exact ⟨φ', hφ', by simp [hφ', hN.2.1]⟩
  · obtain ⟨Z, hZ, hpq, hW⟩ : ∃ Z, Z ≠ x ∧ ((C.fst κ = x ∧ C.snd κ = Z) ∨
        (C.snd κ = x ∧ C.fst κ = Z)) ∧ (E.cls x = E.cls Z ∧ ∀ s, s κ = v → C.step s x = x) := by
      cases ho : i.bodd <;> cases v <;>
        simp only [quadOf, ho, cond_true, cond_false] at hκ <;>
          refine ⟨_, (ne_of_quad_self hκ).symm, (quad_cases hκ).imp (fun h => ⟨h.1, h.2.2.1⟩)
            (fun h => ⟨h.1, h.2.2.1⟩), by simp [g.1, ← g.2], fun s hs => by
              simp [(step_of_quad hκ s).1, hs]⟩
    have h := E.rank_eq_of_curl rfl hcases hkeep (W := {x}) (Z := Z) (Set.singleton_nonempty x) hZ
      (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hW.1)
      (fun s hs y hy => by
        rw [Set.mem_singleton_iff.1 hy]
        exact Set.mem_singleton_iff.2 (hW.2 s (hs.trans (Bool.not_not v))))
      (fun s _ y hy y' hy' => by
        rw [Set.mem_singleton_iff.1 hy, Set.mem_singleton_iff.1 hy'])
      hpq (fun y => ?_) i' k'
    · rw [h, show E.fixed κ = !v from rfl]
      cases v <;> simp [curlShift, sub_eq_add_neg]
    · rcases hpq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> subst h1 <;>
        exact ⟨fun h => hkeep y (Prod.mk.inj (C.mark_injective h)).1,
          fun h => hkeep y (Prod.mk.inj (C.mark_injective h)).1⟩

/-- **A curl under a minimum.** -/
theorem moves_curl_valley (i : ℕ) (v : Bool) :
    Moves [.cross i v, .valley i] [.valley i] (curlShift v) := by
  intro w₁ w₂ m C hC
  obtain ⟨l, N₀, C₀, k, R, h0, hcode, hcut⟩ := hC.cut
  rw [show [Piece.cross i v, Piece.valley i] =
    [Piece.cross 0 v, Piece.valley 0].map (Piece.shift i) from rfl] at h0
  obtain ⟨A, l', k', hA, rfl, rfl, hloc⟩ := h0.exists_local
  obtain ⟨a, b, z, rfl, rfl, rfl⟩ := reads_curl_valley.1 hloc
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
    have h := congrArg Multiset.card hcode
    simp [PermCube.code] at h
    exact ⟨m - 1, by omega⟩
  obtain ⟨κ, hκ, hE⟩ := exists_erasing₁ (q := quadOf i.bodd v a b z z) (R := R)
    (by rw [hcode]; simp)
  let E : Erasing C n := ⟨κ.succAbove, Fin.succAbove_right_injective, fun _ => !v⟩
  have hcases : ∀ y, y = κ ∨ ∃ y', E.keep y' = y := fun y => by
    rcases Fin.eq_self_or_eq_succAbove κ y with h | ⟨y', h⟩
    · exact Or.inl h
    · exact Or.inr ⟨y', h.symm⟩
  have hkeep : ∀ y, E.keep y ≠ κ := fun y => Fin.succAbove_ne κ y
  have g := E.glued_cls hkeep
  rw [hκ, map_quadOf, show E.fixed κ = !v from rfl, glued_vertical] at g
  refine ⟨n, E.cube, hcut E.cube E.cls _ [] 0 ?_ ?_ E.fixed_cube ?_ ?_ ?_, fun i' k' => ?_⟩
  · refine (show [Piece.valley i] = [Piece.valley 0].map (Piece.shift i) from rfl) ▸ ?_
    simp only [List.map_append]
    exact reads_of_local (by simpa using hA)
      (reads_singleton.2 (step_valley_zero.2 ⟨E.cls z, rfl, rfl, by simp [g.1, g.2]⟩))
  · simpa using hE (!v) E rfl
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hy
    subst hy
    simp [g.1]
  · exact fun y => Or.inl (Quot.exists_rep y)
  · intro β L M D K hl hM
    rw [show [Piece.valley i] = [Piece.valley 0].map (Piece.shift i) from rfl] at hM
    obtain ⟨A', L', K', hA', rfl, rfl, hloc'⟩ := hM.exists_local
    obtain ⟨y, rfl, rfl, rfl⟩ := step_valley_zero.1 (reads_singleton.1 hloc')
    refine ⟨[y, y], _, reads_of_local hA' (reads_curl_valley.2 ⟨y, y, y, rfl, rfl, rfl⟩),
      fun φ hL hN => ?_⟩
    rw [List.map_append, List.map_cons, List.map_cons] at hL
    obtain ⟨-, hab⟩ := List.append_inj hL (by simp [hA, hA'])
    simp only [List.cons.injEq] at hab
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, and_self] at hN
    obtain ⟨φ', hφ'⟩ := E.exists_lift hC.fixed φ fun y' hy' => by
      rcases hcases y' with rfl | ⟨y'', hy⟩
      · rw [hκ, map_quadOf, show E.fixed y' = !v from rfl, glued_vertical]
        exact ⟨hab.1.trans hN.symm, hab.2.1.trans hN.symm⟩
      · exact absurd hy (hy' y'')
    exact ⟨φ', hφ', rfl⟩
  · obtain ⟨Z, hZ, hpq, hW⟩ : ∃ Z, Z ≠ z ∧ ((C.snd κ = z ∧ C.fst κ = Z) ∨
        (C.fst κ = z ∧ C.snd κ = Z)) ∧ (E.cls z = E.cls Z ∧ ∀ s, s κ = v → C.step s z = z) := by
      cases ho : i.bodd <;> cases v <;>
        simp only [quadOf, ho, cond_true, cond_false] at hκ <;>
          refine ⟨_, ne_of_quad_self hκ, (quad_cases hκ).imp (fun h => ⟨h.2.2.1, h.1⟩)
            (fun h => ⟨h.2.2.1, h.1⟩), by simp [g.1, g.2], fun s hs => by
              simp [(step_of_quad hκ s).2, hs]⟩
    have h := E.rank_eq_of_curl rfl hcases hkeep (W := {z}) (Z := Z) (Set.singleton_nonempty z) hZ
      (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hW.1)
      (fun s hs y hy => by
        rw [Set.mem_singleton_iff.1 hy]
        exact Set.mem_singleton_iff.2 (hW.2 s (hs.trans (Bool.not_not v))))
      (fun s _ y hy y' hy' => by
        rw [Set.mem_singleton_iff.1 hy, Set.mem_singleton_iff.1 hy'])
      (hpq.symm) (fun y => ?_) i' k'
    · rw [h, show E.fixed κ = !v from rfl]
      cases v <;> simp [curlShift, sub_eq_add_neg]
    · rcases hpq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> subst h1 <;>
        exact ⟨fun h => hkeep y (Prod.mk.inj (C.mark_injective h)).1,
          fun h => hkeep y (Prod.mk.inj (C.mark_injective h)).1⟩

/-- What a smoothing leaves of a crossing at a place: nothing, or a minimum and a maximum. -/
def smoothing (i : ℕ) (v b : Bool) : List Piece :=
  bif v ^^ b then [] else [.valley i, .peak i]

/-- **The two smoothings of a crossing** are drawn and bound the rank. -/
theorem exists_resolution {i : ℕ} {v : Bool} {w₁ w₂ : List Piece} {m : ℕ} {C : PermCube m}
    (hC : C.Draws (w₁ ++ [.cross i v] ++ w₂)) :
    ∃ (n : ℕ) (D : Bool → PermCube n), m = n + 1 ∧
      (∀ b, (D b).Draws (w₁ ++ smoothing i v b ++ w₂)) ∧
      ∀ i' k', C.rank i' k' ≤ (D false).rank (i' + 1) (k' + 1) +
        (D true).rank (i' - 1) (k' - 1) := by
  obtain ⟨l, N₀, C₀, k, R, h0, hcode, hcut⟩ := hC.cut
  rw [show [Piece.cross i v] = [Piece.cross 0 v].map (Piece.shift i) from rfl] at h0
  obtain ⟨A, l', k', hA, rfl, rfl, hloc⟩ := h0.exists_local
  obtain ⟨a, b₁, c, d, B, rfl, rfl, rfl, rfl⟩ := step_cross_zero.1 (reads_singleton.1 hloc)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
    have h := congrArg Multiset.card hcode
    simp [PermCube.code] at h
    exact ⟨m - 1, by omega⟩
  obtain ⟨κ, hκ, hE⟩ := exists_erasing₁ (q := quadOf i.bodd v a b₁ c d) (R := R)
    (by rw [hcode]; simp)
  let E : Bool → Erasing C n := fun b =>
    ⟨κ.succAbove, Fin.succAbove_right_injective, fun _ => b⟩
  refine ⟨n, fun b => (E b).cube, rfl, fun b => ?_, fun i' k' => ?_⟩
  · have hkeep : ∀ y, (E b).keep y ≠ κ := fun y => Fin.succAbove_ne κ y
    have hcases : ∀ y, y = κ ∨ ∃ y', (E b).keep y' = y := fun y => by
      rcases Fin.eq_self_or_eq_succAbove κ y with h | ⟨y', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨y', h.symm⟩
    have g := (E b).glued_cls hkeep
    rw [hκ, map_quadOf, show (E b).fixed κ = b from rfl] at g
    obtain hvb | hvb : b = (!v) ∨ b = v := by cases b <;> cases v <;> simp
    · subst hvb
      rw [glued_vertical] at g
      rw [show smoothing i v (!v) = [] by cases v <;> rfl]
      refine hcut _ (E (!v)).cls [] [] 0 ?_ ?_ (E (!v)).fixed_cube ?_ ?_ ?_
      · simp [g.1, g.2]
      · simpa using hE (!v) _ rfl
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp [g.1, g.2]
      · exact fun y => Or.inl (Quot.exists_rep y)
      · rintro β L M D K hl ⟨rfl, rfl, rfl⟩
        obtain ⟨A', a', b', B', hA', rfl⟩ := exists_eq_append_two hA hl
        refine ⟨[a', b'], _, reads_of_local (p := [.cross 0 v]) hA' (reads_singleton.2
          (step_cross_zero.2 ⟨a', b', a', b', B', rfl, rfl, rfl, rfl⟩)), fun φ hL hN => ?_⟩
        rw [List.map_append, List.map_cons, List.map_cons] at hL
        obtain ⟨-, hab⟩ := List.append_inj hL (by simp [hA, hA'])
        simp only [List.cons.injEq] at hab
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hN
        obtain ⟨φ', hφ'⟩ := (E (!v)).exists_lift hC.fixed φ fun y hy => by
          rcases hcases y with rfl | ⟨y', h⟩
          · rw [hκ, map_quadOf, show (E (!v)).fixed y = !v from rfl, glued_vertical]
            exact ⟨hab.1.trans hN.1.symm, hab.2.1.trans hN.2.symm⟩
          · exact absurd h (hy y')
        exact ⟨φ', hφ', rfl⟩
    · subst hvb
      rw [glued_horizontal] at g
      rw [show smoothing i b b = [Piece.valley 0, Piece.peak 0].map (Piece.shift i) by
        cases b <;> rfl]
      refine hcut _ (E b).cls _ [(E b).cls c] 0 ?_ ?_ (E b).fixed_cube ?_ ?_ ?_
      · simp only [List.map_append]
        refine reads_of_local (by simpa using hA) ⟨[], 0, B.map (E b).cls, [(E b).cls c], 0,
          step_valley_zero.2 ⟨(E b).cls a, rfl, rfl, by simp [g.1]⟩, reads_singleton.2
            (step_peak_zero.2 ⟨(E b).cls c, rfl, rfl, by simp [g.2]⟩), rfl, rfl⟩
      · simpa using hE b _ rfl
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp [g.2]
      · exact fun y => Or.inl (Quot.exists_rep y)
      · intro β L M D K hl hM
        obtain ⟨A', L', K', hA', rfl, rfl, hloc'⟩ := hM.exists_local
        obtain ⟨_, _, _, _, _, hv, hp, rfl, rfl⟩ := hloc'
        obtain ⟨x, rfl, rfl, rfl⟩ := step_valley_zero.1 hv
        obtain ⟨y, rfl, rfl, rfl⟩ := step_peak_zero.1 (reads_singleton.1 hp)
        refine ⟨[y, y], _, reads_of_local (p := [.cross 0 b]) hA' (reads_singleton.2
          (step_cross_zero.2 ⟨x, x, y, y, _, rfl, rfl, rfl, rfl⟩)), fun φ hL hN => ?_⟩
        rw [List.map_append, List.map_cons, List.map_cons] at hL
        obtain ⟨-, hab⟩ := List.append_inj hL (by simp [hA, hA'])
        simp only [List.cons.injEq] at hab
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hN
        obtain ⟨φ', hφ'⟩ := (E b).exists_lift hC.fixed φ fun z hz => by
          rcases hcases z with rfl | ⟨y', h⟩
          · rw [hκ, map_quadOf, show (E b).fixed z = b from rfl, glued_horizontal]
            exact ⟨hab.1.trans hab.2.1.symm, hN.1.trans hN.2.symm⟩
          · exact absurd h (hz y')
        exact ⟨φ', hφ', by simp [hφ', hN.1]⟩
  · refine (C.rank_le_resolve κ i' k').trans (le_of_eq ?_)
    rw [← rank_erasing_eq_resolve, ← rank_erasing_eq_resolve]

end PlatWord

end KhovanovB
