import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus
import Canon.Lemmas.Links2.Proofs.PolygonFlips.Pentagon
import Canon.Lemmas.Links2.Proofs.PolygonFlips.Square
import Canon.Lemmas.SpineCalculus.PolygonFlips.Steps

/-!
# Homotopies of sequences of flips

The proofs on the one-loop invariant read a sequence of flips as the list of its sets of triangles,
and a homotopy as a chain of steps that replace a part of such a list. The official notions speak of
paths in the graph of triangulations and flips.

## Main statements

* `Published2.Links.PolygonFlips.homotopyStep_iff`: the steps of the proofs among the official
  moves.
* `Published2.Links.PolygonFlips.flipHomotopic_iff`: both have the same homotopies.
-/

open Finset SimpleGraph

namespace Published2.Links.PolygonFlips

open Published2.PolygonFlip
open SpineCalculus.PolygonFlips (Triangles)

variable {n : ℕ} {T T' X Y : PolygonTriangulation n} {p q : (flipGraph n).Walk T T'}

/-- A path of flips is determined by the sets of triangles on it. -/
theorem eq_of_map_support (h : p.support.map triangles = q.support.map triangles) : p = q :=
  Walk.ext_support (List.map_injective_iff.2 triangles_injective h)

/-- Two triangulations are joined by an edge if their sets of triangles differ by a flip. -/
theorem adj_of_isFlip (h : SpineCalculus.PolygonFlips.IsFlip (triangles X) (triangles Y)) :
    (flipGraph n).Adj X Y := by
  obtain ⟨Y', h, h'⟩ := isFlip_triangles_iff.1 h
  exact triangles_injective h' ▸ h

/-- A path of flips may be cut at any of its triangulations. -/
theorem exists_append {l r : List (Triangles (Fin (n + 3)))} {A : Triangles (Fin (n + 3))}
    (h : p.support.map triangles = l ++ A :: r) : ∃ X, ∃ (u : (flipGraph n).Walk T X)
      (v : (flipGraph n).Walk X T'), p = u.append v ∧ triangles X = A ∧
        u.support.map triangles = l ++ [A] ∧ v.support.map triangles = A :: r := by
  induction l generalizing T with
  | nil =>
    have h' := h
    rw [← Walk.cons_tail_support, List.map_cons, List.nil_append, List.cons.injEq] at h'
    exact ⟨T, .nil, p, rfl, h'.1, by simp [h'.1], h⟩
  | cons B l ih =>
    cases p with
    | nil => simp at h
    | cons hadj p =>
      rw [Walk.support_cons, List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨X, u, v, rfl, h1, h2, h3⟩ := ih h.2
      exact ⟨X, .cons hadj u, v, rfl, h1, by simp [h.1, h2], h3⟩

/-- A sequence of flips of sets of triangles that starts at a triangulation is a path of flips. -/
theorem exists_walk {l : List (Triangles (Fin (n + 3)))}
    (h : l.IsChain SpineCalculus.PolygonFlips.IsFlip) (h1 : l.head? = some (triangles T))
    (h2 : l.getLast? = some (triangles T')) :
    ∃ p : (flipGraph n).Walk T T', p.support.map triangles = l := by
  induction l generalizing T with
  | nil => simp at h1
  | cons A l ih =>
    obtain rfl : A = triangles T := by simpa using h1
    cases l with
    | nil =>
      obtain rfl : T = T' := triangles_injective (by simpa using h2)
      exact ⟨.nil, rfl⟩
    | cons B l =>
      rw [List.isChain_cons_cons] at h
      obtain ⟨X, -, rfl⟩ := isFlip_triangles_iff.1 h.1
      obtain ⟨p, hp⟩ := ih h.2 rfl (by rwa [List.getLast?_cons_cons] at h2)
      exact ⟨.cons (adj_of_isFlip h.1) p, by simp [hp]⟩

/-- The sets of triangles on a path of flips form a sequence of flips. -/
theorem isChain_support (p : (flipGraph n).Walk T T') :
    (p.support.map triangles).IsChain SpineCalculus.PolygonFlips.IsFlip ∧
      (p.support.map triangles).head? = some (triangles T) ∧
      (p.support.map triangles).getLast? = some (triangles T') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isChain_map]
    exact p.isChain_adj_support.imp fun _ _ h => isFlip_triangles_iff.2 ⟨_, h, rfl⟩
  · rw [← Walk.cons_tail_support]
    rfl
  · rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil p.support_ne_nil, p.getLast_support]
    rfl

/-- A path of flips from the first of two consecutive sets of triangles starts with this flip. -/
theorem exists_cons {A B : Triangles (Fin (n + 3))} {r : List (Triangles (Fin (n + 3)))}
    (h : p.support.map triangles = A :: B :: r) : ∃ X, ∃ (h : (flipGraph n).Adj T X)
      (v : (flipGraph n).Walk X T'), p = .cons h v ∧ triangles X = B ∧
        v.support.map triangles = B :: r := by
  cases p with
  | nil => simp at h
  | @cons _ X _ hadj p =>
    rw [Walk.support_cons, List.map_cons, List.cons.injEq] at h
    have h' := h.2
    rw [← Walk.cons_tail_support, List.map_cons, List.cons.injEq] at h'
    exact ⟨X, hadj, p, rfl, h'.1, h.2⟩

/-- The corners of a pentagon in the other order. -/
theorem isPentagon_neg {P : Fin 5 → PolygonTriangulation n} (h : IsPentagon P) :
    IsPentagon fun i => P (-i) := by
  obtain ⟨v, R, h⟩ := h
  refine ⟨fun i => v (-i), R, fun i => ?_⟩
  obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := (by decide : ∀ i : Fin 5, 2 * -i = -(2 * i) ∧
    -(2 * i) + 1 = -(2 * i + 4) ∧ -(2 * i) + 2 = -(2 * i + 3) ∧ -(2 * i) + 3 = -(2 * i + 2) ∧
    -(2 * i) + 4 = -(2 * i + 1)) i
  rw [h, e₀, e₁, e₂, e₃, e₄, pair_comm (v (-(2 * i + 4))) (v (-(2 * i + 3))),
    pair_comm (v (-(2 * i + 3))) (v (-(2 * i + 2))),
    pair_comm (v (-(2 * i + 2))) (v (-(2 * i + 1)))]
  ext t
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

/-- A step of the proofs is an official move, which keeps the number of flips, adds one flip or
removes a flip that is undone at once. -/
theorem isMove_of_homotopyStep (h : SpineCalculus.PolygonFlips.HomotopyStep
    (p.support.map triangles) (q.support.map triangles)) : IsMove p q ∧
      (q.length = p.length ∨ q.length = p.length + 1 ∨
      ∃ X Y, ∃ (u : (flipGraph n).Walk T X) (h : (flipGraph n).Adj X Y)
        (v : (flipGraph n).Walk X T'), p = u.append (.cons h (.cons h.symm v)) ∧
          q = u.append v) := by
  generalize hp : p.support.map triangles = l at h
  generalize hq : q.support.map triangles = l' at h
  cases h with
  | back l r h =>
    obtain ⟨X, u, p, rfl, rfl, hu, hp1⟩ := exists_append hp
    obtain ⟨X', u', q, rfl, hX', hu', hq1⟩ := exists_append hq
    obtain rfl := triangles_injective hX'
    obtain rfl := eq_of_map_support (hu.trans hu'.symm)
    obtain ⟨Y, k, p, rfl, rfl, hp2⟩ := exists_cons hp1
    obtain ⟨Z, k', p, rfl, hZ, hp3⟩ := exists_cons hp2
    obtain rfl := triangles_injective hZ
    obtain rfl := eq_of_map_support (hp3.trans hq1.symm)
    exact ⟨⟨_, _, u, .cons k (.cons k' .nil), .nil, p, rfl, rfl, .inl ⟨rfl, rfl⟩⟩,
      .inr (.inr ⟨_, Y, u, k, p, rfl, rfl⟩)⟩
  | square l r h =>
    obtain ⟨X, u, p, rfl, rfl, hu, hp1⟩ := exists_append hp
    obtain ⟨X', u', q, rfl, hX', hu', hq1⟩ := exists_append hq
    obtain rfl := triangles_injective hX'
    obtain rfl := eq_of_map_support (hu.trans hu'.symm)
    obtain ⟨Y, k, p, rfl, rfl, hp2⟩ := exists_cons hp1
    obtain ⟨Z, k', p, rfl, rfl, hp3⟩ := exists_cons hp2
    obtain ⟨Y', k₁, q, rfl, rfl, hq2⟩ := exists_cons hq1
    obtain ⟨Z', k₂, q, rfl, hZ', hq3⟩ := exists_cons hq2
    obtain rfl := triangles_injective hZ'
    obtain rfl := eq_of_map_support (hp3.trans hq3.symm)
    exact ⟨⟨_, _, u, .cons k (.cons k' .nil), .cons k₁ (.cons k₂ .nil), p, rfl, rfl,
      .inr (.inl ⟨_, _, _, _, isSquare_triangles_iff.1 h, rfl⟩)⟩, .inl (by simp)⟩
  | pentagon l r h =>
    obtain ⟨X, u, p, rfl, rfl, hu, hp1⟩ := exists_append hp
    obtain ⟨X', u', q, rfl, hX', hu', hq1⟩ := exists_append hq
    obtain rfl := triangles_injective hX'
    obtain rfl := eq_of_map_support (hu.trans hu'.symm)
    obtain ⟨Y, k, p, rfl, rfl, hp2⟩ := exists_cons hp1
    obtain ⟨Z, k', p, rfl, rfl, hp3⟩ := exists_cons hp2
    obtain ⟨Y', k₁, q, rfl, rfl, hq2⟩ := exists_cons hq1
    obtain ⟨Z', k₂, q, rfl, rfl, hq3⟩ := exists_cons hq2
    obtain ⟨V', k₃, q, rfl, hV', hq4⟩ := exists_cons hq3
    obtain rfl := triangles_injective hV'
    obtain rfl := eq_of_map_support (hp3.trans hq4.symm)
    exact ⟨⟨_, _, u, .cons k (.cons k' .nil), .cons k₁ (.cons k₂ (.cons k₃ .nil)), p, rfl, rfl,
      .inr (.inr ⟨_, isPentagon_neg (isPentagon_triangles_iff.1 h), rfl⟩)⟩,
      .inr (.inl (by simp; omega))⟩

/-- A path of two flips. -/
theorem exists_of_length_eq_two {a : (flipGraph n).Walk X Y} (h : a.length = 2) :
    ∃ Z, ∃ (k : (flipGraph n).Adj X Z) (k' : (flipGraph n).Adj Z Y),
      a = .cons k (.cons k' .nil) := by
  match a, h with
  | .cons k (.cons k' .nil), _ => exact ⟨_, k, k', rfl⟩

/-- A path of three flips. -/
theorem exists_of_length_eq_three {a : (flipGraph n).Walk X Y} (h : a.length = 3) :
    ∃ Z W, ∃ (k : (flipGraph n).Adj X Z) (k' : (flipGraph n).Adj Z W) (k'' : (flipGraph n).Adj W Y),
      a = .cons k (.cons k' (.cons k'' .nil)) := by
  match a, h with
  | .cons k (.cons k' (.cons k'' .nil)), _ => exact ⟨_, _, k, k', k'', rfl⟩

/-- An official move that keeps the number of flips or adds one. -/
theorem homotopyStep_of_isMove (h : IsMove p q)
    (h' : q.length = p.length ∨ q.length = p.length + 1) :
    SpineCalculus.PolygonFlips.HomotopyStep (p.support.map triangles)
      (q.support.map triangles) := by
  obtain ⟨X, Y, u, a, b, v, rfl, rfl, h⟩ := h
  simp only [Walk.length_append] at h'
  simp only [Walk.support_append_eq_support_dropLast_append u, List.map_append]
  obtain ⟨ha, hb⟩ | ⟨A, B, C, D, hs, h⟩ | ⟨P, hP, h⟩ := h
  · omega
  · have hl := congrArg List.length h
    simp only [Walk.length_support, Walk.length_append, Walk.length_reverse, List.length_cons,
      List.length_nil] at hl
    obtain ⟨Z, k, k', rfl⟩ := exists_of_length_eq_two (a := a) (by omega)
    obtain ⟨W, k₁, k₂, rfl⟩ := exists_of_length_eq_two (a := b) (by omega)
    simp only [Walk.reverse_cons, Walk.reverse_nil, Walk.cons_append, Walk.nil_append,
      Walk.support_cons, Walk.support_nil, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
    simp only [Walk.cons_append, Walk.nil_append, Walk.support_cons, List.map_cons]
    rw [← v.cons_tail_support]
    exact .square _ _ (isSquare_triangles_iff.2 hs)
  · have hl := congrArg List.length h
    simp only [Walk.length_support, Walk.length_append, Walk.length_reverse, List.length_cons,
      List.length_nil] at hl
    obtain ⟨Z, k, k', rfl⟩ := exists_of_length_eq_two (a := a) (by omega)
    obtain ⟨W, W', k₁, k₂, k₃, rfl⟩ := exists_of_length_eq_three (a := b) (by omega)
    simp only [Walk.reverse_cons, Walk.reverse_nil, Walk.cons_append, Walk.nil_append,
      Walk.support_cons, Walk.support_nil, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h
    simp only [Walk.cons_append, Walk.nil_append, Walk.support_cons, List.map_cons]
    rw [← v.cons_tail_support]
    refine .pentagon _ _ (isPentagon_triangles_iff.2 ?_)
    convert isPentagon_neg hP with i
    fin_cases i <;> rfl

/-- **Steps of homotopies.** The steps of the proofs, applied to the sets of triangles on two paths
of flips, are those official moves that keep the number of flips, add one flip or remove a flip that
is undone at once. An official move may also replace other parts of the boundary of a square or a
pentagon by the rest. -/
theorem homotopyStep_iff : SpineCalculus.PolygonFlips.HomotopyStep (p.support.map triangles)
    (q.support.map triangles) ↔ IsMove p q ∧ (q.length = p.length ∨ q.length = p.length + 1 ∨
      ∃ X Y, ∃ (u : (flipGraph n).Walk T X) (h : (flipGraph n).Adj X Y)
        (v : (flipGraph n).Walk X T'), p = u.append (.cons h (.cons h.symm v)) ∧
          q = u.append v) := by
  refine ⟨isMove_of_homotopyStep, ?_⟩
  rintro ⟨h, h' | h' | ⟨X, Y, u, k, v, rfl, rfl⟩⟩
  · exact homotopyStep_of_isMove h (.inl h')
  · exact homotopyStep_of_isMove h (.inr h')
  · rw [Walk.support_append_eq_support_dropLast_append, List.map_append,
      Walk.support_append_eq_support_dropLast_append, List.map_append, Walk.support_cons,
      Walk.support_cons, ← v.cons_tail_support]
    exact .back _ _ (isFlip_triangles_iff.2 ⟨_, k, rfl⟩)

/-- The boundary of a square or a pentagon may be removed by steps of the proofs. -/
theorem flipHomotopic_of_mem_boundaries {c : (flipGraph n).Walk T T} (hc : c ∈ boundaries T) :
    SpineCalculus.PolygonFlips.FlipHomotopic (c.support.map triangles) [triangles T] := by
  obtain ⟨A, B, C, D, h, hs⟩ | ⟨P, h, hs⟩ := hc
  · obtain rfl : A = T := by
      rw [← c.cons_tail_support, List.cons.injEq] at hs
      exact hs.1.symm
    rw [hs]
    have h' := isSquare_triangles_iff.2 h
    have h1 := h'.isFlip
    exact (SpineCalculus.PolygonFlips.FlipHomotopic.square h' _).trans
      (((SpineCalculus.PolygonFlips.FlipHomotopic.back h1.2.2 _).cons _).trans
        (SpineCalculus.PolygonFlips.FlipHomotopic.back h1.2.1 _))
  · obtain rfl : P 0 = T := by
      rw [← c.cons_tail_support, List.cons.injEq] at hs
      exact hs.1.symm
    rw [hs]
    have h' : SpineCalculus.PolygonFlips.IsPentagon (triangles (P 0)) (triangles (P 1))
        (triangles (P 2)) (triangles (P 4)) (triangles (P 3)) := by
      refine isPentagon_triangles_iff.2 ?_
      convert isPentagon_neg h with i
      fin_cases i <;> rfl
    have h1 := h'.isFlip
    exact (SpineCalculus.PolygonFlips.FlipHomotopic.pentagon h' _).trans
      (((SpineCalculus.PolygonFlips.FlipHomotopic.back h1.2.2.2 _).cons _ |>.cons _).trans
      (((SpineCalculus.PolygonFlips.FlipHomotopic.back h1.2.2.1 _).cons _).trans
        (SpineCalculus.PolygonFlips.FlipHomotopic.back h1.2.1 _)))

/-- The two paths of an official move are homotopic. -/
theorem homotopic_of_isMove (h : IsMove p q) : Homotopic p q := by
  obtain ⟨X, Y, u, a, b, v, rfl, rfl, h⟩ := h
  refine .append_left u (.append_right ?_ v)
  obtain ⟨ha, hb⟩ | h := h
  · obtain rfl := Walk.eq_of_length_eq_zero hb
    obtain rfl := (Walk.length_eq_zero_iff.1 hb).eq_nil
    obtain ⟨Z, k, k', rfl⟩ := exists_of_length_eq_two ha
    exact .step_back k
  · exact .of_append_reverse_nil (.of_mem h)

/-- Along a homotopy of the proofs, all sequences are paths of flips, and these are homotopic. -/
theorem exists_homotopic {l l' : List (Triangles (Fin (n + 3)))}
    (h : SpineCalculus.PolygonFlips.FlipHomotopic l l') :
    (∀ p : (flipGraph n).Walk T T', p.support.map triangles = l →
      ∃ q : (flipGraph n).Walk T T', q.support.map triangles = l' ∧ Homotopic p q) ∧
    ∀ q : (flipGraph n).Walk T T', q.support.map triangles = l' →
      ∃ p : (flipGraph n).Walk T T', p.support.map triangles = l ∧ Homotopic p q := by
  induction h with
  | rel l l' h =>
    obtain ⟨h1, h2, h3⟩ := h.isChain_iff
    constructor
    · rintro p rfl
      obtain ⟨k1, k2, k3⟩ := isChain_support p
      obtain ⟨q, rfl⟩ := exists_walk (h1.1 k1) (h2 ▸ k2) (h3 ▸ k3)
      exact ⟨q, rfl, homotopic_of_isMove (isMove_of_homotopyStep h).1⟩
    · rintro q rfl
      obtain ⟨k1, k2, k3⟩ := isChain_support q
      obtain ⟨p, rfl⟩ := exists_walk (h1.2 k1) (h2 ▸ k2) (h3 ▸ k3)
      exact ⟨p, rfl, homotopic_of_isMove (isMove_of_homotopyStep h).1⟩
  | refl l => exact ⟨fun p hp => ⟨p, hp, .refl p⟩, fun p hp => ⟨p, hp, .refl p⟩⟩
  | symm l l' _ ih =>
    exact ⟨fun p hp => (ih.2 p hp).imp fun q hq => ⟨hq.1, hq.2.symm⟩,
      fun p hp => (ih.1 p hp).imp fun q hq => ⟨hq.1, hq.2.symm⟩⟩
  | trans l l' l'' _ _ ih ih' =>
    constructor
    · intro p hp
      obtain ⟨q, hq, h⟩ := ih.1 p hp
      obtain ⟨r, hr, h'⟩ := ih'.1 q hq
      exact ⟨r, hr, h.trans h'⟩
    · intro r hr
      obtain ⟨q, hq, h⟩ := ih'.2 r hr
      obtain ⟨p, hp, h'⟩ := ih.2 q hq
      exact ⟨p, hp, h'.trans h⟩

/-- **Homotopy of sequences of flips.** Two paths of flips are homotopic in the official sense if
and only if the sequences of their sets of triangles are homotopic in the sense of the proofs. -/
theorem flipHomotopic_iff : SpineCalculus.PolygonFlips.FlipHomotopic (p.support.map triangles)
    (q.support.map triangles) ↔ Homotopic p q := by
  constructor
  · intro h
    obtain ⟨q', hq, h⟩ := (exists_homotopic h).1 p rfl
    exact eq_of_map_support hq ▸ h
  · intro h
    induction h with
    | refl p => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | backtrack u k v =>
      rw [Walk.support_append_eq_support_dropLast_append, List.map_append,
        Walk.support_append_eq_support_dropLast_append, List.map_append, Walk.support_cons,
        Walk.support_cons, ← v.cons_tail_support]
      exact (SpineCalculus.PolygonFlips.FlipHomotopic.back
        (isFlip_triangles_iff.2 ⟨_, k, rfl⟩) _).append_left _
    | @cell X _ u c hc v =>
      have e : v.support.map triangles = [triangles X] ++ v.support.tail.map triangles := by
        rw [← v.cons_tail_support]
        rfl
      rw [Walk.support_append_eq_support_dropLast_append u v, List.map_append, e,
        Walk.support_append_eq_support_dropLast_append u, Walk.support_append c v, List.map_append,
        List.map_append]
      exact ((flipHomotopic_of_mem_boundaries hc).append_right _).append_left _

end Published2.Links.PolygonFlips
