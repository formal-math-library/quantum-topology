/-
Moving the base point of a component of a sliced link diagram along the component.
-/
import Canon.Lemmas.Diagram.SlicedCycle
import Canon.Lemmas.Diagram.SlicedOrbit
import Canon.Lemmas.Hennings.ClosureBracket
import Canon.Lemmas.Hennings.Entrances

/-!
# Moving a base point along its component

In a sliced link diagram the walk around a component may be started at any of its entrances:
the walk from an entrance `g'` on the walk from `g` is the walk from `g` cut at `g'`, with the
two parts in the other order.  When `g` and `g'` are lower ends, the passages through the
crossings change places in the same way, the half-turns of the part now read last being raised
by twice the Whitney degree, and all half-turns being recounted from the new entrance; the
Whitney degree does not change.  Under the laws `S² x = G x G⁻¹` and `λ (x y) = λ (S² y x)` the
value of `λ` at the product of the beads of the component is the same from both entrances.

## Main results

* `Diagram.Sliced.orbit_rotate`: the walk around a closed component from another entrance.
* `Diagram.Sliced.IsEnd.exists_passages_of_mem_orbit`: the passages and the Whitney degree from
  another lower end of the component.
* `Diagram.Sliced.IsEnd.cross_mem_orbit_cross`: the component followed backwards.
* `Hennings.closureBracket.IsBasePoints.move`: base points stay base points when one of them is
  moved along its component.
* `Hennings.closureBracket.IsBasePoints.exists_code_of_mem_orbit`: the lists read by
  `Hennings.closureBracket.sum` from the two base points.
* `Hennings.apply_rotate`: the trace law for a product of beads cut at another place.
-/

namespace Diagram

namespace Sliced

/-! ### Passages along a strand -/

/-- Starting the count of the half-turns `c` higher raises the half-turns of all passages by
`c`. -/
theorem passagesAux_add (w : List (List Elementary)) (l : List (ℕ × Bool × ℕ)) (r c : ℤ) :
    passagesAux w l (r + c) = (passagesAux w l r).map fun q => (q.1, q.2.1, q.2.2 + c) := by
  induction l generalizing r with
  | nil => simp [passagesAux]
  | cons g l ih =>
    rcases h : pieceAt w g with _ | ⟨p, e, a⟩
    · simp only [passagesAux, h]
      rw [add_right_comm, ih]
    · cases e <;> simp only [passagesAux, h, List.map_cons] <;>
        first
        | rw [ih]
        | (rw [add_right_comm, ih])

/-! ### The side of an end and the turning of the tangent -/

/-- The strand through an end of a row leaves the piece of that end on the side given by the
kind of the piece. -/
theorem simpleThrough_fst_of_simplePiece {s : List Elementary} {x : Bool × ℕ} {p a : ℕ}
    {e : Elementary} (h : simplePiece s x = some (p, e, a)) :
    (simpleThrough s x).1 = (e.through (x.1, a)).1 ∧ a < e.ends x.1 := by
  induction s generalizing x p with
  | nil => simp [simplePiece] at h
  | cons e' s ih =>
    by_cases hx : x.2 < e'.ends x.1
    · simp only [simplePiece, hx, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      refine ⟨?_, hx⟩
      simp only [simpleThrough, hx, if_true]
    · simp only [simplePiece, hx, if_false, Option.map_eq_some_iff] at h
      obtain ⟨⟨p', e'', a'⟩, hq, hq'⟩ := h
      simp only [Prod.mk.injEq] at hq'
      obtain ⟨-, rfl, rfl⟩ := hq'
      simp only [simpleThrough, hx, if_false]
      exact ih hq

/-- `1` for an upper end, at which a strand enters its piece downwards, and `0` for a lower
end. -/
def sideInt (g : ℕ × Bool × ℕ) : ℤ := if g.2.1 then 1 else 0

/-- A strand that leaves a piece at its top enters the next piece at the bottom, and the other
way round. -/
theorem next_snd_fst (w : List (List Elementary)) (g : ℕ × Bool × ℕ) :
    (next w g).2.1 = !(exit w g).2.1 := by
  unfold next cross
  split_ifs with h <;> simp [h]

/-- The bend of a piece is twice its contribution to the rotation number, corrected by the
directions (upwards or downwards) in which the strand enters the piece and the next one. -/
theorem bend_eq (w : List (List Elementary)) (g : ℕ × Bool × ℕ) (h : (pieceAt w g).isSome) :
    bend w g = 2 * turn w g + sideInt (next w g) - sideInt g := by
  obtain ⟨⟨p, e, a⟩, hp⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨h1, h2⟩ := simpleThrough_fst_of_simplePiece hp
  have hn : (next w g).2.1 = !(e.through (g.2.1, a)).1 := by
    rw [next_snd_fst]
    exact congrArg _ h1
  rcases g with ⟨j, b, c⟩
  cases e <;> cases b <;>
    simp only [Elementary.ends, Elementary.through, Bool.not_true, Bool.not_false,
      Nat.not_lt_zero] at h2 hn ⊢ <;>
    simp only [bend, turn, hp, sideInt, hn] <;>
    first
    | rfl
    | (obtain rfl | rfl : a = 0 ∨ a = 1 := by omega) <;> simp

/-! ### The orbit of an entrance -/

/-- A non-empty orbit starts at its entrance. -/
theorem head?_orbitAux (w : List (List Elementary)) (g₀ : ℕ × Bool × ℕ) (n : ℕ)
    (g : ℕ × Bool × ℕ) : (orbitAux w g₀ (n + 1) g).head? = some g := rfl

/-- Along an orbit every end is followed by the next one: the images of its ends under `next`
are its ends from the second one on, followed by the image of the last one. -/
theorem map_next_orbitAux (w : List (List Elementary)) (g₀ : ℕ × Bool × ℕ) (n : ℕ)
    (g : ℕ × Bool × ℕ) :
    (orbitAux w g₀ n g).map (next w) =
      (orbitAux w g₀ n g).tail ++ ((orbitAux w g₀ n g).getLast?.map (next w)).toList := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [orbitAux_succ]
    split_ifs with hc
    · rfl
    · rcases n with _ | n
      · rfl
      · rw [List.map_cons, ih (next w g), List.tail_cons, orbitAux_succ w g₀ n (next w g),
          List.getLast?_cons_cons, List.tail_cons, List.cons_append]

/-- Moving the entrance of a closed orbit to the next end: the orbit followed from there, up
to the old entrance, and then the old entrance. -/
theorem orbitAux_succ_of_next (w : List (List Elementary)) {g y : ℕ × Bool × ℕ}
    (hy : next w g = y) (n : ℕ) (x : ℕ × Bool × ℕ)
    (hout : ∀ z ∈ orbitAux w g n x, isOuter w (exit w z) = false)
    (hne : ∀ z ∈ orbitAux w g n x, next w z ≠ y)
    (hlast : (orbitAux w g n x).getLast?.map (next w) = some g) :
    orbitAux w y (n + 1) x = orbitAux w g n x ++ [g] := by
  induction n generalizing x with
  | zero => simp [orbitAux] at hlast
  | succ n ih =>
    have hx : x ∈ orbitAux w g (n + 1) x := by rw [orbitAux_succ]; exact List.mem_cons_self
    have h1 := hout x hx
    have h2 := hne x hx
    rw [orbitAux_succ w y, orbitAux_succ w g] at *
    simp only [h1, Bool.false_or, decide_eq_true_eq, h2, if_false] at *
    split_ifs at hout hne hlast ⊢ with hc
    · rw [hc, orbitAux_succ, hy]
      simp
    · have hl : orbitAux w g n (next w x) ≠ [] := by
        intro h0
        rw [h0] at hlast
        simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
        exact hc hlast
      obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hl
      rw [hal, List.getLast?_cons_cons, ← hal] at hlast
      rw [ih (next w x) (fun z hz => hout z (List.mem_cons_of_mem _ hz))
        (fun z hz => hne z (List.mem_cons_of_mem _ hz)) hlast]
      rfl

/-- The orbit of an entrance is empty or starts with that entrance. -/
theorem head?_orbit (w : List (List Elementary)) (g : ℕ × Bool × ℕ) (h : orbit w g ≠ []) :
    (orbit w g).head? = some g := by
  unfold orbit at h ⊢
  rcases hn : numEnds w with _ | n
  · rw [hn] at h; exact absurd rfl h
  · rfl

/-- The walk around a closed component from its second entrance: the same cycle, with the
first entrance at the end. -/
theorem orbit_of_next (w : List (List Elementary)) {g y : ℕ × Bool × ℕ}
    {rest : List (ℕ × Bool × ℕ)} (h : orbit w g = g :: y :: rest) (hnd : (orbit w g).Nodup)
    (hout : ∀ z ∈ orbit w g, isOuter w (exit w z) = false)
    (hlast : (orbit w g).getLast?.map (next w) = some g) :
    next w g = y ∧ orbit w y = y :: rest ++ [g] := by
  rw [h] at hnd hout hlast
  have hgy : g ≠ y := by
    intro e
    rw [e] at hnd
    simp at hnd
  unfold orbit at h ⊢
  rcases hn : numEnds w with _ | n
  · rw [hn] at h; exact absurd h (by simp [orbitAux])
  · rw [hn, orbitAux_succ] at h
    split_ifs at h with hc
    · simp at h
    · have ht : orbitAux w g n (next w g) = y :: rest := (List.cons.inj h).2
      have hy : next w g = y := by
        rcases n with _ | n
        · simp [orbitAux] at ht
        · have := head?_orbitAux w g n (next w g)
          rw [ht] at this
          exact (Option.some.inj this).symm
      refine ⟨hy, ?_⟩
      rw [hy] at ht
      rw [List.getLast?_cons_cons] at hlast
      have hm := map_next_orbitAux w g n y
      rw [ht, hlast] at hm
      have hout' : ∀ z ∈ orbitAux w g n y, isOuter w (exit w z) = false := by
        rw [ht]
        exact fun z hz => hout z (List.mem_cons_of_mem _ hz)
      have hne' : ∀ z ∈ orbitAux w g n y, next w z ≠ y := by
        rw [ht]
        intro z hz e
        have hmem : next w z ∈ (y :: rest).map (next w) := List.mem_map_of_mem hz
        rw [hm, e] at hmem
        simp only [List.tail_cons, Option.toList_some, List.mem_append, List.mem_singleton]
          at hmem
        rcases hmem with hmem | hmem
        · exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hmem
        · exact hgy hmem.symm
      have hlast' : (orbitAux w g n y).getLast?.map (next w) = some g := by
        rw [ht]
        exact hlast
      rw [orbitAux_succ_of_next w hy n y hout' hne' hlast', ht]

/-- The orbit of a closed component followed from another of its ends is the same cycle,
started there. -/
theorem orbit_rotate (w : List (List Elementary)) (l₁ : List (ℕ × Bool × ℕ)) :
    ∀ (l₂ : List (ℕ × Bool × ℕ)) (g g' : ℕ × Bool × ℕ), orbit w g = l₁ ++ g' :: l₂ →
      (orbit w g).Nodup → (∀ z ∈ orbit w g, isOuter w (exit w z) = false) →
      (orbit w g).getLast?.map (next w) = some g → orbit w g' = g' :: l₂ ++ l₁ := by
  induction l₁ with
  | nil =>
    intro l₂ g g' h _ _ _
    rw [List.nil_append] at h
    have := head?_orbit w g (by rw [h]; simp)
    rw [h] at this
    simp only [List.head?_cons, Option.some.injEq] at this
    subst this
    rw [List.append_nil]
    exact h
  | cons a l₁ ih =>
    intro l₂ g g' h hnd hout hlast
    have ha := head?_orbit w g (by rw [h]; simp)
    rw [h] at ha
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at ha
    subst ha
    obtain ⟨y, rest, hyr⟩ : ∃ y rest, l₁ ++ g' :: l₂ = y :: rest :=
      List.exists_cons_of_ne_nil (by simp)
    have h' : orbit w a = a :: y :: rest := by rw [h, List.cons_append, hyr]
    obtain ⟨hy, ho⟩ := orbit_of_next w h' hnd hout hlast
    have e : y :: rest ++ [a] = l₁ ++ g' :: (l₂ ++ [a]) := by
      rw [← hyr]; simp
    have hperm : (orbit w y).Perm (orbit w a) := by
      rw [ho, h']
      exact (List.perm_append_singleton a (y :: rest))
    rw [e] at ho
    have := ih (l₂ ++ [a]) y g' ho (hperm.nodup_iff.mpr hnd)
      (fun z hz => hout z (hperm.mem_iff.mp hz)) (by
        rw [ho, ← e, List.getLast?_concat, Option.map_some, hy])
    rw [this]
    simp

/-! ### Moving the entrance along a closed component -/

/-- The total bend along a stretch of a strand: twice the rotation count, corrected by the
directions at its two ends. -/
theorem sum_bend_eq (w : List (List Elementary)) (x y : ℕ × Bool × ℕ)
    (l : List (ℕ × Bool × ℕ)) (hm : (x :: l).map (next w) = l ++ [y])
    (hv : ∀ z ∈ x :: l, (pieceAt w z).isSome) :
    ((x :: l).map (bend w)).sum = 2 * ((x :: l).map (turn w)).sum + sideInt y - sideInt x := by
  have h1 : (x :: l).map (bend w) =
      (x :: l).map fun z => 2 * turn w z + sideInt (next w z) - sideInt z :=
    List.map_congr_left fun z hz => bend_eq w z (hv z hz)
  have aux : ∀ l' : List (ℕ × Bool × ℕ),
      (l'.map fun z => 2 * turn w z + sideInt (next w z) - sideInt z).sum =
        2 * (l'.map (turn w)).sum + ((l'.map (next w)).map sideInt).sum -
          (l'.map sideInt).sum := by
    intro l'
    induction l' with
    | nil => simp
    | cons a l' ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [h1, aux, hm, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- The passages and the rotation number of a closed component followed from another of its
lower ends `g'`: the passages before `g'` move to the end, with the half-turns recounted. -/
theorem exists_passages_of_mem_orbit (w : List (List Elementary)) {g g' : ℕ × Bool × ℕ}
    (hg : g.2.1 = false) (hg' : g'.2.1 = false) (hmem : g' ∈ orbit w g)
    (hnd : (orbit w g).Nodup) (hout : ∀ z ∈ orbit w g, isOuter w (exit w z) = false)
    (hlast : (orbit w g).getLast?.map (next w) = some g)
    (hv : ∀ z ∈ orbit w g, (pieceAt w z).isSome) :
    ∃ (P Q : List (ℕ × Bool × ℤ)) (a : ℤ),
      passages w g = P ++ Q.map (fun q => (q.1, q.2.1, q.2.2 + 2 * a)) ∧
      passages w g' =
        Q ++ P.map (fun q => (q.1, q.2.1, q.2.2 + 2 * (whitneyDegree w g - a))) ∧
      whitneyDegree w g' = whitneyDegree w g ∧ (orbit w g').Perm (orbit w g) := by
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem hmem
  have hrot := orbit_rotate w l₁ l₂ g g' h hnd hout hlast
  have hW : whitneyDegree w g = (l₁.map (turn w)).sum + ((g' :: l₂).map (turn w)).sum := by
    rw [whitneyDegree, h, List.map_append, List.sum_append]
  have hW' : whitneyDegree w g' = whitneyDegree w g := by
    rw [hW, whitneyDegree, hrot, List.map_append, List.sum_append, add_comm]
  have hperm : (orbit w g').Perm (orbit w g) := by
    rw [hrot, h]
    exact List.perm_append_comm
  -- the successors along the two stretches
  have hmap := map_next_orbitAux w g (numEnds w) g
  change (orbit w g).map (next w) = (orbit w g).tail ++ ((orbit w g).getLast?.map (next w)).toList
    at hmap
  rw [hlast, Option.toList_some] at hmap
  have key : (l₁ = [] ∨ ∃ x l, l₁ = x :: l ∧ x = g ∧ (x :: l).map (next w) = l ++ [g']) ∧
      (g' :: l₂).map (next w) = l₂ ++ [g] := by
    rcases l₁ with _ | ⟨x, l⟩
    · rw [h, List.nil_append, List.tail_cons] at hmap
      exact ⟨Or.inl rfl, hmap⟩
    · have hx := head?_orbit w g (by rw [h]; simp)
      rw [h] at hx hmap
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hx
      rw [List.map_append, List.cons_append, List.tail_cons,
        show l ++ g' :: l₂ ++ [g] = (l ++ [g']) ++ (l₂ ++ [g]) by simp] at hmap
      obtain ⟨e1, e2⟩ := List.append_inj hmap (by simp)
      exact ⟨Or.inr ⟨x, l, rfl, hx, e1⟩, e2⟩
  obtain ⟨key1, key2⟩ := key
  have hv₂ : ∀ z ∈ g' :: l₂, (pieceAt w z).isSome := fun z hz =>
    hv z (by rw [h]; exact List.mem_append_right _ hz)
  have hβ₂ : ((g' :: l₂).map (bend w)).sum = 2 * ((g' :: l₂).map (turn w)).sum := by
    rw [sum_bend_eq w g' g l₂ key2 hv₂]
    simp [sideInt, hg, hg']
  have hβ₁ : (l₁.map (bend w)).sum = 2 * (l₁.map (turn w)).sum := by
    rcases key1 with rfl | ⟨x, l, rfl, rfl, hm⟩
    · simp
    · rw [sum_bend_eq w x g' l hm fun z hz => hv z (by rw [h]; exact List.mem_append_left _ hz)]
      simp [sideInt, hg, hg']
  refine ⟨passagesAux w l₁ 0, passagesAux w (g' :: l₂) 0, (l₁.map (turn w)).sum, ?_, ?_, hW',
    hperm⟩
  · rw [passages, h, passagesAux_append, zero_add, hβ₁, ← passagesAux_add, zero_add]
  · rw [passages, hrot, passagesAux_append, zero_add, hβ₂, ← passagesAux_add, zero_add, hW]
    congr 3
    ring

/-! ### Walks in a sliced link diagram -/

/-- A piece of the word has an end at every end of a piece. -/
theorem IsEnd.pieceAt_isSome {w : List (List Elementary)} {z : ℕ × Bool × ℕ} (hz : IsEnd w z) :
    (pieceAt w z).isSome := by
  have key : ∀ (s : List Elementary) (x : Bool × ℕ), x.2 < simpleEnds s x.1 →
      (simplePiece s x).isSome := by
    intro s
    induction s with
    | nil => intro x hx; simp [simpleEnds] at hx
    | cons e s ih =>
      intro x hx
      rw [simpleEnds_cons] at hx
      by_cases h : x.2 < e.ends x.1
      · simp [simplePiece, h]
      · have := ih (x.1, x.2 - e.ends x.1) (by simp only; omega)
        simp [simplePiece, h, this]
  exact key _ _ hz

/-- Every entrance on the walk from `g` is reached from `g` by following the strand. -/
theorem exists_iterate_of_mem_orbit {w : List (List Elementary)} {g x : ℕ × Bool × ℕ}
    (hx : x ∈ orbit w g) : ∃ i, x = (Sliced.next w)^[i] g := by
  obtain ⟨m, -, -, heq, -, -⟩ := exists_orbitAux_eq_iterate w g (numEnds w) g
  have horb : orbit w g = List.iterate (Sliced.next w) g m := heq
  rw [horb] at hx
  obtain ⟨i, -, hi⟩ := List.mem_iterate.1 hx
  exact ⟨i, hi⟩

/-- In a sliced link diagram the walk from an end of a piece is closed under following the
strand. -/
theorem IsEnd.next_mem_orbit {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) {x : ℕ × Bool × ℕ} (hx : x ∈ orbit w g) :
    Sliced.next w x ∈ orbit w g := by
  obtain ⟨-, -, -, hlast, hmem⟩ := hg.orbit_closed hw
  have hmap := map_next_orbitAux w g (numEnds w) g
  change (orbit w g).map (Sliced.next w) =
    (orbit w g).tail ++ ((orbit w g).getLast?.map (Sliced.next w)).toList at hmap
  rw [hlast, Option.toList_some] at hmap
  have h1 : Sliced.next w x ∈ (orbit w g).map (Sliced.next w) := List.mem_map_of_mem hx
  rw [hmap, List.mem_append, List.mem_singleton] at h1
  rcases h1 with h1 | h1
  · exact List.mem_of_mem_tail h1
  · rw [h1]
    exact hmem

/-- In a sliced link diagram the walk from an end of a piece contains all the entrances reached
from it by following the strand. -/
theorem IsEnd.iterate_next_mem_orbit {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) (i : ℕ) : (Sliced.next w)^[i] g ∈ orbit w g := by
  induction i with
  | zero => exact (hg.orbit_closed hw).2.2.2.2
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hg.next_mem_orbit hw ih

/-- In a sliced link diagram the walk from an entrance on the walk from `g` runs through the
same entrances as the walk from `g`. -/
theorem IsEnd.orbit_perm {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) {g' : ℕ × Bool × ℕ} (h : g' ∈ orbit w g) :
    (orbit w g').Perm (orbit w g) := by
  obtain ⟨hnd, -, hout, hlast, -⟩ := hg.orbit_closed hw
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h
  rw [orbit_rotate w l₁ l₂ g g' hl hnd hout hlast, hl]
  exact List.perm_append_comm

/-- In a sliced link diagram, if `g'` lies on the walk from `g`, then `g` lies on the walk
from `g'`. -/
theorem IsEnd.mem_orbit_symm {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) {g' : ℕ × Bool × ℕ} (h : g' ∈ orbit w g) :
    g ∈ orbit w g' :=
  (hg.orbit_perm hw h).mem_iff.2 (hg.orbit_closed hw).2.2.2.2

/-- The same strand followed backwards: after a step forwards, seen from the neighbouring row,
a step forwards leads to the start seen from the neighbouring row. -/
theorem IsEnd.next_cross_next {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {x : ℕ × Bool × ℕ} (hx : IsEnd w x) :
    Sliced.next w (Sliced.cross (Sliced.next w x)) = Sliced.cross x := by
  unfold Sliced.next
  rw [hx.exit.cross_cross hw, hx.exit_exit]

/-- In a sliced link diagram, if `g'` lies on the walk from `g`, then the walk from `g'` seen
from the neighbouring row, which follows the component backwards, passes `g` seen from the
neighbouring row. -/
theorem IsEnd.cross_mem_orbit_cross {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g : ℕ × Bool × ℕ} (hg : IsEnd w g) {g' : ℕ × Bool × ℕ} (h : g' ∈ orbit w g) :
    Sliced.cross g ∈ orbit w (Sliced.cross g') := by
  obtain ⟨i, rfl⟩ := exists_iterate_of_mem_orbit h
  have key : ∀ i, (Sliced.next w)^[i] (Sliced.cross ((Sliced.next w)^[i] g)) = Sliced.cross g := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        (hg.iterate_next hw i).next_cross_next hw, ih]
  rw [← key i]
  exact ((hg.iterate_next hw i).cross hw).iterate_next_mem_orbit hw i

/-- **Moving the entrance along a component of a sliced link diagram.**  Let `g` and `g'` be
lower ends of pieces, `g'` on the walk from `g`.  The passages of the walk from `g'` are those
of the walk from `g` cut in two parts that change places, the half-turns being recounted from
the new entrance; the rotation number is the same. -/
theorem IsEnd.exists_passages_of_mem_orbit {w : List (List Elementary)} (hw : IsSliced w 0 0)
    {g g' : ℕ × Bool × ℕ} (hg : IsEnd w g) (hgl : g.2.1 = false) (hgl' : g'.2.1 = false)
    (hmem : g' ∈ orbit w g) :
    ∃ (P Q : List (ℕ × Bool × ℤ)) (a : ℤ),
      passages w g = P ++ Q.map (fun q => (q.1, q.2.1, q.2.2 + 2 * a)) ∧
      passages w g' =
        Q ++ P.map (fun q => (q.1, q.2.1, q.2.2 + 2 * (whitneyDegree w g - a))) ∧
      whitneyDegree w g' = whitneyDegree w g := by
  obtain ⟨hnd, hend, hout, hlast, -⟩ := hg.orbit_closed hw
  obtain ⟨P, Q, a, h1, h2, h3, -⟩ :=
    Sliced.exists_passages_of_mem_orbit w hgl hgl' hmem hnd hout hlast
    fun z hz => (hend z hz).pieceAt_isSome
  exact ⟨P, Q, a, h1, h2, h3⟩

end Sliced

end Diagram

namespace Hennings

open Diagram Diagram.Sliced HopfAlgebra

/-! ### Base points moved along their components -/

/-- A base point moved to another lower end on the walk around its component: the entrances
are base points again. -/
theorem closureBracket.IsBasePoints.move {w : List (List Elementary)} {l₁ l₂ : List (ℕ × Bool × ℕ)}
    {g g' : ℕ × Bool × ℕ} (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂))
    (hgl' : g'.2.1 = false)
    (hmem : g' ∈ orbit w g) : closureBracket.IsBasePoints w (l₁ ++ g' :: l₂) := by
  obtain ⟨hw, hnd, hlow, hdis, hcount⟩ := h
  have hgmem : g ∈ l₁ ++ g :: l₂ := by simp
  have hend : ∀ x ∈ l₁ ++ g :: l₂, IsEnd w x := by
    intro x hx
    have := (hlow x hx).2
    unfold IsEnd
    rwa [(hlow x hx).1]
  have hg : IsEnd w g := hend g hgmem
  have hg' : IsEnd w g' := (hg.orbit_closed hw).2.1 g' hmem
  have hperm := hg.orbit_perm hw hmem
  have hnd' := List.nodup_cons.1 (List.nodup_middle.1 hnd)
  have hsub : ∀ x ∈ l₁ ++ l₂, x ∈ l₁ ++ g :: l₂ ∧ x ≠ g := by
    intro x hx
    refine ⟨?_, fun e => hnd'.1 (e ▸ hx)⟩
    rw [List.mem_append] at hx
    rw [List.mem_append, List.mem_cons]
    tauto
  have hnew : ∀ x, x ∈ l₁ ++ g' :: l₂ ↔ x = g' ∨ x ∈ l₁ ++ l₂ := by
    intro x
    rw [List.mem_append, List.mem_cons, List.mem_append]
    tauto
  have hnotin : g' ∉ l₁ ++ l₂ := fun hx =>
    (hdis g hgmem g' (hsub g' hx).1 (hsub g' hx).2.symm).1 hmem
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_middle, List.nodup_cons]
    exact ⟨hnotin, hnd'.2⟩
  · intro x hx
    rcases (hnew x).1 hx with rfl | hx
    · refine ⟨hgl', ?_⟩
      have := hg'
      unfold IsEnd at this
      rwa [hgl'] at this
    · exact hlow x (hsub x hx).1
  · intro x hx y hy hxy
    rcases (hnew x).1 hx with hx' | hx' <;> rcases (hnew y).1 hy with hy' | hy'
    · exact absurd (hx'.trans hy'.symm) hxy
    · rw [hx']
      have := hdis g hgmem y (hsub y hy').1 (hsub y hy').2.symm
      exact ⟨fun h => this.1 (hperm.mem_iff.1 h), fun h => this.2 (hperm.mem_iff.1 h)⟩
    · rw [hy']
      have hxe : IsEnd w x := hend x (hsub x hx').1
      have := hdis x (hsub x hx').1 g hgmem (hsub x hx').2
      exact ⟨fun h => this.1 ((hxe.orbit_perm hw h).mem_iff.1 (hg.mem_orbit_symm hw hmem)),
        fun h => this.2 ((hxe.orbit_perm hw h).mem_iff.1 (hg.cross_mem_orbit_cross hw hmem))⟩
    · exact hdis x (hsub x hx').1 y (hsub y hy').1 hxy
  · rw [← hcount]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hperm.length_eq]

/-- The filter of `Hennings.closureBracket.sum_eq_bracket`, which keeps the passages through
crossings with numbers below `m` and exchanges over and under, commutes with raising the
half-turns. -/
theorem filterMap_map_add (m : ℕ) (c : ℤ) (l : List (ℕ × Bool × ℤ)) :
    ((l.map fun q => (q.1, q.2.1, q.2.2 + c)).filterMap fun p : ℕ × Bool × ℤ =>
        if h : p.1 < m then some ((⟨p.1, h⟩ : Fin m), !p.2.1, p.2.2) else none) =
      (l.filterMap fun p : ℕ × Bool × ℤ =>
        if h : p.1 < m then some ((⟨p.1, h⟩ : Fin m), !p.2.1, p.2.2) else none).map
          fun q => (q.1, q.2.1, q.2.2 + c) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih]
    by_cases h : p.1 < m <;> simp [h]

/-- The passages that `Hennings.closureBracket.sum` reads along a component from two base points,
`g` and a lower end `g'` on the walk from `g`, as codes of Kauffman and Radford with over and under
exchanged (`Hennings.closureBracket.sum_eq_bracket`): two lists that change places, with the
half-turns recounted, and the same Whitney degree. -/
theorem closureBracket.IsBasePoints.exists_code_of_mem_orbit {w : List (List Elementary)}
    {l₁ l₂ : List (ℕ × Bool × ℕ)} {g g' : ℕ × Bool × ℕ}
    (h : closureBracket.IsBasePoints w (l₁ ++ g :: l₂))
    (hgl' : g'.2.1 = false) (hmem : g' ∈ orbit w g) (m : ℕ) :
    ∃ (P Q : List (Fin m × Bool × ℤ)) (a : ℤ),
      ((passages w g).filterMap fun p : ℕ × Bool × ℤ =>
          if h : p.1 < m then some ((⟨p.1, h⟩ : Fin m), !p.2.1, p.2.2) else none) =
        P ++ Q.map (fun q => (q.1, q.2.1, q.2.2 + 2 * a)) ∧
      ((passages w g').filterMap fun p : ℕ × Bool × ℤ =>
          if h : p.1 < m then some ((⟨p.1, h⟩ : Fin m), !p.2.1, p.2.2) else none) =
        Q ++ P.map (fun q => (q.1, q.2.1, q.2.2 + 2 * (whitneyDegree w g - a))) ∧
      whitneyDegree w g' = whitneyDegree w g := by
  obtain ⟨hw, -, hlow, -, -⟩ := h
  have hgmem : g ∈ l₁ ++ g :: l₂ := by simp
  have hg : IsEnd w g := by
    have := (hlow g hgmem).2
    unfold IsEnd
    rwa [(hlow g hgmem).1]
  obtain ⟨P, Q, a, h1, h2, h3⟩ :=
    hg.exists_passages_of_mem_orbit hw (hlow g hgmem).1 hgl' hmem
  refine ⟨P.filterMap fun p : ℕ × Bool × ℤ =>
      if h : p.1 < m then some ((⟨p.1, h⟩ : Fin m), !p.2.1, p.2.2) else none,
    Q.filterMap fun p : ℕ × Bool × ℤ =>
      if h : p.1 < m then some ((⟨p.1, h⟩ : Fin m), !p.2.1, p.2.2) else none, a, ?_, ?_, h3⟩
  · rw [h1, List.filterMap_append, filterMap_map_add]
  · rw [h2, List.filterMap_append, filterMap_map_add]

/-! ### The trace law along a component -/

section Laws

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] (G : Hˣ) (lam : H →ₗ[k] k)
  (hG : Hopf.IsPivotalElem k (G : H))
  (hT : ∀ x y : H, lam (x * y) = lam (antipode k (antipode k y) * x))

include hG hT in
/-- If `G` is a pivotal element and `λ (x y) = λ (S² y x)`, the powers of `G` pass from the
right to the left under `λ`. -/
theorem apply_mul_zpow (b : ℤ) (x : H) : lam (x * ↑(G ^ b)) = lam (↑(G ^ b) * x) := by
  rw [apply_mul_comm_conj G lam hG hT]
  congr 2
  rw [← Units.val_mul, ← Units.val_mul, mul_assoc, ← zpow_neg_one, ← zpow_add, ← zpow_one_add]
  congr 2
  ring

include hG hT in
/-- The product of the beads of a component cut at another place.  If `G` is a pivotal element
and `λ (x y) = λ (S² y x)`, the beads `x` met first may be met last, turned by the Whitney degree
`W`, the half-turns being recounted from the new base point, `a` full turns further. -/
theorem apply_rotate (W a : ℤ) (x y : H) :
    lam (↑(G ^ (1 - W)) * (↑(G ^ a) * y * ↑(G ^ (-a)) * x)) =
      lam (↑(G ^ (1 - W)) * (↑(G ^ (W - a)) * x * ↑(G ^ (-(W - a))) * y)) := by
  have e1 : (↑(G ^ (1 - W)) : H) * (↑(G ^ a) * y * ↑(G ^ (-a)) * x) =
      (↑(G ^ (1 - W + a)) * y * ↑(G ^ (-a))) * x := by
    rw [zpow_add, Units.val_mul]
    simp only [mul_assoc]
  have e2 : (↑G : H) * x * ↑G⁻¹ * (↑(G ^ (1 - W + a)) * y * ↑(G ^ (-a))) =
      (↑G * x * ↑(G ^ (a - W)) * y) * ↑(G ^ (-a)) := by
    have : ((G⁻¹ : Hˣ) : H) * ↑(G ^ (1 - W + a)) = ↑(G ^ (a - W)) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]
      congr 2
      ring
    calc (↑G : H) * x * ↑G⁻¹ * (↑(G ^ (1 - W + a)) * y * ↑(G ^ (-a)))
        = ↑G * x * (↑G⁻¹ * ↑(G ^ (1 - W + a))) * y * ↑(G ^ (-a)) := by simp only [mul_assoc]
      _ = (↑G * x * ↑(G ^ (a - W)) * y) * ↑(G ^ (-a)) := by rw [this]
  have e3 : (↑(G ^ (-a)) : H) * (↑G * x * ↑(G ^ (a - W)) * y) =
      ↑(G ^ (1 - W)) * (↑(G ^ (W - a)) * x * ↑(G ^ (-(W - a))) * y) := by
    have h1 : ((G ^ (-a) : Hˣ) : H) * ↑G = ↑(G ^ (1 - W)) * ↑(G ^ (W - a)) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add_one]
      congr 2
      ring
    have h2 : a - W = -(W - a) := by ring
    calc (↑(G ^ (-a)) : H) * (↑G * x * ↑(G ^ (a - W)) * y)
        = (↑(G ^ (-a)) * ↑G) * x * ↑(G ^ (a - W)) * y := by simp only [mul_assoc]
      _ = ↑(G ^ (1 - W)) * (↑(G ^ (W - a)) * x * ↑(G ^ (-(W - a))) * y) := by
          rw [h1, h2]
          simp only [mul_assoc]
  rw [e1, apply_mul_comm_conj G lam hG hT, e2, apply_mul_zpow G lam hG hT, e3]

end Laws

end Hennings
