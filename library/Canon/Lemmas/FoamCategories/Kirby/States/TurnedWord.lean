/-
Crossingless words turned around nested cups and caps.
-/
import Canon.Lemmas.FoamCategories.Kirby.States.SideWord

/-!
# Words turned around a cabled cup or cap

A crossingless word on one leg of nested cups is its half turn on the other leg, and so for
nested caps.  So a word without circle on one leg closes none with the cups, and a turnback at a
place counted along the component is again one on the other leg.

## Main definitions

* `FoamCat.turnPiece`, `FoamCat.turnWord`: the half turn.

## Main results

* `FoamCat.nestedCups_turnWord`, `FoamCat.turnWord_nestedCaps`: around cups and around caps.
* `FoamCat.movesToCups_nestedCups`, `FoamCat.movesToCaps_nestedCaps`: no circle with them.
* `FoamCat.turnWord_slotWord`: turnbacks.
* `FoamCat.WordMove.turn`: moves turn.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

/-- A piece on `n` strands, turned by a half turn. -/
def turnPiece (n : ℕ) : PlanarPiece → PlanarPiece
  | .cup i => .cap (n - i)
  | .cap i => .cup (n - 2 - i)
  | .cross i o => .cross (n - 2 - i) o

/-- A word from `n` strands, turned by a half turn. -/
def turnWord : ℕ → List PlanarPiece → List PlanarPiece
  | _, [] => []
  | n, p :: w => turnWord (p.after n) w ++ [turnPiece n p]

variable {n : ℕ} {p : PlanarPiece} {w : List PlanarPiece}

theorem fits_turnPiece (hf : p.place + p.ins ≤ n) :
    (turnPiece n p).place + (turnPiece n p).ins ≤ p.after n ∧
      (turnPiece n p).after (p.after n) = n ∧ (turnPiece n p).crossings = p.crossings := by
  rcases p with i | i | ⟨i, o⟩ <;>
    simp only [turnPiece, place, ins, PlanarPiece.after] at hf ⊢ <;>
    exact ⟨by omega, by first | trivial | omega, rfl⟩

theorem turnWord_append : ∀ (n : ℕ) (v w : List PlanarPiece),
    turnWord n (v ++ w) = turnWord (wordAfter n v) w ++ turnWord n v
  | _, [], w => by simp [turnWord, wordAfter]
  | n, p :: v, w => by
    simp [turnWord, wordAfter, turnWord_append (p.after n) v w]

theorem fits_turnWord : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w →
    Fits (wordAfter n w) (turnWord n w) ∧
      wordAfter (wordAfter n w) (turnWord n w) = n ∧
      wordCrossings (turnWord n w) = wordCrossings w
  | _, [], _ => ⟨trivial, rfl, rfl⟩
  | n, p :: w, h => by
    obtain ⟨f, f', fc⟩ := fits_turnWord h.2
    obtain ⟨g, g', gc⟩ := fits_turnPiece h.1
    simp only [turnWord, wordAfter, fits_append, wordAfter_append, f', wordCrossings_append, fc,
      wordCrossings_cons, wordCrossings_nil, gc]
    exact ⟨⟨f, g, trivial⟩, g', by omega⟩

/-- Turning twice changes nothing. -/
theorem turnWord_turnWord : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w →
    turnWord (wordAfter n w) (turnWord n w) = w
  | _, [], _ => rfl
  | n, p :: w, h => by
    obtain ⟨-, f', -⟩ := fits_turnWord h.2
    simp only [turnWord, wordAfter, turnWord_append, f', turnWord_turnWord h.2]
    have hp : turnPiece (p.after n) (turnPiece n p) = p := by
      have hf := h.1
      rcases p with i | i | ⟨i, o⟩ <;>
        simp only [turnPiece, place, ins, PlanarPiece.after] at hf ⊢ <;> congr 1 <;> omega
    simp [hp]

theorem turnWord_of_caps : ∀ {n : ℕ} {w : List PlanarPiece},
    (∀ p ∈ w, ∃ i, p = PlanarPiece.cap i) → ∀ p ∈ turnWord n w, ∃ i, p = PlanarPiece.cup i
  | _, [], _ => by simp [turnWord]
  | n, q :: w, h => by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact turnWord_of_caps (fun p hp => h p (List.mem_cons_of_mem _ hp)) p hp
    · obtain rfl := List.mem_singleton.1 hp
      obtain ⟨i, rfl⟩ := h q List.mem_cons_self
      exact ⟨_, rfl⟩

theorem turnWord_of_cups : ∀ {n : ℕ} {w : List PlanarPiece},
    (∀ p ∈ w, ∃ i, p = PlanarPiece.cup i) → ∀ p ∈ turnWord n w, ∃ i, p = PlanarPiece.cap i
  | _, [], _ => by simp [turnWord]
  | n, q :: w, h => by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact turnWord_of_cups (fun p hp => h p (List.mem_cons_of_mem _ hp)) p hp
    · obtain rfl := List.mem_singleton.1 hp
      obtain ⟨i, rfl⟩ := h q List.mem_cons_self
      exact ⟨_, rfl⟩

/-- The moves keep the room. -/
theorem WordMove.fits_iff {w' : List PlanarPiece} (h : WordMove n w w') :
    Fits n w ↔ Fits n w' := by
  induction h with
  | exchange p q h =>
    rcases p with i | i | ⟨i, o⟩ <;> rcases q with j | j | ⟨j, o'⟩ <;>
      simp only [Fits, PlanarPiece.after, PlanarPiece.move, place, ins, outs, and_true] at h ⊢ <;>
      omega
  | pairCap => simp only [Fits, PlanarPiece.after, place, ins, and_true]; omega
  | pairCup => simp only [Fits, PlanarPiece.after, place, ins, and_true]; omega
  | zigzag => simp only [Fits, PlanarPiece.after, place, ins, and_true, iff_true]; omega
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cons p hp _ ih => exact and_congr_right fun _ => ih
  | append v e ih => rw [fits_append, fits_append, ih, e.wordAfter_eq]

/-- **Moves turn.** -/
theorem WordMove.turn {w' : List PlanarPiece} (h : WordMove n w w') (hf : Fits n w) :
    WordMove (wordAfter n w) (turnWord n w) (turnWord n w') := by
  induction h with
  | @exchange n p q h =>
    have e := WordMove.exchange
      (n := wordAfter n [p, q.move (p.place + p.outs)])
      (turnPiece (p.after n) (q.move (p.place + p.outs)))
      (turnPiece (q.place + p.ins + p.place) p) (by
        rcases p with i | i | ⟨i, o⟩ <;> rcases q with j | j | ⟨j, o'⟩ <;>
          simp only [turnPiece, wordAfter, PlanarPiece.after, PlanarPiece.move, place, ins, outs]
            at h ⊢ <;> omega)
    convert e using 1 <;>
      rcases p with i | i | ⟨i, o⟩ <;> rcases q with j | j | ⟨j, o'⟩ <;>
      simp only [turnWord, turnPiece, PlanarPiece.after, PlanarPiece.move, place, ins, outs,
        List.nil_append, List.singleton_append, List.cons.injEq, and_true, true_and,
        Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h ⊢ <;> omega
  | @pairCap n i j o hij hi hj =>
    have e := WordMove.pairCup (n := n - 2) (i := n - 2 - i) (j := n - 2 - j) o (by omega)
      (by omega) (by omega)
    simpa [turnWord, turnPiece, wordAfter, PlanarPiece.after] using e
  | @pairCup n i j o hij hi hj =>
    have e := WordMove.pairCap (n := n + 2) (i := n - i) (j := n - j) o (by omega)
      (by omega) (by omega)
    simpa [turnWord, turnPiece, wordAfter, PlanarPiece.after] using e
  | @zigzag n i j hij hi hj =>
    have e := WordMove.zigzag (n := n) (i := n - j) (j := n - i) (by omega) (by omega) (by omega)
    simpa [turnWord, turnPiece, wordAfter, PlanarPiece.after] using e
  | refl => exact .refl _ _
  | @symm n u v e ih =>
    rw [← e.symm.wordAfter_eq] at *
    exact (ih (e.fits_iff.2 hf)).symm
  | @trans n a b c e e' ih ih' =>
    have g := ih' (e.fits_iff.1 hf)
    rw [e.wordAfter_eq] at g
    exact (ih hf).trans g
  | @cons n p a b hp _ ih => exact (ih hf.2).append _
  | @append n a b x e ih =>
    obtain ⟨fa, fx⟩ := fits_append.1 hf
    obtain ⟨g, g', -⟩ := fits_turnWord fx
    rw [turnWord_append, turnWord_append, e.wordAfter_eq, wordAfter_append]
    refine WordMove.append_left g ?_
    rw [g']
    exact ih fa

theorem nestedCups_turnPiece (hc : p.crossings = 0) (hf : p.place + p.ins ≤ n) :
    WordMove 0 (nestedCups n ++ [p])
      (nestedCups (p.after n) ++ [(turnPiece n p).move (p.after n)]) := by
  rcases p with i | i | ⟨i, o⟩
  · simp only [place, ins] at hf
    have h := nestedCups_cup_left (n := n) (a := i) hf
    rw [show 2 * n + 2 - i = n + 2 + (n - i) by omega] at h
    exact h
  · simp only [place, ins] at hf
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h := nestedCups_cup_right (n := m) (a := i) (by omega)
    rw [show 2 * m - i = m + (m - i) by omega] at h
    simpa [turnPiece, PlanarPiece.after] using h.symm
  · simp [PlanarPiece.crossings] at hc

/-- **A word on the left legs of nested cups is its turn on the right legs.** -/
theorem nestedCups_turnWord : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w → wordCrossings w = 0 →
    WordMove 0 (nestedCups n ++ w)
      (nestedCups (wordAfter n w) ++ (turnWord n w).map (PlanarPiece.move (wordAfter n w)))
  | n, [], _, _ => by simpa [turnWord, wordAfter] using WordMove.refl _ _
  | n, p :: w, h, hc => by
    simp only [wordCrossings_cons, Nat.add_eq_zero_iff] at hc
    obtain ⟨hp, hw⟩ := h
    obtain ⟨g, -, -⟩ := fits_turnPiece hp
    obtain ⟨f, f'⟩ := fits_nestedCups (p.after n)
    simp only [wordAfter, turnWord, List.map_append, List.map_cons, List.map_nil]
    have h₁ := (nestedCups_turnPiece hc.1 hp).append w
    have h₂ := WordMove.interchange (v := [turnPiece n p]) hw
      (show Fits (p.after n) _ from ⟨g, trivial⟩)
    simp only [List.map_cons, List.map_nil] at h₂
    have h₃ : WordMove 0
        (nestedCups (p.after n) ++ ([(turnPiece n p).move (p.after n)] ++ w))
        (nestedCups (p.after n) ++
          (w ++ [(turnPiece n p).move (wordAfter (p.after n) w)])) := by
      refine WordMove.append_left f ?_
      rw [f', Nat.two_mul]
      exact h₂.symm
    have h₄ := (nestedCups_turnWord hw hc.2).append
      [(turnPiece n p).move (wordAfter (p.after n) w)]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₃ h₄ ⊢
    exact h₁.trans (h₃.trans h₄)

theorem turnPiece_nestedCaps (hc : p.crossings = 0) (hf : p.place + p.ins ≤ n) :
    WordMove (n + p.after n) (p :: nestedCaps (p.after n))
      ((turnPiece n p).move n :: nestedCaps n) := by
  rcases p with i | i | ⟨i, o⟩
  · simp only [place, ins] at hf
    have h := cap_nestedCaps_right (n := n) (a := i) hf
    rw [show 2 * n - i = n + (n - i) by omega] at h
    rw [show n + PlanarPiece.after (.cup i) n = 2 * n + 2 by simp [PlanarPiece.after]; omega]
    exact h.symm
  · simp only [place, ins] at hf
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h := cap_nestedCaps_left (n := m) (a := i) (by omega)
    rw [show 2 * m + 2 - i = m + 2 + (m - i) by omega] at h
    rw [show m + 2 + PlanarPiece.after (.cap i) (m + 2) = 2 * m + 2 by
      simp [PlanarPiece.after]; omega]
    simpa [turnPiece, PlanarPiece.after] using h
  · simp [PlanarPiece.crossings] at hc

/-- **A word on the left legs of nested caps is its turn on the right legs.** -/
theorem turnWord_nestedCaps : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w → wordCrossings w = 0 →
    WordMove (n + wordAfter n w) (w ++ nestedCaps (wordAfter n w))
      ((turnWord n w).map (PlanarPiece.move n) ++ nestedCaps n)
  | n, [], _, _ => by simpa [turnWord, wordAfter] using WordMove.refl _ _
  | n, p :: w, h, hc => by
    simp only [wordCrossings_cons, Nat.add_eq_zero_iff] at hc
    obtain ⟨hp, hw⟩ := h
    obtain ⟨f, f', -⟩ := fits_turnWord hw
    set m := wordAfter (p.after n) w
    simp only [wordAfter, turnWord, List.map_append, List.map_cons, List.map_nil, List.cons_append]
    have hp' : (p.place + p.ins ≤ n + m) := by omega
    have h₁ : WordMove (n + m) (p :: (w ++ nestedCaps m))
        (p :: ((turnWord (p.after n) w).map (PlanarPiece.move (p.after n)) ++
          nestedCaps (p.after n))) := by
      refine WordMove.cons p hp' ?_
      rw [after_pad hp]
      exact turnWord_nestedCaps hw hc.2
    have h₂ := (WordMove.piece_interchange hp f).append (nestedCaps (p.after n))
    have h₃ : WordMove (n + m)
        ((turnWord (p.after n) w).map (PlanarPiece.move n) ++ (p :: nestedCaps (p.after n)))
        ((turnWord (p.after n) w).map (PlanarPiece.move n) ++
          ((turnPiece n p).move n :: nestedCaps n)) := by
      refine WordMove.append_left (f.move n) ?_
      rw [f.wordAfter_move, f']
      exact turnPiece_nestedCaps hc.1 hp
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.trans h₃)

/-- **A word without circle on one leg closes none with nested cups.** -/
theorem movesToCups_nestedCups (h : IsCapsCups n w) : MovesToCups 0 (nestedCups n ++ w) := by
  obtain ⟨hc, u, v, hu, hv, hf, he⟩ := h
  obtain ⟨fu, fv⟩ := fits_append.1 hf
  obtain ⟨ft, ft', -⟩ := fits_turnWord fu
  obtain ⟨f, f'⟩ := fits_nestedCups n
  obtain ⟨g, g'⟩ := fits_nestedCups (wordAfter n u)
  have hg : wordAfter 0 (nestedCups (wordAfter n u) ++
      (turnWord n u).map (PlanarPiece.move (wordAfter n u))) = wordAfter n u + n := by
    rw [wordAfter_append, g', Nat.two_mul, ft.wordAfter_move, ft']
  refine ⟨by rw [wordCrossings_append, hc, wordCrossings_of_cups (forall_cup_nestedCups n)],
    nestedCups (wordAfter n u) ++ (turnWord n u).map (PlanarPiece.move (wordAfter n u)) ++ v,
    fun p hp => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      exacts [forall_cup_nestedCups _ p hp, forall_cup_map_move (turnWord_of_caps hu) _ p hp]
    · exact hv p hp
  · rw [fits_append, fits_append, hg, g', Nat.two_mul]
    exact ⟨⟨g, ft.move _⟩, fv.pad n⟩
  · refine (WordMove.append_left f ?_).trans ((WordMove.of_eq (List.append_assoc _ _ _).symm).trans
      ((nestedCups_turnWord fu (wordCrossings_of_caps hu)).append v))
    rw [f', Nat.two_mul]
    exact he.pad n

/-- **A word without circle on one leg closes none with nested caps.** -/
theorem movesToCaps_nestedCaps (h : IsCapsCups n w) :
    MovesToCaps (n + wordAfter n w) (w ++ nestedCaps (wordAfter n w)) := by
  obtain ⟨hc, u, v, hu, hv, hf, he⟩ := h
  obtain ⟨fu, fv⟩ := fits_append.1 hf
  obtain ⟨ft, ft', -⟩ := fits_turnWord fv
  have e : wordAfter (wordAfter n u) v = wordAfter n w := by
    rw [← wordAfter_append, he.wordAfter_eq]
  obtain ⟨g, -⟩ := fits_nestedCaps (wordAfter n u)
  refine ⟨by rw [wordCrossings_append, hc, wordCrossings_of_caps (forall_cap_nestedCaps _)],
    u ++ ((turnWord (wordAfter n u) v).map (PlanarPiece.move (wordAfter n u)) ++
      nestedCaps (wordAfter n u)), fun p hp => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact hu p hp
    · rcases List.mem_append.1 hp with hp | hp
      exacts [forall_cap_map_move (turnWord_of_cups hv) _ p hp, forall_cap_nestedCaps _ p hp]
  · rw [fits_append, fits_append, fu.wordAfter_pad, ← e, ft.wordAfter_move, ft', ← Nat.two_mul]
    exact ⟨fu.pad _, ft.move _, g⟩
  · refine (he.pad _).append _ |>.trans ?_
    rw [List.append_assoc]
    refine WordMove.append_left (fu.pad _) ?_
    rw [fu.wordAfter_pad, ← e]
    exact turnWord_nestedCaps fv (wordCrossings_of_cups hv)

variable {r a A B : ℕ}

/-- **Turned turnbacks are turnbacks at the same place along the component.** -/
theorem turnWord_slotWord {x x' : TangleStrand r} (hx : x'.2 = !x.2) (h : IsTurnback a A B) :
    turnWord A (slotWord a x A B) = slotWord a x' B A := by
  rcases h with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp [slotWord, turnback, turnWord]
  · obtain ⟨h₁, h₂⟩ := turnbackPlace_opposite (x := x) hx h
    obtain ⟨h₃, -⟩ := turnbackPlace_le h x
    simp [slotWord, turnback, turnWord, turnPiece, h₂, show A ≠ A + 2 + 2 by omega]
  · obtain ⟨h₁, h₂⟩ := turnbackPlace_opposite (x := x) hx h
    obtain ⟨h₃, h₄⟩ := turnbackPlace_le h x
    simp [slotWord, turnback, turnWord, turnPiece, h₁, h₄, show B ≠ B + 2 + 2 by omega]

end FoamCat
