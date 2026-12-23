/-
The arcs of a link diagram code after one strand has been pushed across another.
-/
import Canon.Lemmas.Diagram.ArcPairCut
import Canon.Lemmas.Diagram.InsertCrossing

/-!
# The arcs after a second Reidemeister move

Let `e` pair the darts of a code with `n` crossings, and let `a` and `b` be two darts whose arcs run
along one face.  Pushing the strand through `a` across the strand through `b` inside this face adds
two crossings.  The arc from `a` to `e a` now passes the first new crossing and then the second, the
arc from `b` to `e b` passes the second and then the first.

## Main definitions

* `Published2.BigonMove.old`, `Published2.BigonMove.first`, `Published2.BigonMove.second`: the darts
  of the code with two more crossings.
* `Published2.BigonMove.arcs`: the arcs after the move.
* `Published2.BigonMove.directions`: the directions of the strands at the darts after the move.

## Main results

* `Published2.BigonMove.arcs_eq_insEdge`: the two crossings can be put in one after the other.
* `Published2.BigonMove.arcs_arcs`, `Published2.BigonMove.arcs_ne`: the new arcs pair the darts.
* `Published2.BigonMove.isPlanarPairing_arcs`: the new arcs are planar.
-/

open Diagram

namespace Published2.BigonMove

variable {n : ℕ}

/-- A dart of a code with `n` crossings, as a dart of the code with two more crossings. -/
def old (d : Fin n × ZMod 4) : Fin (n + 2) × ZMod 4 := (Fin.castAdd 2 d.1, d.2)

/-- The darts of the first new crossing. -/
def first (n : ℕ) (i : ZMod 4) : Fin (n + 2) × ZMod 4 := (Fin.natAdd n 0, i)

/-- The darts of the second new crossing. -/
def second (n : ℕ) (i : ZMod 4) : Fin (n + 2) × ZMod 4 := (Fin.natAdd n 1, i)

/-- The arcs `e` after the strand through the dart `a` has been pushed across the strand through the
dart `b`. Followed from `a`, the pushed strand enters the first new crossing at its dart `0`, leaves
it at `2`, enters the second new crossing at its dart `3`, leaves it at `1` and arrives at `e a`.
Followed from `b`, the other strand enters the second new crossing at its dart `0`, leaves it at
`2`, enters the first new crossing at its dart `3`, leaves it at `1` and arrives at `e b`. -/
def arcs (e : Fin n × ZMod 4 → Fin n × ZMod 4) (a b : Fin n × ZMod 4)
    (d : Fin (n + 2) × ZMod 4) : Fin (n + 2) × ZMod 4 :=
  Fin.addCases (motive := fun _ => Fin (n + 2) × ZMod 4)
    (fun c =>
      if (c, d.2) = a then first n 0
      else if (c, d.2) = e b then first n 1
      else if (c, d.2) = b then second n 0
      else if (c, d.2) = e a then second n 1
      else old (e (c, d.2)))
    (fun k =>
      if k = 0 then (![old a, old (e b), second n 3, second n 2] : Fin 4 → _) d.2
      else (![old b, old (e a), first n 3, first n 2] : Fin 4 → _) d.2)
    d.1

/-- The directions of the strands at the darts after the move, `true` where a strand leaves its
crossing: the old darts keep theirs, and the new pieces of the two strands continue the directions
at `a` and at `b`. -/
def directions (out : Fin n × ZMod 4 → Bool) (a b : Fin n × ZMod 4) (d : Fin (n + 2) × ZMod 4) :
    Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun c => out (c, d.2))
    (fun k =>
      if k = 0 then (![!out a, out b, out a, !out b] : Fin 4 → Bool) d.2
      else (![!out b, out a, out b, !out a] : Fin 4 → Bool) d.2)
    d.1

/-- The old darts are those of the code with one crossing added after the other. -/
theorem old_eq (d : Fin n × ZMod 4) : old d = liftDart (liftDart d) := rfl

/-- The first new crossing is the last one after one crossing has been added. -/
theorem first_eq (i : ZMod 4) : first n i = liftDart (Fin.last n, i) := rfl

/-- The second new crossing is the last one after two crossings have been added. -/
theorem second_eq (i : ZMod 4) : second n i = (Fin.last (n + 1), i) := rfl

/-- Every dart of the code with two more crossings is an old one or lies at a new crossing. -/
theorem exists_cases (d : Fin (n + 2) × ZMod 4) :
    (∃ d', d = old d') ∨ (∃ i, d = first n i) ∨ ∃ i, d = second n i := by
  rcases exists_liftDart_or_last d with ⟨d', rfl⟩ | ⟨i, rfl⟩
  · rcases exists_liftDart_or_last d' with ⟨d'', rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨d'', rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)

/-- Different darts of a code stay different in the code with two more crossings. -/
theorem old_injective : Function.Injective (old (n := n)) := fun _ _ h =>
  liftDart_injective (liftDart_injective h)

/-- The new arc at an old dart. -/
theorem arcs_old (e : Fin n × ZMod 4 → Fin n × ZMod 4) (a b d : Fin n × ZMod 4) :
    arcs e a b (old d) = if d = a then first n 0 else if d = e b then first n 1
      else if d = b then second n 0 else if d = e a then second n 1 else old (e d) := by
  unfold arcs old
  simp only [Fin.addCases_left]

/-- The new arcs at the first new crossing. -/
theorem arcs_first (e : Fin n × ZMod 4 → Fin n × ZMod 4) (a b : Fin n × ZMod 4) (i : ZMod 4) :
    arcs e a b (first n i) = (![old a, old (e b), second n 3, second n 2] : Fin 4 → _) i := by
  unfold arcs first
  simp only [Fin.addCases_right]
  rfl

/-- The new arcs at the second new crossing. -/
theorem arcs_second (e : Fin n × ZMod 4 → Fin n × ZMod 4) (a b : Fin n × ZMod 4) (i : ZMod 4) :
    arcs e a b (second n i) = (![old b, old (e a), first n 3, first n 2] : Fin 4 → _) i := by
  unfold arcs second
  simp only [Fin.addCases_right]
  rfl

/-- Old darts keep their directions. -/
theorem directions_old (out : Fin n × ZMod 4 → Bool) (a b d : Fin n × ZMod 4) :
    directions out a b (old d) = out d := by
  unfold directions old
  simp only [Fin.addCases_left]

/-- The directions at the first new crossing. -/
theorem directions_first (out : Fin n × ZMod 4 → Bool) (a b : Fin n × ZMod 4) (i : ZMod 4) :
    directions out a b (first n i) = (![!out a, out b, out a, !out b] : Fin 4 → Bool) i := by
  unfold directions first
  simp only [Fin.addCases_right]
  rfl

/-- The directions at the second new crossing. -/
theorem directions_second (out : Fin n × ZMod 4 → Bool) (a b : Fin n × ZMod 4) (i : ZMod 4) :
    directions out a b (second n i) = (![!out b, out a, out b, !out a] : Fin 4 → Bool) i := by
  unfold directions second
  simp only [Fin.addCases_right]
  rfl

/-- Strands go straight on at every crossing after the move. -/
theorem directions_opp {out : Fin n × ZMod 4 → Bool} (h : ∀ c i, out (c, i + 2) = !out (c, i))
    (a b : Fin n × ZMod 4) (c : Fin (n + 2)) (i : ZMod 4) :
    directions out a b (c, i + 2) = !directions out a b (c, i) := by
  have k : ∀ (x y : Bool) (i : ZMod 4), (![!x, y, x, !y] : Fin 4 → Bool) (i + 2 : ZMod 4) =
      !(![!x, y, x, !y] : Fin 4 → Bool) i := by decide
  induction c using Fin.addCases with
  | left c =>
    exact (directions_old out a b (c, i + 2)).trans
      ((h c i).trans (congrArg _ (directions_old out a b (c, i)).symm))
  | right j =>
    fin_cases j
    · exact (directions_first out a b (i + 2)).trans
        ((k _ _ i).trans (congrArg _ (directions_first out a b i).symm))
    · exact (directions_second out a b (i + 2)).trans
        ((k _ _ i).trans (congrArg _ (directions_second out a b i).symm))

variable {e : Fin n × ZMod 4 → Fin n × ZMod 4} {a b : Fin n × ZMod 4}

/-- Every new arc leaves one of its two ends and arrives at the other. -/
theorem directions_arcs {out : Fin n × ZMod 4 → Bool} (h : ∀ d, out (e d) = !out d)
    (d : Fin (n + 2) × ZMod 4) : directions out a b (arcs e a b d) = !directions out a b d := by
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases exists_cases d with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [arcs_old, directions_old]
    split_ifs with h1 h2 h3 h4
    · rw [directions_first, h1]
      rfl
    · rw [directions_first, h2, h, Bool.not_not]
      rfl
    · rw [directions_second, h3]
      rfl
    · rw [directions_second, h4, h, Bool.not_not]
      rfl
    · rw [directions_old, h]
  · rw [arcs_first, directions_first]
    rcases hi i with rfl | rfl | rfl | rfl
    · exact (directions_old out a b a).trans (Bool.not_not _).symm
    · exact (directions_old out a b (e b)).trans (h b)
    · exact directions_second out a b 3
    · exact (directions_second out a b 2).trans (Bool.not_not _).symm
  · rw [arcs_second, directions_second]
    rcases hi i with rfl | rfl | rfl | rfl
    · exact (directions_old out a b b).trans (Bool.not_not _).symm
    · exact (directions_old out a b (e a)).trans (h a)
    · exact directions_first out a b 3
    · exact (directions_first out a b 2).trans (Bool.not_not _).symm

/-- The new arcs arise by putting a first crossing between the arcs of `a` and `b`, which exchanges
the strands, and a second crossing behind it, which exchanges them again. -/
theorem arcs_eq_insEdge (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (hab : a ≠ b)
    (hab' : a ≠ e b) :
    arcs e a b = insEdge (insEdge e a (e b)) (liftDart b) (liftDart (e a)) := by
  have hea : e a ≠ b := fun h => hab' (by rw [← h, he])
  have heab : e a ≠ e b := fun h => hab (by rw [← he a, h, he])
  obtain ⟨v0, v1, vx, vy, v3, v2, vd⟩ := insEdge_values he hne hab'
  rw [if_neg heab] at v3
  rw [he, if_neg hab.symm] at v2
  have vb : insEdge e a (e b) (liftDart b) = (Fin.last n, 2) := by
    rw [vd b hab.symm (hne b).symm, if_neg hab'.symm, if_pos rfl]
  have vea : insEdge e a (e b) (liftDart (e a)) = (Fin.last n, 3) := by
    rw [vd (e a) (hne a) heab, he, if_pos rfl]
  obtain ⟨w0, w1, wx, wy, w3, w2, wd⟩ := insEdge_values (insEdge_insEdge he a (e b))
    (insEdge_ne hne a (e b)) (x := liftDart b) (y := liftDart (e a))
    (fun h => hea (liftDart_injective h).symm)
  rw [vb, if_neg (last_ne_liftDart _ _)] at w3
  rw [vea, if_neg (last_ne_liftDart _ _)] at w2
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  funext d
  rcases exists_cases d with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [arcs_old, old_eq d]
    split_ifs with h1 h2 h3 h4
    · rw [h1, wd _ (fun h => hab (liftDart_injective h))
          (fun h => hne a (liftDart_injective h).symm), vx, if_neg (last_ne_liftDart _ _),
        if_neg (last_ne_liftDart _ _)]
      rfl
    · rw [h2, wd _ (fun h => hne b (liftDart_injective h))
          (fun h => heab (liftDart_injective h).symm),
        vy, if_neg (last_ne_liftDart _ _), if_neg (last_ne_liftDart _ _)]
      rfl
    · rw [h3, wx]
      rfl
    · rw [h4, wy]
      rfl
    · have k1 : e d ≠ a := fun h => h4 (by rw [← h, he])
      have k2 : e d ≠ e b := fun h => h3 (by rw [← he d, h, he])
      have k3 : e d ≠ b := fun h => h2 (by rw [← h, he])
      have k4 : e d ≠ e a := fun h => h1 (by rw [← he d, h, he])
      rw [wd _ (fun h => h3 (liftDart_injective h)) (fun h => h4 (liftDart_injective h)),
        vd d h1 h2, if_neg k1, if_neg k2, if_neg (fun h => k3 (liftDart_injective h)),
        if_neg (fun h => k4 (liftDart_injective h))]
      rfl
  · rw [arcs_first, first_eq, wd _ (last_ne_liftDart _ _) (last_ne_liftDart _ _)]
    rcases hi i with rfl | rfl | rfl | rfl
    · rw [v0, if_neg (fun h => hab (liftDart_injective h)),
        if_neg (fun h => hne a (liftDart_injective h).symm)]
      rfl
    · rw [v1, if_neg (fun h => hne b (liftDart_injective h)),
        if_neg (fun h => heab (liftDart_injective h).symm)]
      rfl
    · rw [v2, if_pos rfl]
      rfl
    · rw [v3, if_neg (fun h => hea (liftDart_injective h)), if_pos rfl]
      rfl
  · rw [arcs_second, second_eq]
    rcases hi i with rfl | rfl | rfl | rfl
    · rw [w0]
      rfl
    · rw [w1]
      rfl
    · rw [w2]
      rfl
    · rw [w3]
      rfl

/-- The new arcs pair the darts. -/
theorem arcs_arcs (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (hab : a ≠ b) (hab' : a ≠ e b)
    (d : Fin (n + 2) × ZMod 4) : arcs e a b (arcs e a b d) = d := by
  rw [arcs_eq_insEdge he hne hab hab']
  exact insEdge_insEdge (insEdge_insEdge he a (e b)) _ _ d

/-- No new arc joins a dart to itself. -/
theorem arcs_ne (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d) (hab : a ≠ b) (hab' : a ≠ e b)
    (d : Fin (n + 2) × ZMod 4) : arcs e a b d ≠ d := by
  rw [arcs_eq_insEdge he hne hab hab']
  exact insEdge_ne (insEdge_ne hne a (e b)) _ _ d

/-- Two darts whose arcs run along one face, each with the face on its right, are not the two ends
of one arc: an arc has different faces on its two sides. -/
theorem ne_edge_of_sameCycle (D : PD) {a b : D.Dart} (hface : D.nextCorner.SameCycle a b) :
    a ≠ D.edge b :=
  fun h => D.not_sameCycle_nextCorner_edge b (h ▸ hface.symm)

/-- The arcs of a diagram after a strand has been pushed across another one inside a face are
planar. -/
theorem isPlanarPairing_arcs (D : PD) {a b : D.Dart} (hab : a ≠ b)
    (hface : D.nextCorner.SameCycle a b) : IsPlanarPairing (arcs D.edge a b) := by
  have hab' := ne_edge_of_sameCycle D hface
  have hea : D.edge a ≠ b := fun h => hab' (by rw [← h, D.edge_edge])
  have h1 : IsPlanarPairing (insEdge D.edge a (D.edge b)) := by
    refine isPlanarPairing_insEdge D.edge_edge D.edge_ne hab' fun z₀ hz hc => ?_
    obtain ⟨g, h1, h2⟩ := D.isPlanar.exists_flow_potential z₀ hz hc
    refine ⟨g, h1, h2, ?_⟩
    rw [D.edge_edge]
    exact CombinatorialMapB.eq_of_sameCycle (θ := D.nextCorner) (o := g) h1 hface
  rw [arcs_eq_insEdge D.edge_edge D.edge_ne hab hab']
  refine isPlanarPairing_insEdge (insEdge_insEdge D.edge_edge a (D.edge b))
    (insEdge_ne D.edge_ne a (D.edge b)) (fun h => hea (liftDart_injective h).symm)
    fun z₀ hz hc => ?_
  obtain ⟨g, h2, h3⟩ := exists_flow_potential _ (insEdge_insEdge D.edge_edge a (D.edge b))
    (insEdge_ne D.edge_ne a (D.edge b)) ((isPlanarPairing_iff _).1 h1) z₀ hz hc
  refine ⟨g, h2, h3, ?_⟩
  obtain ⟨-, -, -, -, -, -, vd⟩ := insEdge_values D.edge_edge D.edge_ne hab'
  have vb : insEdge D.edge a (D.edge b) (liftDart b) = (Fin.last _, 2) := by
    rw [vd b hab.symm (D.edge_ne b).symm, if_neg hab'.symm, if_pos rfl]
  have vea : insEdge D.edge a (D.edge b) (liftDart (D.edge a)) = (Fin.last _, 3) := by
    rw [vd (D.edge a) (D.edge_ne a) (fun h => hab (by rw [← D.edge_edge a, h, D.edge_edge])),
      D.edge_edge, if_pos rfl]
  have h4 := h2 (liftDart b)
  rw [vb] at h4
  rw [vea]
  exact h4.symm

end Published2.BigonMove
