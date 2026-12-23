/-
The places of a planar word on the circles of the states of its code.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.WordReading
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# The places on a circle of a state

A planar word without ends is read as a code.  Runs join the places on one edge of the code, as the
crossings have an even number of corners on every run.  So the strands of a smoothing of all
crossings join the places on one circle of the state, and no others.

## Main results

* `FoamCat.WordReading.eqvGen_run`: places on one edge or free circle.
* `FoamCat.WordReading.eqvGen_strand`, `FoamCat.WordReading.markedCircle_eq_of_isStrand`: places on
  one circle of a state.
-/

open Canon (LinkDiagram)
open Canon.LinkHomology (MarkedPoint markedCircle)
open Finset

namespace FoamCat

/-- A turn pairs the strands that it does not let through. -/
theorem sum_turn_eq_zero {f g : ℕ → ZMod 2} {i m : ℕ} (hi : i ≤ m) (h : f i = f (i + 1))
    (hg : ∀ x < m, g x = f (if x < i then x else x + 2)) :
    ∑ x ∈ range (m + 2), f x + ∑ x ∈ range m, g x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show i + r + 2 = i + 2 + r by omega, sum_range_add _ (i + 2) r, sum_range_add _ i r,
    sum_range_succ, sum_range_succ, sum_congr rfl fun x hx => (hg x (by simp at hx; omega)).trans
      (congrArg f (if_pos (mem_range.1 hx))),
    sum_congr rfl fun x hx => (hg (i + x) (by simp at hx; omega)).trans
      (congrArg f ((if_neg (by omega)).trans (show i + x + 2 = i + 2 + x by omega))), h]
  linear_combination (∑ x ∈ range i, f x + f (i + 1) + ∑ x ∈ range r, f (i + 2 + x)) *
    CharTwo.two_eq_zero (R := ZMod 2)

/-- The corners of a crossing at the place `i`, anticlockwise from the lower left one on. -/
def cornerEnd (i : ℕ) : Fin 4 → Bool × ℕ :=
  ![(false, i), (false, i + 1), (true, i + 1), (true, i)]

/-- The sum of a function over the ends of a piece that take part in its crossing. -/
def PlanarPiece.cornerSum (χ : Bool × ℕ → ZMod 2) : PlanarPiece → ZMod 2
  | .cross i _ => ∑ j, χ (cornerEnd i j)
  | _ => 0

/-- A piece pairs its ends that do not take part in a crossing. -/
theorem sum_ends {n : ℕ} {q : PlanarPiece} (hq : q.place + q.ins ≤ n) (χ : Bool × ℕ → ZMod 2)
    (hχ : ∀ e : Bool × ℕ, e.2 < (if e.1 = true then q.after n else n) →
      q.partner true e = q.partner false e → χ e = χ (q.partner true e)) :
    ∑ x ∈ range n, χ (false, x) + ∑ x ∈ range (q.after n), χ (true, x) =
      q.cornerSum χ := by
  rcases q with i | i | ⟨i, o⟩
  · replace hq : i ≤ n := hq
    rw [add_comm]
    refine sum_turn_eq_zero (f := fun x => χ (true, x)) (g := fun x => χ (false, x)) hq ?_
      fun x hx => ?_
    · simpa [PlanarPiece.partner, PlanarPiece.turnPartner] using
        hχ (true, i) (by simp [PlanarPiece.after]; omega) rfl
    · simpa [PlanarPiece.partner, PlanarPiece.turnPartner] using hχ (false, x) hx rfl
  · replace hq : i + 2 ≤ n := hq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine sum_turn_eq_zero (i := i) (f := fun x => χ (false, x)) (g := fun x => χ (true, x))
      (by omega) ?_ fun x hx => ?_
    · simpa [PlanarPiece.partner, PlanarPiece.turnPartner] using
        hχ (false, i) (by simp; omega) rfl
    · simpa [PlanarPiece.partner, PlanarPiece.turnPartner] using
        hχ (true, x) (by simpa [PlanarPiece.after] using hx) rfl
  · replace hq : i + 2 ≤ n := hq
    rw [show PlanarPiece.after (.cross i o) n = n from rfl, ← sum_add_distrib,
      ← sum_subset (s₁ := {i, i + 1}) (by intro x; simp; omega) fun x hx₀ hx' => ?_]
    · rw [sum_pair (by omega)]
      simp [PlanarPiece.cornerSum, cornerEnd, Fin.sum_univ_four]
      ring
    · have hx : x ≠ i ∧ x ≠ i + 1 := by simpa using hx'
      have := hχ (false, x) (by simpa using hx₀) (by simp [PlanarPiece.partner, hx])
      rw [this]
      simpa [PlanarPiece.partner, hx] using CharTwo.add_self_eq_zero (χ (true, x))

/-- The other end of a strand of a piece. -/
theorem PlanarPiece.partner_lt {n : ℕ} {q : PlanarPiece} (hq : q.place + q.ins ≤ n) (b : Bool)
    {e : Bool × ℕ} (he : e.2 < if e.1 = true then q.after n else n) :
    (q.partner b e).2 < if (q.partner b e).1 = true then q.after n else n := by
  obtain ⟨s, x⟩ := e
  rcases q with i | i | ⟨i, o⟩ <;> cases s <;>
    simp only [partner, turnPartner, after, place, ins] at hq he ⊢ <;> grind

/-- The strands around a piece of a word. -/
theorem Fits.getElem? : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w → ∀ {l : ℕ} {q : PlanarPiece},
    w[l]? = some q → q.place + q.ins ≤ wordAfter n (w.take l) ∧
      wordAfter n (w.take (l + 1)) = q.after (wordAfter n (w.take l))
  | _, [], _, l, q, hl => by simp at hl
  | n, p :: w, h, 0, q, hl => by
    obtain rfl : p = q := Option.some_injective _ hl
    exact ⟨h.1, by simp [wordAfter]⟩
  | n, p :: w, h, l + 1, q, hl => h.2.getElem? hl

/-- The ends of a piece of a word are places of the word. -/
theorem isPlace_wordEndPlace {n : ℕ} {w : List PlanarPiece} (hw : Fits n w) {l : ℕ}
    {q : PlanarPiece} (hl : w[l]? = some q) {e : Bool × ℕ} : IsPlace n w (wordEndPlace l e) ↔
      e.2 < if e.1 = true then q.after (wordAfter n (w.take l)) else wordAfter n (w.take l) := by
  have h1 := (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨_ | _, x⟩ := e
  · exact and_iff_right h1.le
  · rw [if_pos rfl, ← (hw.getElem? hl).2]
    exact and_iff_right h1

/-- The other end of a strand of a word is a place of the word. -/
theorem IsStrand.isPlace {n : ℕ} {w : List PlanarPiece} (hw : Fits n w) {σ : ℕ → Bool}
    {s t : ℕ × ℕ} (h : IsStrand n w σ s t) : IsPlace n w t := by
  obtain ⟨hs, l, q, e, hl, rfl, rfl⟩ := h
  exact (isPlace_wordEndPlace hw hl).2 (PlanarPiece.partner_lt (hw.getElem? hl).1 _
    ((isPlace_wordEndPlace hw hl).1 hs))

/-- A run is a strand in every smoothing. -/
theorem IsRun.isStrand {w : List PlanarPiece} {s t : ℕ × ℕ} (h : IsRun w s t) (σ : ℕ → Bool) :
    IsStrand 0 w σ s t := by
  obtain ⟨hs, l, q, e, hl, he, rfl, rfl⟩ := h
  refine ⟨hs, l, q, e, hl, rfl, congrArg (wordEndPlace l) ?_⟩
  cases σ l
  · exact he
  · rfl

variable {w : List PlanarPiece} {D : LinkDiagram} (R : WordReading w D)

namespace WordReading

/-- The place of the piece that a crossing is. -/
noncomputable def left (c : Fin D.numCrossings) : ℕ := (R.corner c).choose

theorem piece_eq (c : Fin D.numCrossings) : ∃ o, w[R.piece c]? = some (.cross (R.left c) o) ∧
    (o = true ↔ R.slot c = 1 ∨ R.slot c = 3) ∧
      ∀ j, R.LiesOn (wordEndPlace (R.piece c) (cornerEnd (R.left c) j)) (.inl (c, R.slot c + j)) :=
  (R.corner c).choose_spec

/-- The place at a slot of a crossing. -/
noncomputable def cornerAt (x : Fin D.numCrossings × Fin 4) : ℕ × ℕ :=
  wordEndPlace (R.piece x.1) (cornerEnd (R.left x.1) (x.2 - R.slot x.1))

theorem liesOn_cornerAt (x : Fin D.numCrossings × Fin 4) : R.LiesOn (R.cornerAt x) (.inl x) := by
  obtain ⟨o, -, -, h⟩ := R.piece_eq x.1
  simpa [cornerAt] using h (x.2 - R.slot x.1)

/-- **A function that is constant along runs has as many ends at crossings as it wants**: an even
number. -/
theorem sum_cornerAt (hw : Fits 0 w) (h0 : wordAfter 0 w = 0) (χ : ℕ × ℕ → ZMod 2)
    (hχ : ∀ s t, IsRun w s t → χ s = χ t) : ∑ x, χ (R.cornerAt x) = 0 := by
  let F : ℕ → ZMod 2 := fun l => ∑ x ∈ range (wordAfter 0 (w.take l)), χ (l, x)
  have hF : ∀ l q, w[l]? = some q → F (l + 1) - F l =
      q.cornerSum fun e => χ (wordEndPlace l e) := by
    intro l q hl
    obtain ⟨h1, h2⟩ := hw.getElem? hl
    rw [CharTwo.sub_eq_add, add_comm,
      ← sum_ends h1 (fun e => χ (wordEndPlace l e)) fun e he hp => ?_]
    · simp only [F, h2]
      rfl
    · exact hχ _ _ ⟨(isPlace_wordEndPlace hw hl).2 he, l, q, e, hl, hp, rfl, rfl⟩
  have h1 : ∑ l ∈ range w.length, (F (l + 1) - F l) = 0 := by
    rw [sum_range_sub]
    simp [F, h0, wordAfter]
  rw [← h1, Fintype.sum_prod_type]
  refine sum_of_injOn R.piece R.piece_injective.injOn (fun c _ => ?_) (fun l hl hl' => ?_)
    fun c _ => ?_
  · obtain ⟨o, h, -⟩ := R.piece_eq c
    simpa using (List.getElem?_eq_some_iff.1 h).1
  · obtain ⟨q, hq⟩ : ∃ q, w[l]? = some q := ⟨_, List.getElem?_eq_getElem (by simpa using hl)⟩
    rw [hF l q hq]
    rcases q with i | i | ⟨i, o⟩
    · rfl
    · rfl
    · obtain ⟨c, rfl⟩ := R.exists_piece l i o hq
      exact absurd ⟨c, by simp⟩ hl'
  · obtain ⟨o, h, -⟩ := R.piece_eq c
    rw [hF _ _ h, ← Equiv.sum_comp (Equiv.addRight (R.slot c))]
    simp [cornerAt, PlanarPiece.cornerSum]

/-- Runs stay on one edge or free circle. -/
theorem liesOn_iff_of_eqvGen (hw : Fits 0 w) {s t : ℕ × ℕ} (h : Relation.EqvGen (IsRun w) s t)
    (q : MarkedPoint D.toUnorientedDiagram) : R.LiesOn s q ↔ R.LiesOn t q := by
  induction h with
  | rel s t h =>
    refine ⟨R.run s t q h, fun ht => ?_⟩
    obtain ⟨q', hq'⟩ := R.exists_liesOn s h.1
    have h1 := (h.isStrand fun _ => true).isPlace hw
    exact (R.liesOn_iff s q' q h.1 hq').2 ((R.liesOn_iff t q' q h1 (R.run s t q' h hq')).1 ht)
  | refl s => exact Iff.rfl
  | symm s t _ ih => exact ih.symm
  | trans s t u _ _ ih ih' => exact ih.trans ih'

theorem isPlace_cornerAt (hw : Fits 0 w) (x : Fin D.numCrossings × Fin 4) :
    IsPlace 0 w (R.cornerAt x) := by
  obtain ⟨o, h, -⟩ := R.piece_eq x.1
  have h1 := (hw.getElem? h).1
  refine (isPlace_wordEndPlace hw h).2 ?_
  generalize x.2 - R.slot x.1 = j
  simp only [PlanarPiece.place, PlanarPiece.ins, PlanarPiece.after, ite_self] at h1 ⊢
  fin_cases j <;> simp [cornerEnd] <;> omega

/-- The ends of a crossing are its corners. -/
theorem exists_cornerAt {l i : ℕ} {o : Bool} (h : w[l]? = some (.cross i o)) {e : Bool × ℕ}
    (he : e.2 = i ∨ e.2 = i + 1) : ∃ x : Fin D.numCrossings × Fin 4,
      R.piece x.1 = l ∧ R.left x.1 = i ∧ cornerEnd (R.left x.1) (x.2 - R.slot x.1) = e := by
  obtain ⟨c, rfl⟩ := R.exists_piece l i o h
  obtain ⟨o', h', -⟩ := R.piece_eq c
  obtain ⟨rfl, rfl⟩ : R.left c = i ∧ o' = o := by simpa using h'.symm.trans h
  obtain ⟨j, rfl⟩ : ∃ j, cornerEnd (R.left c) j = e := by
    obtain ⟨_ | _, x⟩ := e <;> obtain rfl | rfl := he
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
  exact ⟨(c, j + R.slot c), rfl, rfl, by simp⟩

open scoped Classical in
/-- **The two ends of an edge are joined by runs.** -/
theorem eqvGen_cornerAt_edge (hw : Fits 0 w) (h0 : wordAfter 0 w = 0)
    (x : Fin D.numCrossings × Fin 4) :
    Relation.EqvGen (IsRun w) (R.cornerAt x) (R.cornerAt (D.edge x)) := by
  by_contra hne
  have h1 := R.sum_cornerAt hw h0
    (fun s => if Relation.EqvGen (IsRun w) (R.cornerAt x) s then 1 else 0) fun s t h => if_congr
      ⟨fun h' => .trans _ _ _ h' (.rel _ _ h), fun h' => .trans _ _ _ h' (.symm _ _ (.rel _ _ h))⟩
      rfl rfl
  rw [sum_eq_single x (fun y _ hy => if_neg fun h => ?_) (by simp), if_pos (.refl _)] at h1
  · exact one_ne_zero h1
  · have h2 := (R.liesOn_iff_of_eqvGen hw h (.inl x)).1 (R.liesOn_cornerAt x)
    rcases (R.liesOn_iff _ _ _ (R.isPlace_cornerAt hw y) (R.liesOn_cornerAt y)).1 h2 with
      h3 | ⟨z, h3, h4⟩
    · exact hy (Sum.inl_injective h3)
    · obtain rfl := Sum.inl_injective h3
      exact hne (Sum.inl_injective h4 ▸ h)

/-- A place on an edge is joined to its ends by runs. -/
theorem eqvGen_cornerAt (hw : Fits 0 w) (h0 : wordAfter 0 w = 0) {s : ℕ × ℕ} (hs : IsPlace 0 w s)
    {x : Fin D.numCrossings × Fin 4} (h : R.LiesOn s (.inl x)) :
    Relation.EqvGen (IsRun w) s (R.cornerAt x) := by
  rcases R.joined s hs with ⟨l, i, o, e, hl, he, h1⟩ | ⟨k, hk, -⟩
  · obtain ⟨y, rfl, -, rfl⟩ := R.exists_cornerAt hl he
    change Relation.EqvGen (IsRun w) s (R.cornerAt y) at h1
    have h2 := (R.liesOn_iff_of_eqvGen hw h1 (.inl x)).1 h
    rcases (R.liesOn_iff _ _ _ (R.isPlace_cornerAt hw y) (R.liesOn_cornerAt y)).1 h2 with
      h3 | ⟨z, h3, h4⟩
    · exact Sum.inl_injective h3 ▸ h1
    · obtain rfl := Sum.inl_injective h3
      obtain rfl := Sum.inl_injective h4
      exact .trans _ _ _ h1 (.symm _ _ (R.eqvGen_cornerAt_edge hw h0 x))
  · rcases (R.liesOn_iff s _ _ hs hk).1 h with h3 | ⟨z, h3, h4⟩
    · exact absurd h3 Sum.inr_ne_inl
    · exact absurd h4 Sum.inr_ne_inl

/-- **The places on one edge or free circle are joined by runs.** -/
theorem eqvGen_run (hw : Fits 0 w) (h0 : wordAfter 0 w = 0) {s t : ℕ × ℕ} (hs : IsPlace 0 w s)
    (ht : IsPlace 0 w t) {q : MarkedPoint D.toUnorientedDiagram} (hsq : R.LiesOn s q)
    (htq : R.LiesOn t q) : Relation.EqvGen (IsRun w) s t := by
  rcases q with x | k
  · exact .trans _ _ _ (R.eqvGen_cornerAt hw h0 hs hsq) (.symm _ _ (R.eqvGen_cornerAt hw h0 ht htq))
  · rcases R.joined s hs with ⟨l, i, o, e, hl, he, h1⟩ | ⟨k', hk, h1⟩
    · obtain ⟨y, rfl, -, rfl⟩ := R.exists_cornerAt hl he
      rcases (R.liesOn_iff _ _ _ (R.isPlace_cornerAt hw y) (R.liesOn_cornerAt y)).1
        ((R.liesOn_iff_of_eqvGen hw h1 (.inr k)).1 hsq) with h3 | ⟨z, h3, h4⟩
      · exact absurd h3 Sum.inl_ne_inr
      · exact absurd h3 Sum.inr_ne_inl
    · rcases (R.liesOn_iff s _ _ hs hk).1 hsq with h3 | ⟨z, h3, h4⟩
      · exact h1 t ht (Sum.inr_injective h3 ▸ htq)
      · exact absurd h3 Sum.inr_ne_inl

/-- The two smoothings of a crossing. -/
theorem partner_cornerEnd (i : ℕ) {o : Bool} (b : Bool) (j : Fin 4) {s : Fin 4}
    (ho : o = true ↔ s = 1 ∨ s = 3) : (PlanarPiece.cross i o).partner b (cornerEnd i j) =
      cornerEnd i ((if b = true then ![3, 2, 1, 0] (j + s) else ![1, 0, 3, 2] (j + s)) - s) := by
  have h : o = decide (s = 1 ∨ s = 3) := by simp [← ho]
  subst h
  fin_cases s <;> fin_cases j <;> cases b <;> simp [PlanarPiece.partner, cornerEnd]

variable {σ : ℕ → Bool} {B : Finset (Fin D.numCrossings)}

/-- The strands at a crossing are the arcs of its smoothing. -/
theorem wordEndPlace_partner (hB : ∀ c, c ∈ B ↔ σ (R.piece c) = true)
    (x : Fin D.numCrossings × Fin 4) {o : Bool}
    (ho : o = true ↔ R.slot x.1 = 1 ∨ R.slot x.1 = 3) :
    wordEndPlace (R.piece x.1) ((PlanarPiece.cross (R.left x.1) o).partner (σ (R.piece x.1))
      (cornerEnd (R.left x.1) (x.2 - R.slot x.1))) = R.cornerAt (D.smoothPartner B x) := by
  rw [partner_cornerEnd _ _ _ ho, sub_add_cancel]
  simp [cornerAt, Canon.UnorientedDiagram.smoothPartner, hB]

theorem isStrand_cornerAt (hw : Fits 0 w) (hB : ∀ c, c ∈ B ↔ σ (R.piece c) = true)
    (x : Fin D.numCrossings × Fin 4) :
    IsStrand 0 w σ (R.cornerAt x) (R.cornerAt (D.smoothPartner B x)) := by
  obtain ⟨o, h, ho, -⟩ := R.piece_eq x.1
  exact ⟨R.isPlace_cornerAt hw x, _, _, _, h, rfl, (R.wordEndPlace_partner hB x ho).symm⟩

theorem eqvGen_cornerAt_of_stateSetoid (hw : Fits 0 w) (h0 : wordAfter 0 w = 0)
    (hB : ∀ c, c ∈ B ↔ σ (R.piece c) = true) {x y : Fin D.numCrossings × Fin 4}
    (h : D.stateSetoid B x y) :
    Relation.EqvGen (IsStrand 0 w σ) (R.cornerAt x) (R.cornerAt y) := by
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact (R.eqvGen_cornerAt_edge hw h0 x).mono fun _ _ h => h.isStrand σ
    · exact .rel _ _ (R.isStrand_cornerAt hw hB x)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **The places on one circle of a state are joined by strands.** -/
theorem eqvGen_strand (hw : Fits 0 w) (h0 : wordAfter 0 w = 0)
    (hB : ∀ c, c ∈ B ↔ σ (R.piece c) = true) {s t : ℕ × ℕ} (hs : IsPlace 0 w s)
    (ht : IsPlace 0 w t) {q q' : MarkedPoint D.toUnorientedDiagram} (hsq : R.LiesOn s q)
    (htq : R.LiesOn t q') (h : markedCircle q B = markedCircle q' B) :
    Relation.EqvGen (IsStrand 0 w σ) s t := by
  have hrun : ∀ {s t}, Relation.EqvGen (IsRun w) s t → Relation.EqvGen (IsStrand 0 w σ) s t :=
    fun h => h.mono fun _ _ h => h.isStrand σ
  rcases q with x | k <;> rcases q' with y | k'
  · exact .trans _ _ _ (hrun (R.eqvGen_cornerAt hw h0 hs hsq)) (.trans _ _ _
      (R.eqvGen_cornerAt_of_stateSetoid hw h0 hB ((D.circleThrough_eq_iff B).1 h))
      (.symm _ _ (hrun (R.eqvGen_cornerAt hw h0 ht htq))))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact hrun (R.eqvGen_run hw h0 hs ht hsq (Sum.inr_injective h ▸ htq))

theorem markedCircle_eq_of_samePlace {q q' : MarkedPoint D.toUnorientedDiagram}
    (h : D.SamePlace q q') : markedCircle q B = markedCircle q' B := by
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · rfl
  · exact D.circleThrough_edge B z

/-- **Strands stay on one circle of a state.** -/
theorem markedCircle_eq_of_isStrand (hw : Fits 0 w) (hB : ∀ c, c ∈ B ↔ σ (R.piece c) = true)
    {s t : ℕ × ℕ} (h : IsStrand 0 w σ s t) {q q' : MarkedPoint D.toUnorientedDiagram}
    (hsq : R.LiesOn s q) (htq : R.LiesOn t q') : markedCircle q B = markedCircle q' B := by
  have ht := h.isPlace hw
  obtain ⟨hs, l, p, e, hl, rfl, rfl⟩ := h
  by_cases he : p.partner true e = p.partner false e
  · have h1 : IsRun w (wordEndPlace l e) (wordEndPlace l (p.partner (σ l) e)) :=
      ⟨hs, l, p, e, hl, he, rfl, by cases σ l <;> simp [he]⟩
    exact markedCircle_eq_of_samePlace ((R.liesOn_iff _ _ _ ht (R.run _ _ _ h1 hsq)).1 htq)
  · obtain ⟨i, o, rfl, hi⟩ : ∃ i o, p = .cross i o ∧ (e.2 = i ∨ e.2 = i + 1) := by
      rcases p with i | i | ⟨i, o⟩
      · exact absurd rfl he
      · exact absurd rfl he
      · refine ⟨i, o, rfl, by_contra fun h => he ?_⟩
        simp only [not_or] at h
        simp [PlanarPiece.partner, h.1, h.2]
    obtain ⟨x, rfl, rfl, rfl⟩ := R.exists_cornerAt hl hi
    obtain ⟨o', h', ho, -⟩ := R.piece_eq x.1
    obtain rfl : o' = o := by simpa using h'.symm.trans hl
    rw [R.wordEndPlace_partner hB x ho] at ht htq
    rw [← markedCircle_eq_of_samePlace ((R.liesOn_iff _ _ _ hs (R.liesOn_cornerAt x)).1 hsq),
      ← markedCircle_eq_of_samePlace ((R.liesOn_iff _ _ _ ht (R.liesOn_cornerAt _)).1 htq)]
    exact (D.circleThrough_smoothPartner B x).symm

end WordReading

end FoamCat
