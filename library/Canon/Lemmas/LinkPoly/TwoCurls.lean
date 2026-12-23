/-
The Kauffman state sum under the framed first Reidemeister move and under framed moves.
-/
import Canon.Lemmas.Diagram.MoveCircles
import Canon.Lemmas.LinkPoly.BigonStateSum
import Canon.Lemmas.LinkPoly.TriangleStateSum
import Mathlib.Logic.Relation

/-!
# The Kauffman state sum and the framed first Reidemeister move

Adding two curls of opposite signs to a diagram, one after the other on one arc, does not change
its Kauffman state sum: each curl alone multiplies the sum by `-A ^ 3` or by `-A ^ (-3)`, and the
two factors cancel.  Together with the second and the third Reidemeister move and with
relabellings this makes the state sum an invariant of framed links: it is the same for two
diagrams joined by framed moves.  The state sums are written out: this file does not import the
file that names them, so that the tests of the Kauffman bracket can use these lemmas; the named
forms are in `Canon.Lemmas.LinkPoly.ReidemeisterBracket`.

## Main results

* `StateSum.stateSum_two_kinks`: the identity between state sums behind the move.
* `Diagram.PD.AddsTwoCurls.exists_numCircles_eq`: the circles of the states of a diagram with two
  curls in terms of the diagram without them.
* `LinkPoly.stateSum_of_addsTwoCurls`, `LinkPoly.stateSum_of_isFOmega1`,
  `LinkPoly.bracketSum_of_isFOmega1`: the sums over the sets of crossings, and the Kauffman state
  sums at a unit of a commutative ring, of two diagrams that differ by the move `FΩ₁`.
* `LinkPoly.stateSum_of_framedReidemeisterEquivalent`,
  `LinkPoly.bracketSum_of_framedReidemeisterEquivalent`: the same for two diagrams joined by a
  sequence of relabellings and framed moves, that is, related by
  `Diagram.PD.FramedReidemeisterEquivalent` (written out here).
-/

namespace StateSum

open LaurentPolynomial Finset

variable {C C' : Type*} [Fintype C] [DecidableEq C] [Fintype C']

/-- **Two curls of opposite kinds.**  Let `x ≠ y` be the only crossings outside the range of `e`.
Suppose that, compared with the corresponding state of the small diagram, a state has one circle
more when it does not contain `x`, and one circle more when it contains `y`.  Then the two state
sums agree. -/
theorem stateSum_two_kinks (e : C' ↪ C) (x y : C) (hxy : x ≠ y) (hx : ∀ u, e u ≠ x)
    (hy : ∀ u, e u ≠ y) (hcov : ∀ v, v = x ∨ v = y ∨ ∃ u, e u = v) (c : Finset C → ℕ)
    (c' : Finset C' → ℕ)
    (h0 : ∀ S' : Finset C', c (S'.map e) = c' S' + 1)
    (hx' : ∀ S' : Finset C', c (insert x (S'.map e)) = c' S')
    (hy' : ∀ S' : Finset C', c (insert y (S'.map e)) = c' S' + 2)
    (hxy' : ∀ S' : Finset C', c (insert x (insert y (S'.map e))) = c' S' + 1) :
    stateSum c = stateSum c' := by
  have hX : ∀ v, v ∈ ({x, y} : Finset C) ↔ ∀ u, e u ≠ v := by
    intro v
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact hx
      · exact hy
    · intro hv
      rcases hcov v with h | h | ⟨u, hu⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hu (hv u)
  rw [stateSum_eq_sum_local e {x, y} hX, sum_powerset_pair hxy]
  have h1 : ∀ S' : Finset C', S'.map e ∪ {x} = insert x (S'.map e) := fun S' => by
    rw [Finset.union_comm, Finset.insert_eq]
  have h2 : ∀ S' : Finset C', S'.map e ∪ {y} = insert y (S'.map e) := fun S' => by
    rw [Finset.union_comm, Finset.insert_eq]
  have h3 : ∀ S' : Finset C', S'.map e ∪ {x, y} = insert x (insert y (S'.map e)) := fun S' => by
    rw [Finset.union_comm, Finset.insert_union, Finset.singleton_union]
  simp only [Finset.card_pair hxy, Finset.card_singleton, Finset.card_empty, Finset.union_empty,
    h1, h2, h3]
  rw [stateSum_congr h0, stateSum_congr hx', stateSum_congr hy', stateSum_congr hxy',
    stateSum_succ, stateSum_add_const]
  norm_num
  rw [loopValue_eq, T_two_eq, T_neg_two_eq]
  ring

end StateSum

namespace Diagram

namespace PD

/-- **Circles of the states of a diagram with two curls.**  If `D'` is `D` with two curls added
one after the other on one arc, with crossings of opposite signs, then the crossings of `D` embed
into those of `D'`, missing exactly the crossings `x ≠ y` of the two curls, so that every state
of `D'` has the circles of the induced state of `D`, one more if it gives `x` the `A`-smoothing,
and one more if it gives `y` the `B`-smoothing. -/
theorem AddsTwoCurls.exists_numCircles_eq {D D' : PD} (h : AddsTwoCurls D D') :
    ∃ (f : D.Crossing → D'.Crossing) (x y : D'.Crossing), Function.Injective f ∧ x ≠ y ∧
      (∀ u, f u ≠ x) ∧ (∀ u, f u ≠ y) ∧ (∀ v, v = x ∨ v = y ∨ ∃ u, f u = v) ∧
      ∀ s : D'.State, D'.numCircles s = D.numCircles (fun u => s (f u)) +
        (if s x = false then 1 else 0) + (if s y = true then 1 else 0) := by
  obtain ⟨d₁, d₂, hne, h1, h2, -, hov, her⟩ := h
  have hnd : [d₁.1, d₂.1].Nodup := by
    rw [List.nodup_cons, List.mem_singleton]
    exact ⟨hne, List.nodup_singleton _⟩
  obtain ⟨f, hf, hrange, hnum⟩ := her.exists_numCircles_eq hnd
  have key : ∀ s : D'.State, D'.numCircles s = D.numCircles (fun u => s (f u)) +
      (if D'.isOver d₁ = s d₁.1 then 1 else 0) + (if D'.isOver d₂ = s d₂.1 then 1 else 0) := by
    intro s
    rw [D'.numCircles_eq, numCircles_smooth_of_two_curls hne h1 h2 s, hnum s]
    omega
  have hr1 : ∀ u, f u ≠ d₁.1 := (hrange d₁.1).1 List.mem_cons_self
  have hr2 : ∀ u, f u ≠ d₂.1 := (hrange d₂.1).1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcov : ∀ v, v = d₁.1 ∨ v = d₂.1 ∨ ∃ u, f u = v := by
    intro v
    by_cases hv : v ∈ [d₁.1, d₂.1]
    · rcases List.mem_cons.1 hv with hv | hv
      · exact Or.inl hv
      · exact Or.inr (Or.inl (List.mem_singleton.1 hv))
    · rw [hrange] at hv
      simp only [ne_eq, not_forall, not_not] at hv
      exact Or.inr (Or.inr hv)
  cases ho : D'.isOver d₁ with
  | false =>
    have ho2 : D'.isOver d₂ = true := by
      rw [ho] at hov
      cases h' : D'.isOver d₂ with
      | false => exact absurd h'.symm hov
      | true => rfl
    refine ⟨f, d₁.1, d₂.1, hf, hne, hr1, hr2, hcov, fun s => ?_⟩
    rw [key s, ho, ho2]
    simp only [eq_comm]
  | true =>
    have ho2 : D'.isOver d₂ = false := by
      rw [ho] at hov
      cases h' : D'.isOver d₂ with
      | false => rfl
      | true => exact absurd h'.symm hov
    refine ⟨f, d₂.1, d₁.1, hf, Ne.symm hne, hr2, hr1, fun v => ?_, fun s => ?_⟩
    · rcases hcov v with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rw [key s, ho, ho2]
      simp only [eq_comm]
      omega

end PD

end Diagram

namespace LinkPoly

open Diagram LaurentPolynomial

/-- **Two curls of opposite signs.**  If `D'` is `D` with two curls added one after the other on
one arc, on the same side and with crossings of opposite signs, the two diagrams have the same
sum over the sets of crossings. -/
theorem stateSum_of_addsTwoCurls {D D' : PD} (h : D.AddsTwoCurls D') :
    (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  obtain ⟨f, x, y, hf, hxy, hx, hy, hcov, key⟩ := h.exists_numCircles_eq
  have hyx : y ≠ x := Ne.symm hxy
  have hmem : ∀ (S' : Finset D.Crossing) (v : D'.Crossing), (∀ u, f u ≠ v) →
      v ∉ S'.map ⟨f, hf⟩ := fun S' v hv hmem => by
    obtain ⟨u, -, hu⟩ := Finset.mem_map.mp hmem
    exact hv u hu
  refine StateSum.stateSum_two_kinks ⟨f, hf⟩ x y hxy hx hy hcov _ _ (fun S' => ?_) (fun S' => ?_)
    (fun S' => ?_) (fun S' => ?_)
  · -- neither curl gets the `B`-smoothing
    show D'.numCircles (fun c => decide (c ∈ S'.map ⟨f, hf⟩)) =
      D.numCircles (fun c => decide (c ∈ S')) + 1
    rw [key, decide_mem_map_comp f hf S']
    simp [hmem S' x hx, hmem S' y hy]
  · -- only the curl that loses its circle
    show D'.numCircles (fun c => decide (c ∈ insert x (S'.map ⟨f, hf⟩))) =
      D.numCircles fun c => decide (c ∈ S')
    rw [key, decide_mem_insert_map_comp f hf hx S']
    simp [hmem S' y hy, hyx]
  · -- only the curl that gains a circle
    show D'.numCircles (fun c => decide (c ∈ insert y (S'.map ⟨f, hf⟩))) =
      D.numCircles (fun c => decide (c ∈ S')) + 2
    rw [key, decide_mem_insert_map_comp f hf hy S']
    simp [hmem S' x hx, hxy]
  · -- both curls
    have hs : (fun u => decide (f u ∈ insert x (insert y (S'.map ⟨f, hf⟩)))) =
        fun u => decide (u ∈ S') := by
      funext u
      simp [hx u, hy u]
    show D'.numCircles (fun c => decide (c ∈ insert x (insert y (S'.map ⟨f, hf⟩)))) =
      D.numCircles (fun c => decide (c ∈ S')) + 1
    rw [key, hs]
    simp

/-- **The framed first Reidemeister move.**  Two diagrams that differ by a move `FΩ₁` have the
same sum over the sets of crossings. -/
theorem stateSum_of_isFOmega1 {D D' : PD} (h : D.IsFOmega1 D') :
    (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  rcases h with h | h
  · exact stateSum_of_addsTwoCurls h
  · exact (stateSum_of_addsTwoCurls h).symm

/-- **The framed first Reidemeister move, at a unit of any commutative ring.**  Two diagrams that
differ by a move `FΩ₁` have the same Kauffman state sum, written out, at every unit `A` of a
commutative ring. -/
theorem bracketSum_of_isFOmega1 {R : Type*} [CommRing R] (A : Rˣ) {D D' : PD}
    (h : D.IsFOmega1 D') :
    ∑ s : D'.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D'.numCircles s =
      ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s := by
  have key := bracketSum_eq_mul_of_stateSum_eq A (D := D) (D' := D') (p := 1)
    (by rw [one_mul]; exact stateSum_of_isFOmega1 h)
  rw [map_one, one_mul] at key
  exact key

/-- **Invariance under framed moves.**  If a diagram is carried to another by a finite sequence
of relabellings, framed first moves `FΩ₁`, and second and third Reidemeister moves, the two
diagrams have the same sum over the sets of crossings.  The hypothesis is
`Diagram.PD.FramedReidemeisterEquivalent D D'` written out, so that this file stays below the
module which names that relation. -/
theorem stateSum_of_framedReidemeisterEquivalent {D D' : PD}
    (h : Relation.ReflTransGen
      (fun E E' : PD => E.Iso E' ∨ E.IsFOmega1 E' ∨ E.IsOmega2 E' ∨ E.IsOmega3 E') D D') :
    (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    refine Eq.trans ?_ ih
    rcases hstep with h | h | h | h
    · exact stateSum_of_iso h
    · exact stateSum_of_isFOmega1 h
    · exact stateSum_of_isOmega2 h
    · exact stateSum_of_isOmega3 h

/-- **Invariance under framed moves, at a unit of any commutative ring.**  If a diagram is carried
to another by a finite sequence of relabellings, framed first moves `FΩ₁`, and second and third
Reidemeister moves, the two diagrams have the same Kauffman state sum, written out, at every unit
`A` of a commutative ring.  The hypothesis is `Diagram.PD.FramedReidemeisterEquivalent D D'`
written out. -/
theorem bracketSum_of_framedReidemeisterEquivalent {R : Type*} [CommRing R] (A : Rˣ) {D D' : PD}
    (h : Relation.ReflTransGen
      (fun E E' : PD => E.Iso E' ∨ E.IsFOmega1 E' ∨ E.IsOmega2 E' ∨ E.IsOmega3 E') D D') :
    ∑ s : D'.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D'.numCircles s =
      ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s := by
  have key := bracketSum_eq_mul_of_stateSum_eq A (D := D) (D' := D') (p := 1)
    (by rw [one_mul]; exact stateSum_of_framedReidemeisterEquivalent h)
  rw [map_one, one_mul] at key
  exact key

end LinkPoly
