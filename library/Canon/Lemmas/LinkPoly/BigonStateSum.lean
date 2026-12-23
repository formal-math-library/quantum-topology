/-
The Kauffman state sum of a diagram with a bigon, written out.
-/
import Canon.Lemmas.Diagram.MoveCircles
import Canon.Lemmas.LinkPoly.LocalStateSum
import Canon.Lemmas.LinkPoly.StateSumForm

/-!
# The Kauffman state sum and the second Reidemeister move

Pushing one strand over another creates two crossings and a face with two sides.  Of the four
ways of smoothing the two crossings, one passes both strands straight on, one turns both strands
back and leaves a closed curve in between, and two turn both strands back without a closed curve.
With the weights `A ^ 2`, `A ^ (-2)`, `1` and the value `-A ^ 2 - A ^ (-2)` of a circle, the three
last states cancel, so the state sum does not change.  The state sums are written out: this file
does not import the file that names them, so that the tests of the Kauffman bracket can use these
lemmas.

## Main results

* `LinkPoly.stateSum_of_addsBigon`, `LinkPoly.stateSum_of_isOmega2`: the sums over the sets of
  crossings, in Laurent polynomials.
* `LinkPoly.bracketSum_of_isOmega2`: the Kauffman state sums at a unit of a commutative ring.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The state sums of a diagram with a bigon and of the diagram with the bigon removed agree,
when the removal is given by the circle counts: `a` and `b` are the darts of the bigon, `a` on
the lower strand, and the states of the small diagram have the circles of the big one passed
straight through the two crossings. -/
theorem stateSum_bigon_of_numCircles {D D' : PD} {a b : D'.Dart} (hab : a.1 ≠ b.1)
    (h1 : D'.edge (D'.rot a) = b) (h2 : D'.edge (D'.rot b) = a) (hova : D'.isOver a = false)
    (hovb : D'.isOver b = true) {f : D.Crossing → D'.Crossing} (hf : Function.Injective f)
    (hfa : ∀ u, f u ≠ a.1) (hfb : ∀ u, f u ≠ b.1)
    (hcov : ∀ v, v = a.1 ∨ v = b.1 ∨ ∃ u, f u = v)
    (hpass : ∀ s : D'.State, D.numCircles (fun x => s (f x)) =
      StateCircles.numCircles D'.edge (D'.passThrough [a.1, b.1] (D'.smooth s)) + D'.loops) :
    (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  have hmap : ∀ (S' : Finset D.Crossing) (v : D'.Crossing),
      v ∈ S'.map ⟨f, hf⟩ ↔ ∃ u ∈ S', f u = v := fun S' v => by
    simp [Finset.mem_map]
  have hmapa : ∀ S' : Finset D.Crossing, a.1 ∉ S'.map ⟨f, hf⟩ := fun S' h => by
    obtain ⟨u, _, hu⟩ := (hmap S' a.1).mp h
    exact hfa u hu
  have hmapb : ∀ S' : Finset D.Crossing, b.1 ∉ S'.map ⟨f, hf⟩ := fun S' h => by
    obtain ⟨u, _, hu⟩ := (hmap S' b.1).mp h
    exact hfb u hu
  -- the state without the two crossings of the bigon turns back at `a` and passes on at `b`
  have s0 : ∀ S' : Finset D.Crossing,
      D'.isOver a = decide (a.1 ∈ S'.map ⟨f, hf⟩) ∨ D'.isOver b = decide (b.1 ∈ S'.map ⟨f, hf⟩) :=
    fun S' => Or.inl (by rw [hova, decide_eq_false (hmapa S')])
  have s0' : ∀ S' : Finset D.Crossing,
      ¬(D'.isOver a = decide (a.1 ∈ S'.map ⟨f, hf⟩) ∧
        D'.isOver b = decide (b.1 ∈ S'.map ⟨f, hf⟩)) :=
    fun S' h => by
      rw [hovb, decide_eq_false (hmapb S')] at h
      exact absurd h.2 (by decide)
  refine StateSum.stateSum_bigon ⟨f, hf⟩ a.1 b.1 hab hfa hfb hcov _ _ (fun S' => ?_)
    (fun S' => ?_) (fun S' => ?_)
  · -- only the crossing of `a` gets the `B`-smoothing: the strands pass straight on
    have sa : D'.isOver a ≠ decide (a.1 ∈ insert a.1 (S'.map ⟨f, hf⟩)) := by
      simp [hova]
    have sb : D'.isOver b ≠ decide (b.1 ∈ insert a.1 (S'.map ⟨f, hf⟩)) := by
      simp [hovb, hmapb S', Ne.symm hab]
    have hst : (fun x => decide (f x ∈ insert a.1 (S'.map ⟨f, hf⟩))) =
        fun x => decide (x ∈ S') := by
      funext x
      simp [hfa x]
    show D'.numCircles (fun c => decide (c ∈ insert a.1 (S'.map ⟨f, hf⟩))) =
      D.numCircles fun c => decide (c ∈ S')
    rw [D'.numCircles_eq, PD.numCircles_smooth_of_bigon_pass hab h1 h2 _ sa sb, ← hpass, hst]
  · -- only the crossing of `b` gets the `B`-smoothing: a closed curve appears
    have sa : D'.isOver a = decide (a.1 ∈ insert b.1 (S'.map ⟨f, hf⟩)) := by
      simp [hova, hmapa S', hab]
    have sb : D'.isOver b = decide (b.1 ∈ insert b.1 (S'.map ⟨f, hf⟩)) := by
      simp [hovb]
    have key := PD.numCircles_smooth_of_bigon hab h1 h2
      (fun c => decide (c ∈ insert b.1 (S'.map ⟨f, hf⟩))) (fun c => decide (c ∈ S'.map ⟨f, hf⟩))
      (fun c hca hcb => by simp [hcb]) (Or.inl sa) (s0 S')
    rw [if_neg (s0' S'), if_pos ⟨sa, sb⟩] at key
    show D'.numCircles (fun c => decide (c ∈ insert b.1 (S'.map ⟨f, hf⟩))) =
      D'.numCircles (fun c => decide (c ∈ S'.map ⟨f, hf⟩)) + 1
    rw [D'.numCircles_eq, D'.numCircles_eq]
    omega
  · -- both crossings get the `B`-smoothing
    have sb : D'.isOver b = decide (b.1 ∈ insert a.1 (insert b.1 (S'.map ⟨f, hf⟩))) := by
      simp [hovb]
    have sa : D'.isOver a ≠ decide (a.1 ∈ insert a.1 (insert b.1 (S'.map ⟨f, hf⟩))) := by
      simp [hova]
    have key := PD.numCircles_smooth_of_bigon hab h1 h2
      (fun c => decide (c ∈ insert a.1 (insert b.1 (S'.map ⟨f, hf⟩))))
      (fun c => decide (c ∈ S'.map ⟨f, hf⟩))
      (fun c hca hcb => by simp [hca, hcb]) (Or.inr sb) (s0 S')
    rw [if_neg (s0' S'), if_neg (fun h => sa h.1)] at key
    show D'.numCircles (fun c => decide (c ∈ insert a.1 (insert b.1 (S'.map ⟨f, hf⟩)))) =
      D'.numCircles fun c => decide (c ∈ S'.map ⟨f, hf⟩)
    rw [D'.numCircles_eq, D'.numCircles_eq]
    omega

/-- **Pushing one strand over another.**  If `D'` is the diagram `D` with one strand pushed over
another, the two diagrams have the same sum over the sets of crossings. -/
theorem stateSum_of_addsBigon {D D' : PD} (h : D.AddsBigon D') :
    (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  obtain ⟨a, b, hab, h1, h2, hov, f, r, hE⟩ := h
  have hnodup : [a.1, b.1].Nodup := by simp [hab]
  have hpass := fun s => hE.numCircles_eq hnodup s
  obtain ⟨-, hf, hrange, -, -⟩ := hE
  have hfa : ∀ u, f u ≠ a.1 := (hrange a.1).mp (by simp)
  have hfb : ∀ u, f u ≠ b.1 := (hrange b.1).mp (by simp)
  have hcov : ∀ v, v = a.1 ∨ v = b.1 ∨ ∃ u, f u = v := by
    intro v
    by_cases hv : ∃ u, f u = v
    · exact Or.inr (Or.inr hv)
    · have : v ∈ [a.1, b.1] := (hrange v).mpr fun u hu => hv ⟨u, hu⟩
      rcases List.mem_cons.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (List.mem_singleton.mp h))
  cases hova : D'.isOver a with
  | false =>
    have hovb : D'.isOver b = true := by
      rw [hova] at hov
      cases hb : D'.isOver b with
      | false => exact absurd hb.symm hov
      | true => rfl
    exact stateSum_bigon_of_numCircles hab h1 h2 hova hovb hf hfa hfb hcov hpass
  | true =>
    have hovb : D'.isOver b = false := by
      rw [hova] at hov
      cases hb : D'.isOver b with
      | false => rfl
      | true => exact absurd hb.symm hov
    have hswap : D'.passThrough [b.1, a.1] = D'.passThrough [a.1, b.1] := by
      funext t d
      unfold PD.passThrough
      have : d.1 ∈ [b.1, a.1] ↔ d.1 ∈ [a.1, b.1] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact or_comm
      by_cases hd : d.1 ∈ [a.1, b.1]
      · rw [if_pos hd, if_pos (this.mpr hd)]
      · rw [if_neg hd, if_neg fun h => hd (this.mp h)]
    exact stateSum_bigon_of_numCircles hab.symm h2 h1 hovb hova hf hfb hfa
      (fun v => by rcases hcov v with h | h | h <;> tauto) (fun s => by rw [hswap]; exact hpass s)

/-- **The second Reidemeister move.**  Two diagrams that differ by a move `Ω₂` have the same sum
over the sets of crossings. -/
theorem stateSum_of_isOmega2 {D D' : PD} (h : D.IsOmega2 D') :
    (StateSum.stateSum fun S : Finset D'.Crossing => D'.numCircles fun c => decide (c ∈ S)) =
      StateSum.stateSum fun S : Finset D.Crossing => D.numCircles fun c => decide (c ∈ S) := by
  rcases h with h | h
  · exact stateSum_of_addsBigon h
  · exact (stateSum_of_addsBigon h).symm

/-- **The second Reidemeister move, at a unit of any commutative ring.**  Two diagrams that differ
by a move `Ω₂` have the same Kauffman state sum, written out, at every unit `A` of a commutative
ring. -/
theorem bracketSum_of_isOmega2 {R : Type*} [CommRing R] (A : Rˣ) {D D' : PD}
    (h : D.IsOmega2 D') :
    ∑ s : D'.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D'.numCircles s =
      ∑ s : D.State, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s := by
  have key := bracketSum_eq_mul_of_stateSum_eq A (D := D) (D' := D') (p := 1)
    (by rw [one_mul]; exact stateSum_of_isOmega2 h)
  rw [map_one, one_mul] at key
  exact key

end LinkPoly
