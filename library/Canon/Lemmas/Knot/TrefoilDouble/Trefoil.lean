/-
The trefoil drawn with three crossings, its six passages in cyclic order.
-/
import Canon.Lemmas.Diagram.Parallel
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Knot.TorusKnotSwap

/-!
# A projection of the trefoil

The closure of the cube of the generator on two strands is a diagram of the right-handed trefoil.
A knot that projects to it passes through the three crossings six times: the passages `j` and
`j + 3` meet, and the passages of even number are on top.

* `Knot.TrefoilDouble.IsDrawnTrefoil`: what is used of such a projection.
* `Knot.TrefoilDouble.exists_drawnTrefoil`: the trefoil has such a projection.
-/

open scoped Manifold
open Real Diagram
open Fin.NatCast

namespace Knot.TrefoilDouble

/-- The plane diagram `Dg` is the projection of the knot `M` with writhe `3` and six passages
through crossings at the increasing parameters `p` within one period, the passages `j` and `j + 3`
meeting, the one of even number on top, and the velocities at `j` and `j + 3` forming a positive
pair for even `j`. -/
structure IsDrawnTrefoil
    (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (Dg : PlaneDiagram 1) (p : Fin 6 → ℝ) : Prop where
  /-- `Dg` is the projection of `M`. -/
  projection : Dg.IsProjectionOf M
  /-- The writhe is `3`. -/
  writhe_eq : Dg.writhe = 3
  /-- The passages increase. -/
  strictMono : StrictMono p
  /-- They lie within one period. -/
  lt_period : p 5 < p 0 + 2 * π
  /-- The passages `j` and `j + 3` meet. -/
  double : ∀ j, IsDoubleParam (Dg 0) (p j) (p (j + 3))
  /-- There are no other double points. -/
  exists_eq : ∀ a b, IsDoubleParam (Dg 0) a b → ∃ j, SameParam (0 : Fin 1) 0 a (p j) ∧
    SameParam (0 : Fin 1) 0 b (p (j + 3))
  /-- The velocities at `j` and `j + 3` form a positive pair for even `j`. -/
  planeDet_pos : ∀ j : Fin 6, j.val % 2 = 0 →
    0 < planeDet (deriv (Dg 0) (p j)) (deriv (Dg 0) (p (j + 3)))
  /-- The passages of even number are on top. -/
  height_lt : ∀ j : Fin 6, j.val % 2 = 0 → M 0 (p (j + 3)) 2 < M 0 (p j) 2

/-- The braid word of the trefoil. -/
abbrev trefoilWord : List (Fin (2 - 1) × Bool) := [(0, true), (0, true), (0, true)]

/-- The six darts along which the closure of the braid leaves its crossings, in cyclic order. -/
def passage (k : Fin 6) : (Braid.closureDiagram (n := 2) trefoilWord).Dart :=
  ((![1, 2, 0, 1, 2, 0] : Fin 6 → Fin 3) k, ![3, 0, 3, 0, 3, 0] k)

/-- The passages follow one another along the closure. -/
theorem passage_next : ∀ k : Fin 6,
    (Braid.closureOrientation (n := 2) trefoilWord).out (passage k) = true ∧
      (Braid.closureDiagram (n := 2) trefoilWord).edge (passage k) =
        (Braid.closureDiagram (n := 2) trefoilWord).opp (passage (k + 1)) := by
  decide +kernel

/-- Every crossing is met by two of the passages. -/
theorem exists_passage : ∀ c : (Braid.closureDiagram (n := 2) trefoilWord).Crossing,
    ∃ j : Fin 6, passage j = (c, 3) ∧
    passage (j + 3) = (c, 0) := by
  decide +kernel

/-- A passage of even number takes the dart `3`, one of odd number the dart `0`. -/
theorem passage_spec : ∀ j : Fin 6, (j.val % 2 = 0 → (passage j).2 = 3) ∧
    (j.val % 2 = 1 → (passage j).2 = 0) ∧ (passage (j + 3)).1 = (passage j).1 ∧
      ∀ i : Fin 6, (passage i).1 = (passage j).1 → i = j ∨ i = j + 3 := by
  decide +kernel

/-- The six passages through the crossings of a diagram with the code of the closure. -/
theorem exists_passages {Dg : PlaneDiagram 1}
    {comp : (Braid.closureDiagram (n := 2) trefoilWord).Dart → Fin 1}
    {par : (Braid.closureDiagram (n := 2) trefoilWord).Dart → ℝ}
    (h : (Braid.closureDiagram (n := 2) trefoilWord).IsMarking
      (Braid.closureOrientation (n := 2) trefoilWord) Dg comp par) :
    ∃ p : Fin 6 → ℝ, StrictMono p ∧ p 5 < p 0 + 2 * π ∧
      ∀ j, SameParam (0 : Fin 1) 0 (p j) (par (passage j)) := by
  obtain ⟨hopp, hpair, -, -, hbij, hnext, -⟩ := h
  have hc0 : ∀ x : Fin 1, x = 0 := fun x => Subsingleton.elim x 0
  have hpair' : ∀ c, Dg 0 (par (c, 0)) = Dg 0 (par (c, 1)) ∧
      ¬ SameParam (0 : Fin 1) 0 (par (c, 0)) (par (c, 1)) := fun c => by
    have := hpair c
    rwa [hc0 (comp (c, 0)), hc0 (comp (c, 1))] at this
  have hdart : ∀ d : (Braid.closureDiagram (n := 2) trefoilWord).Dart,
      d.2 = 0 ∨ d.2 = 3 → Dg 0 (par d) = Dg 0 (par (d.1, 0)) := by
    rintro ⟨c, i⟩ (rfl | rfl)
    · rfl
    · have h3 : par (c, 3) = par (c, 1) := by
        have := (hopp (c, 1)).2
        rwa [show (Braid.closureDiagram (n := 2) trefoilWord).opp (c, 1) = (c, 3) from rfl] at this
      show Dg 0 (par (c, 3)) = _
      rw [h3, (hpair' c).1]
  have hkind : ∀ k, (passage k).2 = 0 ∨ (passage k).2 = 3 := by decide +kernel
  -- different passages are at different points
  have hdist : ∀ i j, SameParam (0 : Fin 1) 0 (par (passage i)) (par (passage j)) → i = j := by
    intro i j hij
    have he := Dg.apply_eq_of_sameParam hij
    rw [hdart _ (hkind i), hdart _ (hkind j)] at he
    have hc : (passage i).1 = (passage j).1 := hbij.injOn (Set.mem_univ _) (Set.mem_univ _)
      (by simpa only [hc0 (comp _)] using he)
    rcases (passage_spec j).2.2.2 i hc with rfl | rfl
    · rfl
    exfalso
    have hne : passage (j + 3) = ((passage j).1, 0) ∧ passage j = ((passage j).1, 3) ∨
        passage (j + 3) = ((passage j).1, 3) ∧ passage j = ((passage j).1, 0) := by
      clear hij he hc
      revert j; decide +kernel
    have h13 : par ((passage j).1, 3) = par ((passage j).1, 1) := by
      have := (hopp ((passage j).1, 1)).2
      exact this
    rcases hne with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, h13] at hij
      exact (hpair' _).2 hij
    · rw [e1, e2, h13] at hij
      exact (hpair' _).2 hij.symm
  -- the gaps
  choose gap hgap hsame hfree using fun k : Fin 6 => hnext (passage k) (passage_next k).1
  have hsame' : ∀ k, SameParam (0 : Fin 1) 0 (par (passage (k + 1))) (par (passage k) + gap k) := by
    intro k
    have := hsame k
    rw [(passage_next k).2, (hopp _).2] at this
    simpa only [hc0 (comp _)] using this
  let q : ℕ → ℝ := fun n => par (passage 0) + ∑ i ∈ Finset.range n, gap (i : Fin 6)
  have hsucc : ∀ n : ℕ, q (n + 1) = q n + gap (n : Fin 6) := fun n => by
    simp only [q, Finset.sum_range_succ]
    ring
  have hq : ∀ n : ℕ, SameParam (0 : Fin 1) 0 (q n) (par (passage (n : Fin 6))) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, 0, by simp [q]⟩
    | succ n ih =>
      obtain ⟨-, m, hm⟩ := ih
      obtain ⟨-, m', hm'⟩ := hsame' (n : Fin 6)
      refine ⟨rfl, m - m', ?_⟩
      rw [hsucc, Nat.cast_succ]
      push_cast
      linarith
  have hmono : StrictMono q :=
    strictMono_nat_of_lt_succ fun n => by linarith [hgap (n : Fin 6), hsucc n]
  -- one round is one period
  have hlt : q 5 < q 0 + 2 * π := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨n, hn, hn1, hn2⟩ : ∃ n : ℕ, n < 5 ∧ q n < q 0 + 2 * π ∧ q 0 + 2 * π ≤ q (n + 1) := by
      by_contra hall
      push Not at hall
      have hall' : ∀ n, n ≤ 5 → q n < q 0 + 2 * π := by
        intro n
        induction n with
        | zero => intro _; linarith [two_pi_pos]
        | succ n ih => intro hn; exact hall n (by omega) (ih (by omega))
      linarith [hall' 5 le_rfl]
    rcases hn2.lt_or_eq with hlt' | heq
    · obtain ⟨-, m, hm⟩ := hq n
      refine hfree (n : Fin 6) (q 0 + 2 * π - q n) ⟨by linarith, by linarith [hsucc n]⟩ ?_
      have hs : SameParam (0 : Fin 1) 0 (par (passage (n : Fin 6)) + (q 0 + 2 * π - q n))
          (par (passage 0)) := by
        refine ⟨rfl, 1 - m, ?_⟩
        have : q 0 = par (passage 0) := by simp [q]
        push_cast
        linarith
      rw [hc0 (comp _), Dg.apply_eq_of_sameParam hs, hdart _ (hkind 0)]
      exact Dg.mem_crossings (hpair' _).1 (hpair' _).2
    · have hs : SameParam (0 : Fin 1) 0 (q (n + 1)) (q 0) :=
        ⟨rfl, 1, by rw [← heq]; push_cast; ring⟩
      have h0 := hdist _ _ (((hq (n + 1)).symm.trans hs).trans (hq 0))
      clear hn1 hn2 heq hs
      interval_cases n <;> revert h0 <;> decide
  refine ⟨fun j => q j.val, fun a b hab => hmono hab, hlt, fun j => ?_⟩
  have := hq j.val
  rwa [Fin.cast_val_eq_self] at this

/-- **The right-handed trefoil has a projection with the code of the closure.** -/
theorem exists_drawnTrefoil (h : Int.gcd 2 3 = 1) :
    ∃ (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (Dg : PlaneDiagram 1) (p : Fin 6 → ℝ),
      (torusKnot 2 3 h).IsotopicB M.toSphere ∧ IsDrawnTrefoil M Dg p := by
  have h32 : Int.gcd ((3 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 1 := rfl
  have hd := isDiagramOfSphere_closureDiagram_torusKnot (p := 3) (q := 2) (by norm_num) le_rfl h32
  obtain ⟨L, hKL, Dg, ⟨comp, par, hP⟩, M, hLM, hD⟩ := hd
  have hiso : (torusKnot 2 3 h).IsotopicB M.toSphere :=
    (torusKnot_isotopic_swap 2 3 h h32).trans (hKL.trans hLM.toSphere)
  obtain ⟨comp, par, hP'⟩ : ∃ (comp : (Braid.closureDiagram (n := 2) trefoilWord).Dart → Fin 1)
      (par : (Braid.closureDiagram (n := 2) trefoilWord).Dart → ℝ),
      (Braid.closureDiagram (n := 2) trefoilWord).IsMarking
        (Braid.closureOrientation (n := 2) trefoilWord) Dg comp par := ⟨comp, par, hP⟩
  obtain ⟨p, hp, hp5, hpar⟩ := exists_passages hP'
  have hw : (Braid.closureDiagram (n := 2) trefoilWord).writhe
      (Braid.closureOrientation (n := 2) trefoilWord) = 3 := by decide +kernel
  have hwr : Dg.writhe = 3 := (PD.Presents.writhe_eq ⟨comp, par, hP'⟩).symm.trans hw
  obtain ⟨hopp, hpair, hover, hsign, hbij, -, -⟩ := hP'
  have hc0 : ∀ x : Fin 1, x = 0 := fun x => Subsingleton.elim x 0
  have h13 : ∀ c, par (c, (3 : ZMod 4)) = par (c, 1) := fun c => (hopp (c, 1)).2
  -- the double point of an even passage
  have heven : ∀ j : Fin 6, j.val % 2 = 0 → ∃ c,
      SameParam (0 : Fin 1) 0 (p j) (par (c, 1)) ∧
        SameParam (0 : Fin 1) 0 (p (j + 3)) (par (c, 0)) := by
    intro j hj
    obtain ⟨h3, -, hc, -⟩ := passage_spec j
    have hodd : (j + 3).val % 2 = 1 := by revert j; decide
    refine ⟨(passage j).1, ?_, ?_⟩
    · have hd : passage j = ((passage j).1, (3 : ZMod 4)) := Prod.ext rfl (h3 hj)
      have := hpar j
      rw [hd] at this
      exact (h13 _) ▸ this
    · have hd : passage (j + 3) = ((passage j).1, (0 : ZMod 4)) :=
        Prod.ext hc ((passage_spec (j + 3)).2.1 hodd)
      have := hpar (j + 3)
      rw [hd] at this
      exact this
  have hpt : ∀ c, Dg 0 (par (c, 1)) = Dg 0 (par (c, 0)) ∧
      ¬ SameParam (0 : Fin 1) 0 (par (c, 1)) (par (c, 0)) := fun c => by
    have := hpair c
    rw [hc0 (comp (c, 0)), hc0 (comp (c, 1))] at this
    exact ⟨this.1.symm, fun hs => this.2 hs.symm⟩
  have hdbl : ∀ j : Fin 6, j.val % 2 = 0 → IsDoubleParam (Dg 0) (p j) (p (j + 3)) := by
    intro j hj
    obtain ⟨c, e1, e2⟩ := heven j hj
    rw [isDoubleParam_iff, Dg.apply_eq_of_sameParam e1, Dg.apply_eq_of_sameParam e2]
    exact ⟨(hpt c).1, fun hs => (hpt c).2 ((e1.symm.trans hs).trans e2)⟩
  have hother : ∀ j : Fin 6, j.val % 2 ≠ 0 → (j + 3).val % 2 = 0 ∧ j + 3 + 3 = j := by decide
  have hdouble : ∀ j, IsDoubleParam (Dg 0) (p j) (p (j + 3)) := fun j => by
    by_cases hj : j.val % 2 = 0
    · exact hdbl j hj
    · have := (hdbl _ (hother j hj).1).symm
      rwa [(hother j hj).2] at this
  have hderiv : ∀ {a b : ℝ}, SameParam (0 : Fin 1) 0 a b → deriv (Dg 0) a = deriv (Dg 0) b := by
    rintro a b ⟨-, m, hm⟩
    have hfun : (fun u => Dg 0 (u + m * (2 * π))) = Dg 0 :=
      funext fun u => (Dg.periodic 0).int_mul m u
    rw [show a = b + m * (2 * π) by linarith, ← deriv_comp_add_const, hfun]
  refine ⟨M, Dg, p, hiso, hD, hwr, hp, hp5, hdouble, fun a b hab => ?_, fun j hj => ?_,
    fun j hj => ?_⟩
  · obtain ⟨he, hne⟩ := (isDoubleParam_iff Dg a b).1 hab
    obtain ⟨c, -, hc⟩ := hbij.surjOn (Dg.mem_crossings he hne)
    simp only [hc0 (comp _)] at hc
    obtain ⟨j, hj1, hj2⟩ := exists_passage c
    have hd1 : SameParam (0 : Fin 1) 0 (p j) (par (c, 1)) := by
      have := hpar j
      rw [hj1] at this
      exact (h13 c) ▸ this
    have hd0 : SameParam (0 : Fin 1) 0 (p (j + 3)) (par (c, 0)) := by rw [← hj2]; exact hpar (j + 3)
    have hj33 : j + 3 + 3 = j := (by decide : ∀ i : Fin 6, i + 3 + 3 = i) j
    rcases Dg.sameParam_or_sameParam (hpt c).1 ((hc.symm.trans (hpt c).1.symm)) (hpt c).2 with h | h
    · -- `a` is the upper point
      refine ⟨j, h.trans hd1.symm, ?_⟩
      rcases Dg.sameParam_or_sameParam (hpt c).1
        ((he.symm.trans hc.symm).trans (hpt c).1.symm) (hpt c).2 with h' | h'
      · exact absurd (h.trans h'.symm) hne
      · exact h'.trans hd0.symm
    · refine ⟨j + 3, h.trans hd0.symm, ?_⟩
      rw [hj33]
      rcases Dg.sameParam_or_sameParam (hpt c).1
        ((he.symm.trans hc.symm).trans (hpt c).1.symm) (hpt c).2 with h' | h'
      · exact h'.trans hd1.symm
      · exact absurd (h.trans h'.symm) hne
  · obtain ⟨c, e1, e2⟩ := heven j hj
    have hs := hsign c
    rw [hc0 (comp (c, 0)), hc0 (comp (c, 1))] at hs
    have hdir := (by decide +kernel : ∀ c : (Braid.closureDiagram (n := 2) trefoilWord).Crossing,
      (Braid.closureOrientation (n := 2) trefoilWord).out (c, 0) ≠
        (Braid.closureOrientation (n := 2) trefoilWord).out (c, 1)) c
    have hne := Dg.planeDet_deriv_ne_zero (hdbl j hj).1 ((isDoubleParam_iff Dg _ _).1 (hdbl j hj)).2
    rw [hderiv e1, hderiv e2] at hne ⊢
    have hflip : planeDet (deriv (Dg 0) (par (c, 0))) (deriv (Dg 0) (par (c, 1))) =
        -planeDet (deriv (Dg 0) (par (c, 1))) (deriv (Dg 0) (par (c, 0))) := by
      simp only [planeDet]; ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (hs.2 (by rw [hflip]; linarith)) hdir
    · exact hgt
  · obtain ⟨c, e1, e2⟩ := heven j hj
    have hov := (hover c).1 ((by decide +kernel :
      ∀ c : (Braid.closureDiagram (n := 2) trefoilWord).Crossing,
        (Braid.closureDiagram (n := 2) trefoilWord).oddOver c = true) c)
    rw [hc0 (comp (c, 1))] at hov
    have hM : ∀ {a b : ℝ}, SameParam (0 : Fin 1) 0 a b → M 0 a = M 0 b := by
      rintro a b ⟨-, m, hm⟩
      rw [show a = b + m * (2 * π) by linarith]
      exact (M.periodic 0).int_mul m b
    rw [hM e1, hM e2]
    rcases hD.height_lt_or (hpt c).1 (hpt c).2 with ⟨-, hlt⟩ | ⟨hn, -⟩
    · exact hlt
    · exact absurd hov hn

end Knot.TrefoilDouble
