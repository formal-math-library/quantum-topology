/-
The Alexander grading of the type D structure above a line is a sum over the strands.
-/
import Canon.Lemmas.FurtherNotions.UpperDiagram.Ends

/-!
# The sum of the gradings of the strands

Every strand above a line has two ends on it, so the Alexander grading of the type D structure above
the line is half the sum of the values at the points of the line.

## Main results

* `ComparisonTheorems.Strands.card_strandAt_eq`: the strands have two ends.
* `ComparisonTheorems.Strands.alexander_eq_sum`: the Alexander grading is a sum over the strands.
-/

namespace ComparisonTheorems.Strands

open BorderedKnot Diagram IteratedProduct StateSum Regions

variable {D : MarkedSlicedDiagram} {i j : ℕ}

/-- The strand through a point above a line goes on to the line. -/
theorem exists_strandAt_eq (hi : i < D.word.length) (hj : j ≤ i) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 (D.dir.getD j []).length) :
    ∃ s ∈ Finset.Icc 1 (D.dir.getD i []).length, strandAt D i i s = strandAt D i j t := by
  induction hn : i - j generalizing j t with
  | zero =>
    obtain rfl : j = i := by omega
    exact ⟨t, ht, rfl⟩
  | succ n ih =>
    have hji : j < i := by omega
    have hjw : j < D.word.length := by omega
    have next : ∀ u ∈ Finset.Icc 1 (D.dir.getD (j + 1) []).length,
        strandAt D i (j + 1) u = strandAt D i j t →
        ∃ s ∈ Finset.Icc 1 (D.dir.getD i []).length, strandAt D i i s = strandAt D i j t :=
      fun u hu h => (ih hji hu (by omega)).imp fun s hs => ⟨hs.1, hs.2.trans h⟩
    obtain ⟨q, r, h1, h2, h3, h4⟩ := exists_layer_eq (D := D) hjw
    cases hk : pieceKind (Sliced.layer D.word j) <;> rw [hk] at h1 h3 h4 <;>
      simp only [Elementary.ends] at h3 h4
    case id =>
      have := D.closed.2 _ (List.getElem_mem hjw)
      rw [show D.word[j] = Sliced.layer D.word j by
        rw [Sliced.layer, List.getD_eq_getElem _ _ hjw], h1] at this
      simp [List.countP_replicate] at this
    case crossPos =>
      exact next _ (swap_mem_Icc (by omega) (by omega) (h4.trans h3.symm ▸ ht))
        (strandAt_crossing hji hjw (.inl hk) ht).symm
    case crossNeg =>
      exact next _ (swap_mem_Icc (by omega) (by omega) (h4.trans h3.symm ▸ ht))
        (strandAt_crossing hji hjw (.inr hk) ht).symm
    case max =>
      rw [show (D.dir.getD (j + 1) []).length = (D.dir.getD j []).length + 2 by omega] at next
      exact next _ (shiftUp_mem_Icc ht) ((strandAt_maximum hji hjw hk).2 _ ht).symm
    case min =>
      obtain ⟨hm1, hm2⟩ := strandAt_minimum hji hjw hk
      have key : ∀ u ∈ Finset.Icc 1 (D.dir.getD j []).length,
          u ≠ pieceIndex (Sliced.layer D.word j) → u ≠ pieceIndex (Sliced.layer D.word j) + 1 →
          strandAt D i j u = strandAt D i j t →
          ∃ s ∈ Finset.Icc 1 (D.dir.getD i []).length, strandAt D i i s = strandAt D i j t := by
        intro u hu h h' hs
        rw [show (D.dir.getD j []).length = (D.dir.getD (j + 1) []).length + 2 by omega] at hu
        have hd := dropEnds_mem_Icc (by omega) (by omega) hu h h'
        refine next _ hd ?_
        rw [hm2 _ hd, shiftUp_dropEnds h h', hs]
      have hfree := (D.isCircleFree_take (show j + 1 < D.word.length by omega)).1
      rw [List.take_add_one, getElem?_pieces (by omega), Option.toList_some,
        isCircleFree_append] at hfree
      replace hfree := hfree.2.1 hk
      have hp := fun t ht => (D.isCircleFree_take hjw).2 t ht
      have hs := strandAt_pairingBelow hj hjw
      rw [lineCount_eq_length hjw] at hp
      generalize pairingBelow (D.pieces.take j) id = f at hp hs hfree
      dsimp only [pieceOfRow] at hfree
      by_cases h : t = pieceIndex (Sliced.layer D.word j)
      · exact key (f t) (hp t ht).1 (h ▸ (hp t ht).2.2.1) (h ▸ hfree) (hs t ht)
      by_cases h' : t = pieceIndex (Sliced.layer D.word j) + 1
      · refine key (f t) (hp t ht).1 (fun h => hfree ?_) (h' ▸ (hp t ht).2.2.1) (hs t ht)
        exact (congrArg f h).symm.trans ((hp t ht).2.1.trans h')
      exact key t ht h h' rfl

open Classical in
/-- **Every strand above a line has two ends on it**, also one that is given by a point above. -/
theorem card_strandAt_eq (hi : i < D.word.length) (hj : j ≤ i) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 (D.dir.getD j []).length) :
    (Finset.Icc 1 (D.dir.getD i []).length |>.filter
      (strandAt D i j t = strandAt D i i ·)).card = 2 := by
  obtain ⟨s, hs, h⟩ := exists_strandAt_eq hi hj ht
  obtain ⟨u, ⟨hu, hne, h'⟩, huniq⟩ := existsUnique_strandAt_eq hi hs
  refine Finset.card_eq_two.2 ⟨s, u, hne.symm, Finset.ext fun v => ?_⟩
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, ← h]
  constructor
  · rintro ⟨hv, h''⟩
    exact or_iff_not_imp_left.2 fun hvs => huniq v ⟨hv, hvs, h''.symm⟩
  · rintro (rfl | rfl)
    exacts [⟨hs, rfl⟩, ⟨hu, h'.symm⟩]

section Sums

variable {ι κ : Type} {e : ℕ → ι} {s : κ → ι} {T : Finset κ} {S S₂ : Finset ℕ} {m k c n : ℕ}

open Classical in
/-- If both strands of a crossing are counted `n` times, the values of a corner add up to `n` times
its Alexander grading. -/
theorem sum_cornerGrading (h : (T.filter (e c = s ·)).card = n)
    (h' : (T.filter (e (c + 1) = s ·)).card = n) (S : Finset ℕ) (q : Corner) :
    ∑ t ∈ T, cornerGrading e S c q (s t) = n * q.alexander S c := by
  simp only [cornerGrading, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, h, h', nsmul_eq_mul, Corner.alexander]
  ring

open Classical in
/-- If the strands above a minimum are counted `n` times, the values of a generator add up to `n`
times its Alexander grading. -/
theorem sum_minimumGrading : ∀ {c : ℕ} {S : Finset ℕ} {e : ℕ → ι},
    (∀ t ∈ Finset.Icc 1 m, (T.filter (e t = s ·)).card = n) → ∀ g : (minimumOver m k S₂ c S).Gen,
      ∑ t ∈ T, minimumGrading c S e g (s t) = n * (minimumOver m k S₂ c S).alexander g
  | 0, _, _, _, _ => by simp [minimumGrading, minimumOver, minimumOf]
  | 1, _, _, _, _ => by simp [minimumGrading, minimumOver, minimumOf]
  | i + 2, S, e, he, g => by
    obtain ⟨⟨⟨⟨x, P⟩, hP⟩, Q⟩, hQ⟩ := g
    have hm : i + 2 + 1 ≤ m := P.2.1.2
    have h : ∀ t ∈ Finset.Icc 1 m, (T.filter ((e ∘ Equiv.swap (i + 1) (i + 2)) t = s ·)).card = n :=
      fun t ht => he _ (swap_mem_Icc (by omega) (by omega) ht)
    have h' : ∀ t ∈ Finset.Icc 1 m, (T.filter ((e ∘ Equiv.swap (i + 1) (i + 2) ∘
        Equiv.swap (i + 2) (i + 2 + 1)) t = s ·)).card = n := fun t ht =>
      h _ (swap_mem_Icc (by omega) hm ht)
    refine Finset.sum_add_distrib.trans ((congrArg₂ (· + ·) (Finset.sum_add_distrib.trans
      (congrArg₂ (· + ·) (sum_minimumGrading h' x) (sum_cornerGrading (h' _ ?_) (h' _ ?_) _
        P.corner))) (sum_cornerGrading (h _ ?_) (h _ ?_) _ Q.corner)).trans ?_)
    on_goal 5 =>
      rw [← mul_add, ← mul_add]
      rfl
    all_goals exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

/-- The numbers of points on the lines above and below a piece. -/
theorem exists_length_eq {x : Elementary} (hc : HasPiece D j x c) :
    ∃ q r, c = q + 1 ∧ (D.dir.getD j []).length = q + x.ends true + r ∧
      (D.dir.getD (j + 1) []).length = q + x.ends false + r := by
  obtain ⟨h, rfl, rfl⟩ := hc
  obtain ⟨q, r, -, h2, h3, h4⟩ := exists_layer_eq (D := D) (j := j) (by omega)
  exact ⟨q, r, h2, h3, h4⟩

/-- The values of a corner of a crossing above a line add up to twice its Alexander grading. -/
theorem sum_cornerGrading_row {x : Elementary} (hc : HasPiece D j x c) (hx : x.ends false = 2)
    (hi : i < D.word.length) (hj : j + 1 ≤ i) (S : Finset ℕ) (q : Corner) :
    ∑ t ∈ Finset.Icc 1 (D.dir.getD i []).length,
      cornerGrading (strandAt D i (j + 1)) S c q (strandAt D i i t) = 2 * q.alexander S c := by
  obtain ⟨p, r, rfl, -, h⟩ := exists_length_eq hc
  exact sum_cornerGrading (card_strandAt_eq hi hj (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
    (card_strandAt_eq hi hj (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) _ _

/-- **The Alexander grading of the type D structure above a line is the sum of its values on the
strands**, each of which counts half at both of its ends. -/
theorem alexander_eq_sum {r : Bool} {X : DAOperations m k S 0 0 ∅} {a : X.Gen → ℕ → ℚ}
    (h : IsUpperProduct D i r j X a) (hi : i < D.word.length) (hj : j ≤ i) :
    m = (D.dir.getD j []).length ∧
      ∀ x, ∑ t ∈ Finset.Icc 1 (D.dir.getD i []).length, a x t = 2 * X.alexander x := by
  induction h with
  | top =>
    rw [show D.dir.getD 0 [] = [] by
      rw [← D.dir_boundary.1]
      cases D.dir <;> rfl]
    exact ⟨rfl, fun x => by simp [DAOperations.empty]⟩
  | positive hX hc h ih =>
    obtain ⟨rfl, hx⟩ := ih (by omega)
    obtain ⟨_, _, -, h2, h3⟩ := exists_length_eq hc
    exact ⟨h2.trans h3.symm, fun x => (Finset.sum_add_distrib.trans (congrArg₂ (· + ·)
      (sum_cornerGrading_row hc rfl hi hj _ _) (hx _))).trans (mul_add _ _ _).symm⟩
  | negative hX hc h ih =>
    obtain ⟨rfl, hx⟩ := ih (by omega)
    obtain ⟨_, _, -, h2, h3⟩ := exists_length_eq hc
    exact ⟨h2.trans h3.symm, fun x => (Finset.sum_add_distrib.trans (congrArg₂ (· + ·)
      ((Finset.sum_neg_distrib _).trans ((congrArg _ (sum_cornerGrading_row hc rfl hi hj _ _)).trans
        (mul_neg _ _).symm)) (hx _))).trans (mul_add _ _ _).symm⟩
  | maximum hX hc hup h ih =>
    obtain ⟨rfl, hx⟩ := ih (by omega)
    obtain ⟨q, r, rfl, h2, h3⟩ := exists_length_eq hc
    simp only [Elementary.ends] at h2 h3
    exact ⟨by omega, fun x => (hx _).trans (congrArg _ (zero_add _).symm)⟩
  | minimum hX hc hp h ih =>
    obtain ⟨rfl, hx⟩ := ih (by omega)
    obtain ⟨q, r, rfl, h2, h3⟩ := exists_length_eq hc
    obtain ⟨-, rfl⟩ := hp
    simp only [Elementary.ends] at h2 h3
    exact ⟨by omega, fun x => (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (sum_minimumGrading
      (fun t ht => card_strandAt_eq hi (by omega) ht) _) (hx _))).trans (mul_add _ _ _).symm⟩
  | reducedMinimum hX hc h ih =>
    obtain ⟨rfl, hx⟩ := ih (by omega)
    obtain ⟨q, r, rfl, h2, h3⟩ := exists_length_eq hc
    simp only [Elementary.ends] at h2 h3
    exact ⟨by omega, fun x => (hx _).trans (congrArg _ (zero_add _).symm)⟩

end Sums

end ComparisonTheorems.Strands
