/-
Links on which the closure of a braid word is drawn.
-/
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Diagram.Layout.Numbered
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.BraidedPosition
import Canon.Lemmas.FloerLinks.Picture.DrawnMarking
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidDrawingCode

/-!
# Links on which the closure of a braid word is drawn

A link on which the drawn closure of a braid word is drawn has one component for each cycle of
the word, and is carried to the closed braid of the word so that the component through each
position at the top of the word keeps that position.

## Main results

* `FloerLinks.SphereLoops.card_eq_of_draws`: the number of components.
* `FloerLinks.SphereLoops.exists_isotopy_of_draws`: the isotopy from the closed braid.
-/

open Set GlFoam GlFoam.BraidDrawing FoamCat FoamCat.DrawingCode Braid Knot
open scoped Manifold

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {r m n : ℕ} {w : List (Fin (r - 1) × Bool)} {L : Link (𝓡 3) E₃ n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {comp : Fin (diagram w).numEdges → Fin n}
  {u : Fin (diagram w).numEdges → ℝ → ℝ} {f : Fin m → Fin r} {C : Link (𝓡 3) E₃ m}

/-- The segment that starts at the top of a position. -/
abbrev topSeg (w : List (Fin (r - 1) × Bool)) (p : Fin r) : Fin (diagram w).numEdges :=
  seg w ⟨0, by simp only [turn]; omega⟩ p

/-- The position of a strand at the start of the segments of an index. -/
abbrev segPos (w : List (Fin (r - 1) × Bool)) (j : ℕ) : Equiv.Perm (Fin r) :=
  posAt w (min ((j + 1) / 2) w.length)

/-- The segments of the strand that starts at a position: what follows them. -/
theorem follows_segPos (j : Fin (turn w)) (s : Fin r) :
    (diagram w).Follows (seg w j (segPos w j s))
      (seg w (next w j) (if j.1 + 1 = turn w then strandPerm w s else segPos w (j.1 + 1) s)) := by
  have hj : j.1 < 2 * w.length + 5 := j.isLt
  rw [follows_seg_iff]
  congr 1
  rcases Nat.lt_or_ge j.1 (2 * w.length) with hlt | hge
  · rw [if_neg (by simp only [turn]; omega)]
    rcases Nat.even_or_odd' j.1 with ⟨c, hc | hc⟩
    · have hcW : c < w.length := by omega
      have e := posAt_succ w ⟨c, hcW⟩
      simp only [segPos, hc, show (2 * c + 1) / 2 = c by omega,
        show (2 * c + 1 + 1) / 2 = c + 1 by omega, min_eq_left hcW.le,
        min_eq_left (show c + 1 ≤ w.length by omega)]
      rw [show posAt w (c + 1) = BraidGroup.adjSwap r (w.get ⟨c, hcW⟩).1 * posAt w c from e,
        Equiv.Perm.mul_apply, BraidDrawing.shift, dif_pos ⟨by omega, by omega⟩]
      simp
    · simp only [segPos, hc, show (2 * c + 1 + 1) / 2 = c + 1 by omega,
        show (2 * c + 1 + 1 + 1) / 2 = c + 1 by omega]
      rw [shift_eq_self w (fun d => by omega)]
  · rw [shift_eq_self w (fun d => by have := d.isLt; omega)]
    simp only [segPos, min_eq_right (show w.length ≤ (j.1 + 1) / 2 by omega),
      min_eq_right (show w.length ≤ (j.1 + 1 + 1) / 2 by omega), posAt_length, ite_self]

variable (H : IsTracing (diagram w) L h comp u)
include H

/-- Following segments lie on one component. -/
theorem comp_eq_of_follows {e e' : Fin (diagram w).numEdges} (he : (diagram w).Follows e e') :
    comp e' = comp e :=
  (L.injective (H.next e e' he)).1

/-- All segments of a strand lie on the component of its top. -/
theorem comp_segPos (s : Fin r) : ∀ (j : ℕ) (hj : j < turn w),
    comp (seg w ⟨j, hj⟩ (segPos w j s)) = comp (topSeg w s) := by
  intro j
  induction j with
  | zero =>
    intro hj
    simp [segPos, topSeg, posAt]
  | succ j ih =>
    intro hj
    have hj' : j < turn w := by omega
    have e := comp_eq_of_follows H (follows_segPos (w := w) ⟨j, hj'⟩ s)
    rw [if_neg (by simp only; omega), show next w ⟨j, hj'⟩ = ⟨j + 1, hj⟩ from
      Fin.ext (next_val w (by simp only [turn] at hj; simp only; omega))] at e
    exact e.trans (ih hj')

/-- The slots of one cycle lie on one component. -/
theorem comp_topSeg_of_sameCycle {s t : Fin r} (hst : (strandPerm w).SameCycle s t) :
    comp (topSeg w t) = comp (topSeg w s) := by
  have hstep : ∀ s, comp (topSeg w (strandPerm w s)) = comp (topSeg w s) := fun s => by
    have hl : 2 * w.length + 4 < turn w := by simp only [turn]; omega
    have e := comp_eq_of_follows H (follows_segPos (w := w) ⟨_, hl⟩ s)
    rw [if_pos (by simp only [turn]), show next w ⟨_, hl⟩ = ⟨0, _⟩ from
      Fin.ext (next_last w rfl)] at e
    exact e.trans (comp_segPos H s _ hl)
  obtain ⟨k, rfl⟩ := hst.exists_nat_pow_eq
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hstep]
    exact ih ⟨k, by simp⟩

/-- Two positions on one component lie in one cycle. -/
theorem sameCycle_of_comp_eq {p q : Fin r} (hpq : comp (topSeg w p) = comp (topSeg w q)) :
    (strandPerm w).SameCycle p q := by
  -- what follows the top of `p` belongs to strands of its cycle
  have horbit : ∀ k, ∃ (j : Fin (turn w)) (s : Fin r), (strandPerm w).SameCycle p s ∧
      (diagram w).succEdge^[k] (topSeg w p) = seg w j (segPos w j s) := by
    intro k
    induction k with
    | zero => exact ⟨⟨0, by simp only [turn]; omega⟩, p, .refl _ _,
        by simp [segPos, topSeg, posAt]⟩
    | succ k ih =>
      obtain ⟨j, s, hs, he⟩ := ih
      have e := (diagram w).follows_iff.1 (follows_segPos (w := w) j s)
      rw [← he, ← Function.iterate_succ_apply' (diagram w).succEdge] at e
      rw [e]
      split_ifs with hlast
      · exact ⟨next w j, strandPerm w s, hs.trans ⟨1, by simp⟩, by
          simp [segPos, posAt, show (next w j).1 = 0 by simp [next, hlast]]⟩
      · have hv : (next w j).1 = j.1 + 1 :=
          next_val w (by have := j.isLt; simp only [turn] at this hlast ⊢; omega)
        exact ⟨next w j, s, hs, by rw [hv]⟩
  obtain ⟨k, hk⟩ := (diagram w).exists_iterate_succEdge (topSeg w p)
  obtain ⟨T, -, hT, hend, hcov⟩ :=
    H.exists_walk (topSeg w p) (i := comp (topSeg w p)) (t := u (topSeg w p) 0) rfl (k + 1)
  rw [hk] at hend
  obtain ⟨-, z, hz⟩ := L.injective hend
  have hTpos := hT k.succ_pos
  have hperiod : 2 * Real.pi ≤ T := by
    have hz1 : (1 : ℤ) ≤ z := by
      by_contra hz0
      have : (z : ℝ) ≤ 0 := by exact_mod_cast (by omega : z ≤ 0)
      nlinarith [Real.pi_pos]
    have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    nlinarith [Real.pi_pos]
  -- the middle of a closing segment of `q` is met on the way
  set b := seg w ⟨2 * w.length + 1, by simp only [turn]; omega⟩ (segPos w (2 * w.length + 1) q)
    with hb
  have hplain : (diagram w).IsPlain b :=
    (isPlain_seg_iff w _ _).2 fun c hc => absurd hc (by have := c.isLt; simp only; omega)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbcomp : comp b = comp (topSeg w p) := (comp_segPos H q _ _).trans hpq.symm
  obtain ⟨l, hl⟩ :=
    Reidemeister.exists_int_sub_mem_Ico Real.two_pi_pos (u b (1 / 2) - u (topSeg w p) 0)
  obtain ⟨i, -, s, hs, he⟩ := hcov (u b (1 / 2) - l * (2 * Real.pi))
    ⟨by linarith [hl.1], by linarith [hl.2]⟩
  rw [(L.periodic _).sub_int_mul_eq l, ← hbcomp] at he
  obtain ⟨j, t, ht, hseg⟩ := horbit i
  have heq : AffineMap.lineMap ((diagram w).tail b) ((diagram w).head b) (1 / 2 : ℝ) =
      AffineMap.lineMap ((diagram w).tail ((diagram w).succEdge^[i] (topSeg w p)))
        ((diagram w).head ((diagram w).succEdge^[i] (topSeg w p))) s :=
    h.injective (by rw [← H.proj _ _ hhalf, ← H.proj _ _ hs, he])
  have heb : (diagram w).succEdge^[i] (topSeg w p) = b := by
    by_contra hne
    have hmem := ((diagram w).meet b _ (Ne.symm hne)
      (fun c => ⟨fun h => (hplain c).1 h.1, fun h => (hplain c).2 h.2⟩)
      (a := AffineMap.lineMap ((diagram w).tail b) ((diagram w).head b) (1 / 2 : ℝ))
      ⟨by rw [segment_eq_image_lineMap]; exact ⟨_, hhalf, rfl⟩,
        by rw [heq, segment_eq_image_lineMap]; exact ⟨_, hs, rfl⟩⟩).1
    have inj := AffineMap.lineMap_injective ℝ ((diagram w).tail_ne_head b)
    rcases hmem with h0 | h0
    · have := inj (h0.trans (AffineMap.lineMap_apply_zero _ _).symm); norm_num at this
    · have := inj (h0.trans (AffineMap.lineMap_apply_one _ _).symm); norm_num at this
  obtain ⟨hjq, hpos⟩ := seg_inj w (hseg.symm.trans (heb.trans hb))
  subst hjq
  exact (segPos w _).injective hpos ▸ ht

/-- The components of the closed braid are those of the link, through the same positions. -/
theorem exists_componentEquiv (hC : IsClosedBraidFrom w f C) :
    ∃ σ : Fin m ≃ Fin n, ∀ c, σ c = comp (topSeg w (f c)) := by
  refine ⟨Equiv.ofBijective _ ⟨fun c c' hc => ?_, fun i => ?_⟩, fun c => rfl⟩
  · exact (hC.1 (f c')).unique (sameCycle_of_comp_eq H hc) (.refl _ _)
  · obtain ⟨e, s, hs, he⟩ := H.cover i 0
    obtain ⟨j, p, rfl⟩ := exists_seg w e
    obtain ⟨a, rfl⟩ := (segPos w j).surjective p
    obtain ⟨c, hc, -⟩ := hC.1 a
    exact ⟨c, (comp_topSeg_of_sameCycle H hc).symm.trans
      ((comp_segPos H a j.1 j.isLt).symm.trans (L.injective he).1.symm)⟩

omit H

/-- **A link on which the closure is drawn has a component for each cycle.** -/
theorem card_eq_of_draws (hC : IsClosedBraidFrom w f C) (hL : Draws (diagram w) L h) : n = m := by
  obtain ⟨comp, u, H⟩ := exists_isTracing hL
  obtain ⟨σ, -⟩ := exists_componentEquiv H hC
  simpa using (Fintype.card_congr σ).symm

/-- The arcs of the drawn closure are the arcs of the closure diagram. -/
theorem closureDiagram_edge_of_arcTo (c c' : Fin w.length) (l l' : Bool)
    (harc : (diagram w).ArcTo
      (bif l then (diagram w).leftStrand c else (diagram w).rightStrand c)
      (bif l' then (diagram w).leftStrand c' else (diagram w).rightStrand c')) :
    (closureDiagram w).edge (c, 1 + bif l then 2 else 3) = (c', 1 + bif l' then 0 else 1) := by
  obtain ⟨p, q, hs, hq, ht, hpv, hqv⟩ := out_position w c l
  obtain ⟨p', q', hs', -, -, hpv', -⟩ := out_position w c' l'
  have hn := isCyclicNext_nextLetterAt w ht
  have hto := arcTo_next w hq hn
  rw [← hs] at hto
  have hsame : seg w ⟨2 * c'.1, _⟩ p' = seg w ⟨2 * (nextLetterAt w q.1 c).1, _⟩ q :=
    hs'.symm.trans ((((diagram w).arcTo_iff (c, l) _).1 harc).trans
      (((diagram w).arcTo_iff (c, l) _).1 hto).symm)
  obtain ⟨hj, rfl⟩ := seg_inj w hsame
  obtain rfl : c' = nextLetterAt w p'.1 c := Fin.ext (by
    have hj' : 2 * c'.1 = 2 * (nextLetterAt w p'.1 c).1 := congrArg Fin.val hj
    omega)
  refine Eq.trans ?_ ((closureEdge_below ht hn).trans ?_)
  · change closureEdge w _ = closureEdge w _
    congr 2
    unfold dartAt
    cases l <;> simp only [cond_true, cond_false, add_zero] at hqv ⊢ <;> split_ifs <;>
      first | rfl | omega
  · congr 1
    unfold dartAt
    cases l' <;> simp only [cond_true, cond_false, add_zero] at hpv' ⊢ <;> split_ifs <;>
      first | rfl | (exfalso; assumption) |
        exact absurd (hpv'.symm.trans ‹_›) (Nat.succ_ne_self _)

/-- **A drawn closure is the closed braid.**  The isotopy takes the component of the closed braid
that starts in a slot to the component of the link over the top of that position. -/
theorem exists_isotopy_of_draws {L : Link (𝓡 3) E₃ m} (hC : IsClosedBraidFrom w f C)
    (hL : Draws (diagram w) L h) :
    ∃ g : Link.Isotopy C L, ∀ (c i : Fin m) (θ : ℝ),
      planeProj (L i θ) = h (node w 0 (f c)) → g.endPerm c = i := by
  obtain ⟨P, hP⟩ := hL.2.1
  obtain ⟨comp, u, H⟩ := exists_isTracing hL
  obtain ⟨σ, hσ⟩ := exists_componentEquiv H hC
  have hm := Picture.isMarking_of_isTracing H hP (P := closureDiagram w)
    (o := closureOrientation w) (Equiv.refl _) (fun _ => 1) (fun c => ⟨rfl, rfl⟩)
    (fun c => by
      refine Iff.trans ?_ (isPositive_iff w c).symm
      show ((decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get c).2) = true) ↔ _
      cases (w.get c).2 <;> simp)
    closureDiagram_edge_of_arcTo (ncard_plainComponents w).symm
  have hiso : C.IsotopicB (L.reindex σ) := by
    refine (hC.isMarking hC.isProjectionOf_planeDiagram).isotopicB hm
      ⟨C, Link.IsotopicB.refl C, hC.isProjectionOf_planeDiagram⟩
      ⟨L, Link.IsotopicB.refl L, hP⟩ fun d => ?_
    obtain ⟨c, i⟩ := d
    rw [hσ]
    dsimp only [IsClosedBraidFrom.dartComp]
    refine (comp_topSeg_of_sameCycle H (s := f (hC.baseOf (dartSlot w (c, i))))
      ⟨hC.turnOf (dartSlot w (c, i)), hC.zpow_turnOf _⟩).symm.trans ?_
    refine (comp_segPos H (dartSlot w (c, i)) (2 * c.1) (by
      have : c.1 < w.length := c.isLt; simp only [turn]; omega)).symm.trans ?_
    have hpos : segPos w (2 * c.1) (dartSlot w (c, i)) = dartAbove w (c, i) := by
      simp only [segPos, show (2 * c.1 + 1) / 2 = c.1 by omega,
        min_eq_left (le_of_lt (show c.1 < w.length from c.isLt))]
      exact posAt_dartSlot w c i
    rw [hpos]
    refine congrArg comp ?_
    have key : ∀ a : ZMod 4, decide (a - 1 = 0 ∨ a - 1 = 2) = decide (a = 1 ∨ a = 3) := by decide
    simp only [Picture.dartSide, key, DrawnDiagram.strand]
    by_cases hi : i = 1 ∨ i = 3
    · rw [decide_eq_true hi, cond_true]
      refine Eq.trans ?_ (leftStrand_eq w c).symm
      exact congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext (dartAbove_val_of_odd w c hi)))
    · rw [decide_eq_false hi, cond_false]
      refine Eq.trans ?_ (rightStrand_eq w c).symm
      exact congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext (dartAbove_val_of_even w c hi)))
  obtain ⟨g, hg⟩ := Link.exists_isotopy_endPerm hiso
  refine ⟨g, fun c i θ hθ => ?_⟩
  rw [hg c, hσ c]
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have htail : (diagram w).tail (topSeg w (f c)) = node w 0 (f c) := by
    simp [diagram, seg, BraidDrawing.tail]
  have heq : L (comp (topSeg w (f c))) (u (topSeg w (f c)) 0) = L i θ := by
    by_contra hne
    obtain ⟨d, -, hd, -⟩ := H.exists_crossing_of_isDouble hzero
      ⟨mem_iUnion.2 ⟨_, _, rfl⟩, L i θ, mem_iUnion.2 ⟨_, _, rfl⟩, Ne.symm hne, by
        rw [hθ, H.proj _ _ hzero, AffineMap.lineMap_apply_zero, htail]⟩
    exact lt_irrefl _ hd.1
  exact (L.injective heq).1

end FloerLinks.SphereLoops
