/-
Sliding the points of a diagram along its moved segments.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Basic
import Canon.Lemmas.FloerLinks.SameLink.CrossParam

/-!
# Slides between positions

Two positions of the corners of one diagram at which every crossing has the same parameters on its
two segments have a map of the points that is affine on every segment.

## Main results

* `FloerLinks.InnerMoves.exists_slide`: the map.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

variable {E : DrawnDiagram} {T T' : Fin E.numEdges → ℝ × ℝ}

/-- Points with one place in the first position have one place in the second. -/
theorem lineMap_eq_of_crossings (hT : IsPosition E T) (h : ∀ (c : Fin E.numCrossings) (a b : ℝ),
      lineMap (T (E.overEdge c)) (T (E.succEdge (E.overEdge c))) a =
          lineMap (T (E.underEdge c)) (T (E.succEdge (E.underEdge c))) b →
        lineMap (T' (E.overEdge c)) (T' (E.succEdge (E.overEdge c))) a =
          lineMap (T' (E.underEdge c)) (T' (E.succEdge (E.underEdge c))) b)
    {e f : Fin E.numEdges} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (he : lineMap (T e) (T (E.succEdge e)) a = lineMap (T f) (T (E.succEdge f)) b) :
    lineMap (T' e) (T' (E.succEdge e)) a = lineMap (T' f) (T' (E.succEdge f)) b := by
  rcases eq_or_ne e f with rfl | hne
  · rw [lineMap_injective ℝ (fun h => succEdge_ne E e (hT.injective h).symm) he]
  rcases point_eq_cases (D := reposition E T hT) hne ha hb he with
      ⟨ha' | ha', hb' | hb'⟩ | ⟨c, ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩⟩
  iterate 4
    subst ha' hb'
    simp only [lineMap_apply_zero, lineMap_apply_one] at he ⊢
    exact congrArg T' (hT.injective he)
  · exact h c a b he
  · exact (h c b a he.symm).symm

/-- **Slides.**  When the crossings have the same parameters in both positions some map of the
points is affine on every segment. -/
theorem exists_slide (hT : IsPosition E T) (hT' : IsPosition E T') (h : ∀ (c : Fin E.numCrossings) (a b : ℝ),
      lineMap (T (E.overEdge c)) (T (E.succEdge (E.overEdge c))) a =
          lineMap (T (E.underEdge c)) (T (E.succEdge (E.underEdge c))) b ↔
        lineMap (T' (E.overEdge c)) (T' (E.succEdge (E.overEdge c))) a =
          lineMap (T' (E.underEdge c)) (T' (E.succEdge (E.underEdge c))) b) :
    ∃ s : ℝ × ℝ → ℝ × ℝ, SlidesTo (reposition E T hT) (reposition E T' hT') s ∧
      (∀ e, MapsTo s (movedSegment E T e) (movedSegment E T' e)) ∧
      ∀ e, ∀ a ∈ Icc (0 : ℝ) 1,
        s (lineMap (T e) (T (E.succEdge e)) a) = lineMap (T' e) (T' (E.succEdge e)) a := by
  classical
  set P : Fin E.numEdges → ℝ → ℝ × ℝ := fun e => lineMap (T e) (T (E.succEdge e))
  set Q : Fin E.numEdges → ℝ → ℝ × ℝ := fun e => lineMap (T' e) (T' (E.succEdge e))
  have hne : ∀ e, T e ≠ T (E.succEdge e) := fun e h => succEdge_ne E e (hT.injective h).symm
  set s : ℝ × ℝ → ℝ × ℝ := fun x => if hx : ∃ q : Fin E.numEdges × ℝ,
    q.2 ∈ Icc (0 : ℝ) 1 ∧ P q.1 q.2 = x then Q hx.choose.1 hx.choose.2 else x with hs
  have hval : ∀ e, ∀ a ∈ Icc (0 : ℝ) 1, s (P e a) = Q e a := fun e a ha => by
    have hx : ∃ q : Fin E.numEdges × ℝ, q.2 ∈ Icc (0 : ℝ) 1 ∧ P q.1 q.2 = P e a :=
      ⟨(e, a), ha, rfl⟩
    rw [hs]
    simp only [dif_pos hx]
    exact lineMap_eq_of_crossings hT (fun c a b => (h c a b).1) hx.choose_spec.1 ha
      hx.choose_spec.2
  have himg : ∀ e, MapsTo s (movedSegment E T e) (movedSegment E T' e) := fun e x hx => by
    rw [movedSegment, segment_eq_image_lineMap] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨a, ha, (hval e a ha).symm⟩
  refine ⟨s, ⟨?_, fun x hx => ?_⟩, himg, hval⟩
  · refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun e => ?_) fun e => ?_
    · change IsClosed (segment ℝ (T e) (T (E.succEdge e)))
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
    -- the parameter of a point on the segment
    set v := T (E.succEdge e) - T e with hv
    have hnv : v.1 * v.1 + v.2 * v.2 ≠ 0 := fun h0 => hne e (sub_eq_zero.1 (Prod.ext
      (mul_self_add_mul_self_eq_zero.1 h0).1 (mul_self_add_mul_self_eq_zero.1 h0).2 :
        v = 0)).symm
    refine ContinuousOn.congr (f := fun x : ℝ × ℝ => Q e
      (((x - T e).1 * v.1 + (x - T e).2 * v.2) / (v.1 * v.1 + v.2 * v.2))) ?_ fun x hx => ?_
    · exact (AffineMap.lineMap_continuous.comp (by fun_prop)).continuousOn
    · change x ∈ segment ℝ (T e) (T (E.succEdge e)) at hx
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rw [hval e a ha]
      congr 1
      have e₁ : lineMap (T e) (T (E.succEdge e)) a - T e = a • v := by
        rw [lineMap_apply_module', hv, add_sub_cancel_right]
      rw [e₁, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc,
        ← mul_add, mul_div_assoc, div_self hnv, mul_one]
  · obtain ⟨hx, hfree⟩ := hx
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    change x ∈ segment ℝ (T e) (T (E.succEdge e)) at he
    rw [segment_eq_image_lineMap] at he
    obtain ⟨a, ha, rfl⟩ := he
    refine ⟨mem_iUnion.2 ⟨e, himg e (lineMap_mem_segment ℝ _ _ ha)⟩, fun c hc => hfree c ?_⟩
    rw [hval e a ha] at hc
    have back : ∀ f, Q e a ∈ movedSegment E T' f → P e a ∈ movedSegment E T f := fun f hf => by
      rw [movedSegment, segment_eq_image_lineMap] at hf ⊢
      obtain ⟨b, hb, hb'⟩ := hf
      exact ⟨b, hb, lineMap_eq_of_crossings hT' (fun c a b => (h c a b).2) hb ha hb'⟩
    exact ⟨back _ hc.1, back _ hc.2⟩

end FloerLinks.InnerMoves

end
