/-
Legs with all colours moved across blocks with given colours.
-/
import Canon.Jacobi.ParallelStrands
import Canon.Lemmas.Jacobi.SlideApart

/-!
# Free legs and coloured blocks on parallel strands

Lift the legs of a diagram on one line to parallel strands, some with given strands and the others
to all strands.  The sum is the same when a free leg is moved across all the legs of a union of
components with given strands, as the diagrams with the free leg merged into these legs add up to
zero.  So it is the same for all shuffles of the given legs with the free ones that respect such
unions.

## Main definitions

* `Jacobi.ThinRing.liftSum`: the sum over the strands of the free legs.

## Main results

* `Jacobi.ThinRing.liftSum_slide`
* `Jacobi.ThinRing.liftSum_merge`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.ThinRing

open TangleDiagram TangleSpace

variable (k : Type*) [CommRing k] {n : ℕ}

open Classical in
/-- The strands of all legs with given ones on a set. -/
def colourings (G : TangleDiagram Unit) (fixed : Set G.L) (c : G.L → Fin n) :
    Finset (G.L → Fin n) :=
  Finset.univ.filter fun f => ∀ l ∈ fixed, f l = c l

/-- The sum over the strands of the free legs of the lifts of a diagram with its legs in a given
order. -/
def liftSum (G : TangleDiagram Unit) (fixed : Set G.L) (c : G.L → Fin n) (l : List G.L) :
    TangleSpace k (fun _ : Fin n => SiteKind.interval) :=
  ∑ f ∈ colourings G fixed c, of k _ ((G.setLegs () l).liftLegs f)

variable {k}

/-- The legs at a strand of a lift. -/
theorem legs_liftLegs_setLegs (G : TangleDiagram Unit) {l : List G.L} (h : l.Perm (G.legs ()))
    (f : G.L → Fin n) (j : Fin n) :
    ((G.setLegs () l).liftLegs f).legs j = l.filter fun x => f x = j := by
  change ((G.setLegs () l).legs ()).filter _ = _
  rw [setLegs_legs_self G h]
  rfl

/-- **A free leg passes a union of components with given strands.** -/
theorem liftSum_slide (G : TangleDiagram Unit) (fixed : Set G.L) (c : G.L → Fin n) (a : G.L)
    (l₁ r l₂ : List G.L) (hperm : (l₁ ++ a :: (r ++ l₂)).Perm (G.legs ())) (ha : a ∉ fixed)
    (P : Set (G.V ⊕ G.L)) (hP : ∀ x y, G.graph.Adj x y → x ∈ P → y ∈ P) (haP : Sum.inr a ∉ P)
    (hr : ∀ v, v ∈ r ↔ Sum.inr v ∈ P) (hfix : ∀ v ∈ r, v ∈ fixed) :
    liftSum k G fixed c (l₁ ++ a :: (r ++ l₂)) = liftSum k G fixed c (l₁ ++ r ++ a :: l₂) := by
  classical
  have hperm' : (l₁ ++ r ++ a :: l₂).Perm (G.legs ()) := by
    refine List.Perm.trans ?_ hperm
    rw [List.append_assoc]
    exact List.Perm.append_left l₁ List.perm_middle
  have har : a ∉ r := fun h => haP ((hr a).mp h)
  have hnd : r.Nodup := by
    have h1 := (List.nodup_append.mp (hperm.nodup_iff.mpr (G.legs_nodup ()))).2.1
    exact (List.nodup_append.mp (List.nodup_cons.mp h1).2).1
  set H := G.setLegs () (l₁ ++ r ++ a :: l₂)
  -- the diagrams with `a` merged do not depend on the strand of `a`
  have hindep : ∀ (f f' : G.L → Fin n) (q : G.L) (hq : q ≠ a), (∀ x, x ≠ a → f x = f' x) →
      of k (fun _ : Fin n => SiteKind.interval) ((H.liftLegs f).fuse q a hq) =
        of k _ ((H.liftLegs f').fuse q a hq) := by
    intro f f' q hq hff
    refine congrArg (of k _) (mk_legs_congr _ (funext fun j => ?_) ..)
    change ((H.legs ()).filter fun x => f x = j).filterMap _ =
      ((H.legs ()).filter fun x => f' x = j).filterMap _
    refine List.filterMap_filter.trans (Eq.trans ?_ List.filterMap_filter.symm)
    refine List.filterMap_congr fun x _ => ?_
    by_cases hx : x = a
    · have e : (if h : x ≠ a then some (⟨x, h⟩ : {l : G.L // l ≠ a}) else none) = none :=
        dif_neg (not_not.mpr hx)
      exact (ite_eq_right_iff.mpr fun _ => e).trans (ite_eq_right_iff.mpr fun _ => e).symm
    · rw [hff x hx]
      rfl
  -- one strand of `a`
  have hstep : ∀ f ∈ colourings G fixed c,
      of k (fun _ : Fin n => SiteKind.interval) ((G.setLegs () (l₁ ++ a :: (r ++ l₂))).liftLegs f)
        - of k _ (H.liftLegs f) =
      - ∑ q : {q : G.L // q ≠ a}, if Sum.inr q.1 ∈ P ∧ f a = c q.1 then
          of k _ ((H.liftLegs f).fuse q.1 a q.2) else 0 := by
    intro f hf
    have hcol : ∀ q ∈ r, f q = c q := fun q hq =>
      (Finset.mem_filter.mp hf).2 q (hfix q hq)
    let F : TangleDiagram (Fin n) := (G.setLegs () (l₁ ++ r ++ a :: l₂)).liftLegs f
    let i := f a
    let s₁ := l₁.filter fun x => f x = i
    let s := r.filter fun x => f x = i
    let s₂ := l₂.filter fun x => f x = i
    have hFi : F.legs i = s₁ ++ s ++ a :: s₂ := by
      have e : (l₁ ++ r ++ a :: l₂).filter (fun x => decide (f x = i)) = s₁ ++ s ++ a :: s₂ := by
        simp [s₁, s, s₂, i]
      exact (legs_liftLegs_setLegs G hperm' f i).trans e
    have hpi : (s₁ ++ a :: (s ++ s₂)).Perm (F.legs i) := by
      refine List.Perm.trans ?_ (List.Perm.of_eq hFi.symm)
      rw [List.append_assoc]
      exact List.Perm.append_left s₁ List.perm_middle.symm
    have e1 : F.setLegs i (s₁ ++ a :: (s ++ s₂)) =
        (G.setLegs () (l₁ ++ a :: (r ++ l₂))).liftLegs f := by
      refine mk_legs_congr _ (funext fun j => ?_) ..
      by_cases hj : j = i
      · subst hj
        have e : (l₁ ++ a :: (r ++ l₂)).filter (fun x => decide (f x = i)) =
            s₁ ++ a :: (s ++ s₂) := by
          simp [s₁, s, s₂, i]
        exact (setLegs_legs_self F hpi).trans
          (e.symm.trans (legs_liftLegs_setLegs G hperm f i).symm)
      · have e : (l₁ ++ r ++ a :: l₂).filter (fun x => decide (f x = j)) =
            (l₁ ++ a :: (r ++ l₂)).filter (fun x => decide (f x = j)) := by
          simp [show ¬ f a = j from fun h => hj h.symm]
        exact (setLegs_legs_of_ne F _ hj).trans ((legs_liftLegs_setLegs G hperm' f j).trans
          (e.trans (legs_liftLegs_setLegs G hperm f j).symm))
    have e2 : F.setLegs i (s₁ ++ s ++ a :: s₂) = F :=
      (congrArg (F.setLegs i) hFi.symm).trans (setLegs_self F i)
    have h := of_setLegs_slide (k := k) (κ := fun _ : Fin n => SiteKind.interval) F (s := i)
      (Or.inl rfl) a s s₂ s₁ hpi
    refine ((congrArg₂ (fun x y => of k _ x - of k _ y) e1 e2).symm.trans h).trans ?_
    congr 1
    have hfuse : ∀ (q : G.L) (hq : q ≠ a),
        F.fuseSetLegs i q a hq ((s₁ ++ s ++ s₂).filterMap (F.keepLeg a)) = F.fuse q a hq := by
      intro q hq
      have hm : (s₁ ++ s ++ s₂).filterMap (F.keepLeg a) = (F.fuse q a hq).legs i := by
        refine Eq.trans ?_ (congrArg (List.filterMap (F.keepLeg a)) hFi).symm
        exact List.filterMap_append.trans ((congrArg _
          (List.filterMap_cons_none (keepLeg_self F a)).symm).trans List.filterMap_append.symm)
      exact (congrArg ((F.fuse q a hq).setLegs i) hm).trans (setLegs_self _ _)
    refine (List.sum_toFinset _ (hnd.filter _)).symm.trans ?_
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun q _ => q.1) (fun q hq => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun q hq => ?_) fun q hq => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hqr := (hr _).mpr hq.1
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨hqr, (hcol _ hqr).trans hq.2.symm⟩
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq
      exact ⟨⟨q, fun e => har (e ▸ hq.1)⟩, by
        simpa using ⟨(hr _).mp hq.1, hq.2.symm.trans (hcol _ hq.1)⟩, rfl⟩
    · exact ((dif_pos q.2).trans (congrArg (of k _) (hfuse _ _))).symm
  -- the sum over the strands of `a`
  have hzero : ∑ f ∈ colourings G fixed c, ∑ q : {q : G.L // q ≠ a},
      (if Sum.inr q.1 ∈ P ∧ f a = c q.1 then
        of k (fun _ : Fin n => SiteKind.interval) ((H.liftLegs f).fuse q.1 a q.2) else 0) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f => Function.update f a (c a))
      (fun f hf => Finset.mem_image_of_mem _ hf)]
    refine Finset.sum_eq_zero fun g hg => ?_
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hg
    have hfib : (colourings G fixed c).filter (fun f => Function.update f a (c a) =
        Function.update f₀ a (c a)) = Finset.univ.image (Function.update f₀ a) := by
      ext f
      simp only [colourings, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨-, h⟩
        refine ⟨f a, funext fun x => ?_⟩
        by_cases hx : x = a
        · subst hx; simp
        · simpa [hx] using (congrFun h x).symm
      · rintro ⟨i, rfl⟩
        refine ⟨fun l hl => ?_, by simp⟩
        rw [Function.update_of_ne fun e : l = a => ha (e ▸ hl)]
        exact (Finset.mem_filter.mp hf₀).2 l hl
    rw [hfib, Finset.sum_image fun x _ y _ h => by simpa using congrFun h a, Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
      (sum_fuse_eq_zero_of_notMem (k := k) (κ := fun _ : Fin n => SiteKind.interval)
        (H.liftLegs f₀) a P hP haP)
    by_cases hq : Sum.inr q.1 ∈ P
    · simp only [hq, true_and, Function.update_self]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      exact (hindep _ _ _ _ fun x hx => Function.update_of_ne hx _ _).trans (if_pos hq).symm
    · simp only [hq, false_and, if_false, Finset.sum_const_zero]
      exact (if_neg hq).symm
  rw [liftSum, liftSum, ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hstep,
    Finset.sum_neg_distrib, hzero, neg_zero]

/-- Merging takes the entries not above the first entry of the second list first. -/
theorem merge_cons_eq {α : Type*} (key : α → ℝ) (a : α) (ys : List α) :
    ∀ P : List α, P.Pairwise (fun x y => key x ≤ key y) →
      P.merge (a :: ys) (fun x y => decide (key x ≤ key y)) =
        P.filter (fun x => decide (key x ≤ key a)) ++ a ::
          (P.filter fun x => decide (key a < key x)).merge ys
            (fun x y => decide (key x ≤ key y))
  | [], _ => by simp
  | p :: P, h => by
    rw [List.pairwise_cons] at h
    by_cases hp : key p ≤ key a
    · rw [List.cons_merge_cons, if_pos (by simpa using hp), merge_cons_eq key a ys P h.2,
        List.filter_cons_of_pos (by simpa using hp), List.filter_cons_of_neg (by simpa using hp),
        List.cons_append]
    · have hlt : ∀ x ∈ p :: P, key a < key x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact not_le.mp hp
        · exact (not_le.mp hp).trans_le (h.1 x hx)
      rw [List.cons_merge_cons, if_neg (by simpa using hp),
        List.filter_eq_nil_iff.mpr (fun x hx => by simpa using hlt x hx),
        List.filter_eq_self.mpr (fun x hx => by simpa using hlt x hx), List.nil_append]

/-- **Shuffles have one sum.**  The given legs, ordered by a key, are shuffled with the free legs
by the key; the sum is that of the given legs before the free ones, if above every value of the
key the given legs are those of a union of components. -/
theorem liftSum_merge (G : TangleDiagram Unit) (fixed : Set G.L) (c : G.L → Fin n)
    (key : G.L → ℝ) : ∀ (ys u P : List G.L), (u ++ P ++ ys).Perm (G.legs ()) →
      P.Pairwise (fun x y => key x ≤ key y) → (∀ x ∈ P, x ∈ fixed) → (∀ x ∈ ys, x ∉ fixed) →
      (∀ t : ℝ, ∃ Q : Set (G.V ⊕ G.L), (∀ x y, G.graph.Adj x y → x ∈ Q → y ∈ Q) ∧
        ∀ l, Sum.inr l ∈ Q ↔ l ∈ P ∧ t < key l) →
      liftSum k G fixed c (u ++ P.merge ys fun x y => decide (key x ≤ key y)) =
        liftSum k G fixed c (u ++ P ++ ys) := by
  intro ys
  induction ys with
  | nil => intro u P _ _ _ _ _; simp
  | cons a ys ih =>
    intro u P hperm hP hfix hfree hclosed
    set P₁ := P.filter fun x => decide (key x ≤ key a) with hP₁
    set P₂ := P.filter fun x => decide (key a < key x) with hP₂
    have hsplit : P = P₁ ++ P₂ := by
      have key' : ∀ R : List G.L, R.Pairwise (fun x y => key x ≤ key y) →
          R = R.filter (fun x => decide (key x ≤ key a)) ++
            R.filter (fun x => decide (key a < key x)) := by
        intro R hR
        induction R with
        | nil => rfl
        | cons p R ihR =>
          rw [List.pairwise_cons] at hR
          by_cases hp : key p ≤ key a
          · rw [List.filter_cons_of_pos (by simpa using hp),
              List.filter_cons_of_neg (by simpa using hp), List.cons_append, ← ihR hR.2]
          · have hlt : ∀ x ∈ p :: R, key a < key x := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact not_le.mp hp
              · exact (not_le.mp hp).trans_le (hR.1 x hx)
            rw [List.filter_eq_nil_iff.mpr (fun x hx => by simpa using hlt x hx),
              List.filter_eq_self.mpr (fun x hx => by simpa using hlt x hx), List.nil_append]
      exact key' P hP
    have haP : a ∉ P := fun h => hfree a List.mem_cons_self (hfix a h)
    have h1 : (u ++ P₁ ++ [a] ++ P₂ ++ ys).Perm (G.legs ()) := by
      refine List.Perm.trans ?_ hperm
      conv_rhs => rw [hsplit]
      simp only [List.append_assoc, List.singleton_append]
      exact ((List.perm_middle (a := a) (l₁ := P₂) (l₂ := ys)).symm.append_left P₁).append_left u
    rw [merge_cons_eq key a ys P hP, ← List.singleton_append, ← List.append_assoc,
      ← List.append_assoc]
    rw [ih (u ++ P₁ ++ [a]) P₂ h1 (hP.filter _)
      (fun x hx => hfix x (List.mem_filter.mp hx).1)
      (fun x hx => hfree x (List.mem_cons_of_mem _ hx))
      (fun t => by
        obtain ⟨Q, hQ, hQP⟩ := hclosed (max (key a) t)
        exact ⟨Q, hQ, fun l => by
          rw [hQP, hP₂, List.mem_filter, decide_eq_true_eq, max_lt_iff, and_assoc]⟩)]
    obtain ⟨Q, hQ, hQP⟩ := hclosed (key a)
    have hmem : ∀ v, v ∈ P₂ ↔ Sum.inr v ∈ Q := fun v => by
      rw [hQP, hP₂, List.mem_filter, decide_eq_true_eq]
    have h2 : ((u ++ P₁) ++ a :: (P₂ ++ ys)).Perm (G.legs ()) := by simpa using h1
    have hs := liftSum_slide (k := k) G fixed c a (u ++ P₁) P₂ ys h2 (hfree a List.mem_cons_self)
      Q hQ (fun h => haP ((hQP a).mp h).1) hmem (fun v hv => hfix v (List.mem_filter.mp hv).1)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hs ⊢
    rw [hs]
    conv_rhs => rw [hsplit]
    simp only [List.append_assoc]

end Jacobi.ThinRing

end
