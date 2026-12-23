/-
Lines in the order of a simply connected one-manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafAutomorphism

/-!
# Lines in leaf orders

A line is a set of comparable points without gaps.  Who goes from a line to a point beyond its upper
end passes a certain first point after the line.  Hence a group of automorphisms without common
fixed point keeps at most one line.

## Main definitions

* `LeafOrder.IsLine J`: the set `J` is a line.
* `LeafOrder.IsExit J x l`: the point `l` is the first one after the line `J` on the way to `x`.

## Main statements

* `LeafOrder.exists_isExit`, `LeafOrder.IsExit.unique`: there is exactly one such point.
* `LeafOrder.eq_of_invariant`: a group without fixed point keeps at most one line.
-/

namespace FurtherProofs.GraphManifold.LeafOrder

universe u

variable {L : Type u} [PartialOrder L] {J J' : Set L} {i j l l' m p q t x y z w : L}

/-- The set `J` is a line: its points are comparable and there are no gaps. -/
structure IsLine (J : Set L) : Prop where
  nonempty : J.Nonempty
  ordConnected : J.OrdConnected
  cmp : ∀ x ∈ J, ∀ y ∈ J, Cmp x y

/-- The point `l` is the first one above the line `J` on the way to `x`. -/
structure IsExit (J : Set L) (x l : L) : Prop where
  le : ∀ j ∈ J, j ≤ l
  eq_of_le : ∀ w, (∀ j ∈ J, j ≤ w) → w ≤ l → w = l
  eq_or_above : x = l ∨ Above l x

theorem IsLine.dual (hJ : IsLine J) : IsLine (OrderDual.ofDual ⁻¹' J) :=
  ⟨hJ.nonempty, hJ.ordConnected.dual, fun x hx y hy => (hJ.cmp x hx y hy).symm⟩

theorem eq_or_above_of_le (h : l ≤ x) : x = l ∨ Above l x :=
  h.eq_or_lt.imp Eq.symm above_of_lt

variable [IsLeafOrder L]

/-- A point beyond the upper end of a line is not below the first point after it. -/
theorem IsExit.eq_of_above (hJ : IsLine J) (hmax : ∀ j ∈ J, ∃ i ∈ J, j < i) (h : IsExit J x l)
    (hy : ∀ j ∈ J, Above j y) (hyl : y ≤ l) : y = l := by
  by_contra hne
  obtain ⟨i, hi⟩ := hJ.nonempty
  obtain ⟨j, hj, hij⟩ := hmax i hi
  obtain ⟨z, hz, hyz, hiz⟩ := IsLeafOrder.exists_ge_ge (hyl.lt_of_ne hne) (hij.trans_le (h.le j hj))
  refine hz.ne (h.eq_of_le z (fun k hk => ?_) hz.le)
  rcases hJ.cmp k hk i hi with hki | hik
  · exact hki.trans hiz
  · refine (cmp_of_mem_Icc ⟨hik, h.le k hk⟩ ⟨hiz, hz.le⟩).resolve_right fun hzk => ?_
    exact not_above_of_le (hyz.trans hzk) (hy k hk)

/-- Who goes from a line to a point beyond its upper end passes a first point after the line. -/
theorem exists_isExit (hJ : IsLine J) (hmax : ∀ j ∈ J, ∃ i ∈ J, j < i) (hx : ∀ j ∈ J, Above j x) :
    ∃ l, IsExit J x l := by
  by_contra! hno
  obtain ⟨i, hi⟩ := hJ.nonempty
  suffices h : ∀ w, Relation.ReflTransGen Cmp x w → (∀ j ∈ J, Above j w) ∧ ∀ l, ¬ IsExit J w l from
    not_above_self ((h i (IsLeafOrder.joined x i)).1 i hi)
  intro w hw
  induction hw with
  | refl => exact ⟨hx, hno⟩
  | @tail v w _ h ih =>
    obtain ⟨hv, hno'⟩ := ih
    rcases h with h | h
    · refine ⟨fun j hj => (hv j hj).mono h, fun l hl => hno' l ⟨hl.le, hl.eq_of_le, ?_⟩⟩
      by_contra! hne
      refine hne.1 (hl.eq_of_above hJ hmax hv ?_)
      rcases hl.eq_or_above with rfl | hl'
      exacts [h, (le_and_lt_of_cmp (.inl h) hne.2 hl').1]
    · refine ⟨fun j hj => ?_, fun l hl => hno' l ⟨hl.le, hl.eq_of_le, ?_⟩⟩
      · by_contra hjw
        have hjv := (le_and_lt_of_cmp (.inl h) hjw (hv j hj)).2
        obtain ⟨s, hs, hsup⟩ := exists_sup (S := J ∩ Set.Icc j v) (x := j) (y := v)
          ⟨j, hj, le_rfl, hjv.le⟩ Set.inter_subset_right
        refine hno' s ⟨fun k hk => ?_, fun w hw hws => ?_, eq_or_above_of_le hs.2⟩
        · rcases hJ.cmp k hk j hj with hkj | hjk
          · exact hkj.trans hs.1
          · refine (hsup s hs).1 le_rfl k ⟨hk, hjk, ?_⟩
            exact (le_and_lt_of_cmp (.inl hjv.le) (not_above_of_le hjk) (hv k hk)).2.le
        · exact hws.antisymm ((hsup w ⟨hw j hj, hws.trans hs.2⟩).2 fun a ha => hw a ha.1)
      · rcases hl.eq_or_above with rfl | hl'
        exacts [eq_or_above_of_le h, .inr (hl'.mono h)]

/-- The first point after the line is determined. -/
theorem IsExit.unique (hJ : IsLine J) (h : IsExit J x l) (h' : IsExit J x l') : l = l' := by
  obtain ⟨i, hi⟩ := hJ.nonempty
  have key {l l'} (h : IsExit J x l) (h' : IsExit J x l') : ¬ Above l l' := fun hl => by
    have hlt := le_and_lt_of_cmp (.inl (h'.le i hi)) (not_above_of_le (h.le i hi)) hl
    exact hlt.2.ne (h'.eq_of_le l h.le hlt.2.le)
  by_contra hne
  rcases h.eq_or_above with rfl | hx
  · exact key h' h (h'.eq_or_above.resolve_left hne)
  rcases h'.eq_or_above with rfl | hx'
  · exact key h h' hx
  exact key h' h ((above_iff_of_below ⟨Ne.symm hne, key h h'⟩ hx).1 hx')

/-- The first point after a line is the same on the way to all points of another line. -/
theorem IsExit.of_mem (hJ : IsLine J) (hmax : ∀ j ∈ J, ∃ i ∈ J, j < i) (h : IsExit J x l)
    (hy : ∀ j ∈ J, Above j y) (hxy : Cmp x y) : IsExit J y l := by
  refine ⟨h.le, h.eq_of_le, ?_⟩
  by_contra! hne
  refine hne.1 (h.eq_of_above hJ hmax hy ?_)
  rcases h.eq_or_above with rfl | hx
  · exact hxy.resolve_left fun h => by simpa [hne] using eq_or_above_of_le h
  · exact (le_and_lt_of_cmp hxy.symm hne.2 hx).1

theorem IsExit.map (g : L ≃o L) (hJ : ∀ x, g x ∈ J ↔ x ∈ J) (h : IsExit J x l) :
    IsExit J (g x) (g l) := by
  refine ⟨fun j hj => ?_, fun w hw hwl => ?_, h.eq_or_above.imp (congrArg g) (above_map g).2⟩
  · obtain ⟨j, rfl⟩ := g.surjective j
    exact g.monotone (h.le j ((hJ j).1 hj))
  · obtain ⟨w, rfl⟩ := g.surjective w
    refine congrArg g (h.eq_of_le w (fun j hj => ?_) (g.le_iff_le.1 hwl))
    exact g.le_iff_le.1 (hw _ ((hJ j).2 hj))

/-! ### Invariant lines -/

variable {ι : Type*} {f : ι → L ≃o L}

/-- A bounded invariant part of an invariant line gives a fixed point. -/
theorem exists_fixed_of_bounded (hJ : IsLine J) (hfJ : ∀ i x, f i x ∈ J ↔ x ∈ J) {K : Set L}
    (hK : K ⊆ J) (hne : K.Nonempty) (hfK : ∀ i x, f i x ∈ K ↔ x ∈ K) {b : L} (hb : b ∈ J)
    (hbK : ∀ k ∈ K, k ≤ b) : ∃ s ∈ J, ∀ i, f i s = s := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨s, hs, hsup⟩ := exists_sup (S := K ∩ Set.Icc a b) (x := a) (y := b)
    ⟨a, ha, le_rfl, hbK a ha⟩ Set.inter_subset_right
  have hle : ∀ k ∈ K, k ≤ s := fun k hk => by
    rcases hJ.cmp k (hK hk) a (hK ha) with h | h
    exacts [h.trans hs.1, (hsup s hs).1 le_rfl k ⟨hk, h, hbK k hk⟩]
  have hmin : ∀ t ∈ J, (∀ k ∈ K, k ≤ t) → s ≤ t := fun t ht h => by
    rcases hJ.cmp t ht b hb with h' | h'
    exacts [(hsup t ⟨h a ha, h'⟩).2 fun k hk => h k hk.1, hs.2.trans h']
  have hsJ : s ∈ J := hJ.ordConnected.out (hK ha) hb hs
  refine ⟨s, hsJ, fun i => le_antisymm ?_ (hmin _ ((hfJ i s).2 hsJ) fun k hk => ?_)⟩
  · refine (f i).le_symm_apply.1 (hmin _ ((hfJ i _).1 (by simpa using hsJ)) fun k hk => ?_)
    exact (f i).le_symm_apply.2 (hle _ ((hfK i k).2 hk))
  · obtain ⟨k, rfl⟩ := (f i).surjective k
    exact (f i).monotone (hle k ((hfK i k).1 hk))

/-- An invariant line without fixed point has no greatest point. -/
theorem exists_gt_of_invariant (hJ : IsLine J) (hfJ : ∀ i x, f i x ∈ J ↔ x ∈ J)
    (hno : ¬ ∃ s, ∀ i, f i s = s) (hj : j ∈ J) : ∃ i ∈ J, j < i := by
  by_contra! h
  have hle : ∀ k ∈ J, k ≤ j := fun k hk => (hJ.cmp k hk j hj).elim id fun hjk =>
    hjk.eq_or_lt.elim (fun h => h.ge) fun h' => absurd h' (h k hk)
  obtain ⟨s, -, hs⟩ := exists_fixed_of_bounded hJ hfJ subset_rfl hJ.nonempty hfJ hj hle
  exact hno ⟨s, hs⟩

/-- If an invariant line lies above another one, the first point after the latter is fixed. -/
theorem exists_fixed_of_above (hJ : IsLine J) (hJ' : IsLine J') (hfJ : ∀ i x, f i x ∈ J ↔ x ∈ J)
    (hfJ' : ∀ i x, f i x ∈ J' ↔ x ∈ J') (h : ∀ j ∈ J, ∀ x ∈ J', Above j x) :
    ∃ s, ∀ i, f i s = s := by
  by_contra hno
  have hmax : ∀ j ∈ J, ∃ i ∈ J, j < i := fun j hj => exists_gt_of_invariant hJ hfJ hno hj
  obtain ⟨x, hx⟩ := hJ'.nonempty
  obtain ⟨l, hl⟩ := exists_isExit hJ hmax fun j hj => h j hj x hx
  refine hno ⟨l, fun i => ((hl.map (f i) (hfJ i)).of_mem hJ hmax (h · · x hx) ?_).unique hJ hl⟩
  exact hJ'.cmp _ ((hfJ' i x).2 hx) x hx

/-- An invariant line without fixed point is contained in all invariant lines that it meets. -/
theorem subset_of_invariant (hJ : IsLine J) (hJ' : IsLine J') (hfJ : ∀ i x, f i x ∈ J ↔ x ∈ J)
    (hfJ' : ∀ i x, f i x ∈ J' ↔ x ∈ J') (hno : ¬ ∃ s ∈ J, ∀ i, f i s = s) (hx : x ∈ J)
    (hx' : x ∈ J') : J ⊆ J' := by
  by_contra h
  obtain ⟨j, hj, hj'⟩ := Set.not_subset.1 h
  have hcut {k l} (hk : k ∈ J') (hl : l ∈ J') (h₁ : k ≤ j) (h₂ : j ≤ l) : False :=
    hj' (hJ'.ordConnected.out hk hl ⟨h₁, h₂⟩)
  rcases hJ.cmp x hx j hj with h | h
  · exact hno (exists_fixed_of_bounded hJ hfJ (K := J ∩ J') Set.inter_subset_left
      ⟨x, hx, hx'⟩ (fun i x => and_congr (hfJ i x) (hfJ' i x)) hj fun k hk =>
        (hJ.cmp k hk.1 j hj).resolve_right (hcut hx' hk.2 h))
  · have hK (i y) : f i y ∈ {i ∈ J | ∀ k ∈ J ∩ J', i ≤ k} ↔
        y ∈ {i ∈ J | ∀ k ∈ J ∩ J', i ≤ k} := by
      refine and_congr (hfJ i y) ⟨fun h k hk => ?_, fun h k hk => ?_⟩
      · exact (f i).le_iff_le.1 (h _ ⟨(hfJ i k).2 hk.1, (hfJ' i k).2 hk.2⟩)
      · obtain ⟨k, rfl⟩ := (f i).surjective k
        exact (f i).monotone (h k ⟨(hfJ i k).1 hk.1, (hfJ' i k).1 hk.2⟩)
    have hj' : j ∈ {i ∈ J | ∀ k ∈ J ∩ J', i ≤ k} :=
      ⟨hj, fun k hk => (hJ.cmp j hj k hk.1).resolve_right fun h' => hcut hk.2 hx' h' h⟩
    exact hno (exists_fixed_of_bounded hJ hfJ (fun k hk => hk.1) ⟨j, hj'⟩ hK hx
      fun k hk => hk.2 x ⟨hx, hx'⟩)

/-- **A group of automorphisms without common fixed point keeps at most one line.** -/
theorem eq_of_invariant (hJ : IsLine J) (hJ' : IsLine J') (hfJ : ∀ i x, f i x ∈ J ↔ x ∈ J)
    (hfJ' : ∀ i x, f i x ∈ J' ↔ x ∈ J') (hno : ¬ ∃ s, ∀ i, f i s = s) : J = J' := by
  by_cases hne : (J ∩ J').Nonempty
  · obtain ⟨x, hx, hx'⟩ := hne
    exact (subset_of_invariant hJ hJ' hfJ hfJ' (fun ⟨s, _, hs⟩ => hno ⟨s, hs⟩) hx hx').antisymm
      (subset_of_invariant hJ' hJ hfJ' hfJ (fun ⟨s, _, hs⟩ => hno ⟨s, hs⟩) hx' hx)
  refine absurd ?_ hno
  have hside {j x y} (hj : j ∈ J) (hx : x ∈ J') (hy : y ∈ J') (h : Above j x) : Above j y := by
    by_contra h'
    have h'' := le_and_lt_of_cmp (hJ'.cmp y hy x hx) h' h
    exact hne ⟨j, hj, hJ'.ordConnected.out hy hx ⟨h''.1, h''.2.le⟩⟩
  obtain ⟨x, hx⟩ := hJ'.nonempty
  by_cases hall : ∀ j ∈ J, Above j x
  · exact exists_fixed_of_above hJ hJ' hfJ hfJ' fun j hj y hy => hside hj hx hy (hall j hj)
  by_cases hnone : ∃ j ∈ J, Above j x
  · push Not at hall
    obtain ⟨⟨b, hb, hb'⟩, ⟨j, hj⟩⟩ := And.intro hall hnone
    have hK (i k) : f i k ∈ {j ∈ J | Above j x} ↔ k ∈ {j ∈ J | Above j x} := by
      refine (and_congr_right fun hk => ?_).trans (and_congr_left' (hfJ i k))
      rw [← above_map (f i) (l := k)]
      exact ⟨hside hk hx ((hfJ' i x).2 hx), hside hk ((hfJ' i x).2 hx) hx⟩
    obtain ⟨s, -, hs⟩ := exists_fixed_of_bounded hJ hfJ (fun k hk => hk.1) ⟨j, hj⟩ hK hb
      fun k hk => (hJ.cmp k hk.1 b hb).resolve_right fun h => hb' (hk.2.of_le h)
    exact ⟨s, hs⟩
  · push Not at hnone
    have h (j) (hj : j ∈ J) (y) (hy : y ∈ J') : Below j y :=
      ⟨fun e => hne ⟨j, hj, e ▸ hy⟩, fun h => hnone j hj (hside hj hy hx h)⟩
    obtain ⟨s, hs⟩ := exists_fixed_of_above (f := fun i => (f i).dual) hJ.dual hJ'.dual hfJ hfJ'
      fun j hj y hy => above_toDual (l := OrderDual.ofDual j) |>.2 (h j hj y hy)
    exact ⟨s, hs⟩

end FurtherProofs.GraphManifold.LeafOrder
