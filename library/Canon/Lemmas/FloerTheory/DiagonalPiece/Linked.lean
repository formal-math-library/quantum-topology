/-
Connectedness of unions of faces of the reflected code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Regions
import Canon.Lemmas.BorderedFloer.CodeGluing.Connect

/-!
# Connectedness in the reflected code

A union of faces of the new code that meets the piece in a connected pattern on the right is
linked exactly when its old part is.  One that meets it in a pattern at the top is linked exactly
when it has no old part.

## Main statements

* `FloerTheory.DiagonalPiece.isLinked_oldHalf`, `FloerTheory.DiagonalPiece.isLinked_joinRegion_side`:
  patterns on the right.
* `FloerTheory.DiagonalPiece.eq_empty_of_isLinked`, `FloerTheory.DiagonalPiece.isLinked_joinRegion_top`:
  patterns at the top.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CodeGluing HeegaardFloer Function

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ S₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2}
  {T : Finset (Fin 4 × Fin 4)}

/-- In a run of labels, a nonempty set that passes to neighbouring labels is all of it. -/
theorem eq_of_closed : ∀ J A : Finset (ZMod 4), 0 ∉ J →
    (1 ∈ J → (3 : ZMod 4) ∈ J → 2 ∈ J) → A.Nonempty → A ⊆ J →
      (∀ i ∈ A, (i + 1 ∈ J → i + 1 ∈ A) ∧ (i - 1 ∈ J → i - 1 ∈ A)) → A = J := by
  set_option synthInstance.maxSize 1000 in decide +kernel

variable (h : IsLoopCode p₀ edge₀ low₀ P₀) (hS₀ : IsFaceUnion edge₀ P₀ S₀)
  (hT : ∀ c ∈ T, ¬IsOuterCell c) (hl : sideLabels T = pointLabels p₀ S₀)

include h hS₀ hT hl in
/-- **The old part of a linked set without labels at the new extra point is linked.** -/
theorem isLinked_oldHalf (htop : topLabels T = ∅)
    (hrun : 1 ∈ pointLabels p₀ S₀ → (3 : ZMod 4) ∈ pointLabels p₀ S₀ → 2 ∈ pointLabels p₀ S₀)
    (hlink : IsLinked (edge p₀ edge₀) (joinRegion p₀ S₀ T)) : IsLinked edge₀ S₀ := by
  classical
  intro Q hQ d hd hQd a ha
  have hnoextra : ∀ j, (oldPoint p₀, j) ∉ joinRegion p₀ S₀ T := fun j hj => by
    rw [mem_joinRegion_extra] at hj
    exact Finset.notMem_empty j (htop ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
  have h0 : (p₀, (0 : ZMod 4)) ∉ S₀ := fun e => hS₀.2 _ e h.base_mem
  have hall : (∃ i, (p₀, i) ∈ S₀ ∧ Q (p₀, i)) → ∀ j, (p₀, j) ∈ S₀ → Q (p₀, j) := by
    rintro ⟨i, hi, hQi⟩ j hj
    have := eq_of_closed (pointLabels p₀ S₀)
      ((pointLabels p₀ S₀).filter fun j => Q (p₀, j)) (by simpa [pointLabels] using h0) hrun
      ⟨i, by simp [pointLabels, hi, hQi]⟩ (Finset.filter_subset _ _) fun k hk => by
        simp only [pointLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨fun hk' => ⟨hk', hQ _ hk.1 _ hk'
            (Or.inr (Or.inl (Prod.ext rfl (add_sub_cancel_right _ _).symm))) hk.2⟩,
          fun hk' => ⟨hk', hQ _ hk.1 _ hk'
            (Or.inl (Prod.ext rfl (sub_add_cancel _ _).symm)) hk.2⟩⟩
    have hm : j ∈ pointLabels p₀ S₀ := by simpa [pointLabels] using hj
    rw [← this] at hm
    exact (Finset.mem_filter.1 hm).2
  let Q' : Fin (m + 8) × ZMod 4 → Prop := fun r =>
    Sum.elim (fun p => Q (p, -r.2)) (fun _ => ∃ i, (p₀, i) ∈ S₀ ∧ Q (p₀, i)) (point.symm r.1)
  have hR : ∀ c ∈ S₀, (Q' (reflectCorner p₀ c) ↔ Q c) := by
    rintro ⟨p, k⟩ hc
    by_cases hp : p = p₀
    · subst hp
      simp only [reflectCorner_point, Q', newPoint, Equiv.symm_apply_apply, Sum.elim_inr]
      exact ⟨fun e => hall e k hc, fun e => ⟨k, hc, e⟩⟩
    · simp [reflectCorner_old hp, Q', oldPoint]
  have hE : ∀ t : Fin m × ZMod 4, (t.1, t.2 - 1) ∈ S₀ →
      (Q' (reflectEnd p₀ t) ↔ Q (t.1, t.2 - 1)) := by
    rintro ⟨p, k⟩ hc
    by_cases hp : p = p₀
    · subst hp
      simp only [reflectEnd_point, Q', newPoint, Equiv.symm_apply_apply, Sum.elim_inr]
      exact ⟨fun e => hall e _ hc, fun e => ⟨_, hc, e⟩⟩
    · simp [reflectEnd_old hp, Q', oldPoint]
  have hQ' : ∀ u ∈ joinRegion p₀ S₀ T, ∀ v ∈ joinRegion p₀ S₀ T,
      IsStep (edge p₀ edge₀) u v → Q' u → Q' v := by
    rintro ⟨z, i⟩ hu ⟨z', k⟩ hv hstep hQu
    rcases hstep with e | e | e
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · have hp : p ≠ p₀ := fun e => hnoextra _ (e ▸ hv)
        simp only [Q', oldPoint, Equiv.symm_apply_apply, Sum.elim_inl] at hQu ⊢
        exact hQ _ ((mem_joinRegion_old hp _).1 hu) _ ((mem_joinRegion_old hp _).1 hv)
          (Or.inr (Or.inl (Prod.ext rfl (by simp; ring)))) hQu
      · simpa [Q', newPoint] using hQu
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · have hp : p ≠ p₀ := fun e => hnoextra _ (e ▸ hv)
        simp only [Q', oldPoint, Equiv.symm_apply_apply, Sum.elim_inl] at hQu ⊢
        exact hQ _ ((mem_joinRegion_old hp _).1 hu) _ ((mem_joinRegion_old hp _).1 hv)
          (Or.inl (Prod.ext rfl (by simp; ring))) hQu
      · simpa [Q', newPoint] using hQu
    · rw [← e]
      rcases end_cases (p₀ := p₀) (z, i) with
        ⟨j, e'⟩ | ⟨q, j, t, hq, e'⟩ | ⟨q, j, l, hq, e'⟩ | ⟨t, e'⟩ <;> rw [e'] at hu hQu e ⊢
      · exact absurd hu (hnoextra j)
      · rw [faceNext, edge_inner hq]
        simpa [Q', newPoint] using hQu
      · rw [faceNext_top hq] at e
        rw [← e] at hv
        exact absurd hv (hnoextra _)
      · have hprev : (t.1, t.2 - 1) ∈ S₀ := (mem_joinRegion_reflectEnd hT hl h0 t).1 hu
        have hnext : faceNext edge₀ (edge₀ t) = (t.1, t.2 - 1) := by
          rw [faceNext, h.edge_edge]
        have he : edge₀ t ∈ S₀ := (hS₀.1 _).1 (hnext ▸ hprev)
        rw [faceNext_reflectEnd, hR _ he]
        exact of_faceNext h.edge_edge hS₀.1 hQ he (hnext ▸ (hE t hprev).1 hQu)
  exact (hR a ha).1 (hlink Q' hQ' _ ((mem_joinRegion_reflectCorner hl d).2 hd)
    ((hR d hd).2 hQd) _ ((mem_joinRegion_reflectCorner hl a).2 ha))

include h hS₀ hT hl in
/-- A property that passes along steps spreads over a connected pattern in the piece. -/
theorem forall_piece (hcon : IsConnectedPattern T) {Q : Fin (m + 8) × ZMod 4 → Prop}
    (hQ : ∀ u ∈ joinRegion p₀ S₀ T, ∀ v ∈ joinRegion p₀ S₀ T,
      IsStep (edge p₀ edge₀) u v → Q u → Q v)
    {s s' : Path × ZMod 4} (hs : cornerCell s.1 s.2 ∈ T) (hQs : Q (newPoint s.1, s.2))
    (hs' : cornerCell s'.1 s'.2 ∈ T) : Q (newPoint s'.1, s'.2) := by
  have hS := isFaceUnion_joinRegion h hS₀ hT hl
  have hmem : ∀ {u : Path × ZMod 4}, cornerCell u.1 u.2 ∈ T →
      (newPoint u.1, u.2) ∈ joinRegion p₀ S₀ T := fun {u} hu => (mem_joinRegion_new _ _).2 hu
  have hnext : ∀ u v, pieceNext u = some v → cornerCell u.1 u.2 ∈ T →
      cornerCell v.1 v.2 ∈ T ∧ (Q (newPoint u.1, u.2) ↔ Q (newPoint v.1, v.2)) := by
    intro u v e hu
    have hv : (newPoint v.1, v.2) ∈ joinRegion p₀ S₀ T :=
      faceNext_inner (p₀ := p₀) (edge₀ := edge₀) e ▸ (hS.1 _).2 (hmem hu)
    refine ⟨(mem_joinRegion_new _ _).1 hv, hQ _ (hmem hu) _ hv (Or.inr (Or.inr (faceNext_inner e))),
      fun hQv => of_faceNext (edge_edge h.edge_edge) hS.1 hQ (hmem hu) ?_⟩
    rwa [faceNext_inner e]
  have hcell : ∀ u v : Path × ZMod 4, cornerCell u.1 u.2 ∈ T →
      cornerCell u.1 u.2 = cornerCell v.1 v.2 →
        Q (newPoint u.1, u.2) → Q (newPoint v.1, v.2) := by
    intro u v hu e hQu
    rcases same_cell u v (hT _ hu) e with rfl | e' | e' | e'
    · exact hQu
    · exact (hnext u v e' hu).2.1 hQu
    · exact (hnext v u e' (e ▸ hu)).2.2 hQu
    · obtain ⟨w, hw, hw'⟩ := Option.bind_eq_some_iff.1 e'
      obtain ⟨hwT, hiff⟩ := hnext u w hw hu
      exact (hnext w v hw' hwT).2.1 (hiff.1 hQu)
  have hreach : ∀ n, ∀ c ∈ (growCells T)^[n] {cornerCell s.1 s.2},
      ∀ u : Path × ZMod 4, cornerCell u.1 u.2 = c → Q (newPoint u.1, u.2) := by
    intro n
    induction n with
    | zero =>
      intro c hc u hu
      rw [iterate_zero_apply, Finset.mem_singleton] at hc
      exact hcell s u hs (hu.trans hc).symm hQs
    | succ n ih =>
      intro c hc u hu
      rw [iterate_succ_apply'] at hc
      obtain ⟨hcT, hc | ⟨a, ha, ⟨q, j, e, e'⟩ | ⟨q, j, e, e'⟩⟩⟩ := Finset.mem_filter.1 hc
      · exact ih c hc u hu
      · have haT : a ∈ T := by
          cases n with
          | zero => exact (Finset.mem_singleton.1 ha) ▸ hs
          | succ n => exact (Finset.mem_filter.1 (iterate_succ_apply' (growCells T) n _ ▸ ha)).1
        refine hcell (q, j + 1) u (e' ▸ hcT) (e'.trans hu.symm) ?_
        exact hQ _ (hmem (u := (q, j)) (e ▸ haT)) _ (hmem (u := (q, j + 1)) (e' ▸ hcT))
          (Or.inr (Or.inl (Prod.ext rfl (add_sub_cancel_right _ _).symm))) (ih a ha (q, j) e)
      · have haT : a ∈ T := by
          cases n with
          | zero => exact (Finset.mem_singleton.1 ha) ▸ hs
          | succ n => exact (Finset.mem_filter.1 (iterate_succ_apply' (growCells T) n _ ▸ ha)).1
        refine hcell (q, j) u (e ▸ hcT) (e.trans hu.symm) ?_
        exact hQ _ (hmem (u := (q, j + 1)) (e' ▸ haT)) _ (hmem (u := (q, j)) (e ▸ hcT))
          (Or.inl rfl) (ih a ha (q, j + 1) e')
  exact hreach 4 _ ((hcon _ hs).symm ▸ hs') s' rfl

include h hS₀ hT hl in
/-- **A linked old part with a connected pattern on the right is linked.** -/
theorem isLinked_joinRegion_side (htop : topLabels T = ∅) (hcon : IsConnectedPattern T)
    (hside : sideLabels T = ∅ → T = ∅) (hlink : IsLinked edge₀ S₀) :
    IsLinked (edge p₀ edge₀) (joinRegion p₀ S₀ T) := by
  intro Q hQ d hd hQd a ha
  have hS := isFaceUnion_joinRegion h hS₀ hT hl
  have hR : ∀ {c}, c ∈ S₀ → reflectCorner p₀ c ∈ joinRegion p₀ S₀ T := fun {c} hc =>
    (mem_joinRegion_reflectCorner hl c).2 hc
  have hpiece := @forall_piece _ _ _ _ _ _ _ _ h hS₀ hT hl hcon Q hQ
  have h0 : (p₀, (0 : ZMod 4)) ∉ S₀ := fun e => hS₀.2 _ e h.base_mem
  have hQ₀ : ∀ u ∈ S₀, ∀ v ∈ S₀, IsStep edge₀ u v →
      Q (reflectCorner p₀ u) → Q (reflectCorner p₀ v) := by
    rintro ⟨p, i⟩ hu ⟨p', k⟩ hv hstep hQu
    rcases hstep with e | e | e
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      by_cases hp : p = p₀
      · subst hp
        rw [reflectCorner_point] at hQu ⊢
        exact hpiece ((mem_joinRegion_new _ _).1 (reflectCorner_point (p₀ := p) _ ▸ hR hu)) hQu
          ((mem_joinRegion_new _ _).1 (reflectCorner_point (p₀ := p) _ ▸ hR hv))
      · refine hQ _ (hR hu) _ (hR hv) (Or.inr (Or.inl ?_)) hQu
        rw [reflectCorner_old hp, reflectCorner_old hp]
        exact Prod.ext rfl (by simp; ring)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      by_cases hp : p = p₀
      · subst hp
        rw [reflectCorner_point] at hQu ⊢
        exact hpiece ((mem_joinRegion_new _ _).1 (reflectCorner_point (p₀ := p) _ ▸ hR hu)) hQu
          ((mem_joinRegion_new _ _).1 (reflectCorner_point (p₀ := p) _ ▸ hR hv))
      · refine hQ _ (hR hu) _ (hR hv) (Or.inl ?_) hQu
        rw [reflectCorner_old hp, reflectCorner_old hp]
        exact Prod.ext rfl (by simp; ring)
    · set t := edge₀ (p, i) with ht
      have hv' : (t.1, t.2 - 1) = (p', k) := e
      have hend : reflectEnd p₀ t ∈ joinRegion p₀ S₀ T :=
        (mem_joinRegion_reflectEnd hT hl h0 t).2 (hv' ▸ hv)
      have hnext : faceNext (edge p₀ edge₀) (reflectEnd p₀ t) = reflectCorner p₀ (p, i) := by
        rw [faceNext_reflectEnd, ht, h.edge_edge]
      have hQt : Q (reflectEnd p₀ t) :=
        of_faceNext (edge_edge h.edge_edge) hS.1 hQ hend (hnext.symm ▸ hQu)
      rw [← hv']
      by_cases hp : t.1 = p₀
      · have et : t = (p₀, t.2) := Prod.ext hp rfl
        rw [et, reflectEnd_point] at hend hQt
        rw [hp, reflectCorner_point]
        have hm : reflectCorner p₀ (p₀, t.2 - 1) ∈ joinRegion p₀ S₀ T := by
          refine hR ?_
          rw [← hp, hv']
          exact hv
        rw [reflectCorner_point] at hm
        exact hpiece ((mem_joinRegion_new _ _).1 hend) hQt ((mem_joinRegion_new _ _).1 hm)
      · have e' : reflectCorner p₀ (t.1, t.2 - 1) = reflectEnd p₀ t := by
          rw [reflectCorner_old hp, show reflectEnd p₀ t = (oldPoint t.1, 1 - t.2) from
            reflectEnd_old hp _, neg_sub]
        rwa [e']
  have hnoextra : ∀ j, (oldPoint p₀, j) ∉ joinRegion p₀ S₀ T := fun j hj => by
    rw [mem_joinRegion_extra] at hj
    exact Finset.notMem_empty j (htop ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
  -- every corner is tied to the image of an old one
  have key : ∀ u ∈ joinRegion p₀ S₀ T, ∃ c ∈ S₀,
      (Q u → Q (reflectCorner p₀ c)) ∧ (Q (reflectCorner p₀ c) → Q u) := by
    rintro ⟨z, j⟩ hu
    rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · have hp : p ≠ p₀ := fun e => hnoextra j (e ▸ hu)
      refine ⟨(p, -j), (mem_joinRegion_old hp j).1 hu, ?_⟩
      rw [reflectCorner_old hp, neg_neg]
      exact ⟨id, id⟩
    · have hc := (mem_joinRegion_new _ _).1 hu
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 fun e =>
        Finset.notMem_empty _ (hside e ▸ hc)
      have hiT : cornerCell (sideCorner i).1 (sideCorner i).2 ∈ T := (Finset.mem_filter.1 hi).2
      rw [hl] at hi
      refine ⟨(p₀, i), (Finset.mem_filter.1 hi).2, ?_⟩
      rw [reflectCorner_point]
      exact ⟨fun hQ' => hpiece (s := (q, j)) hc hQ' hiT, fun hQ' => hpiece hiT hQ' (s' := (q, j)) hc⟩
  obtain ⟨c, hc, hdc, -⟩ := key d hd
  obtain ⟨c', hc', -, hac⟩ := key a ha
  exact hac (hlink (fun u => Q (reflectCorner p₀ u)) hQ₀ c hc (hdc hQd) c' hc')

include hT hl in
/-- **A linked set without old labels that meets the piece has no old part.** -/
theorem eq_empty_of_isLinked (hlab : pointLabels p₀ S₀ = ∅) (hne : T.Nonempty)
    (hlink : IsLinked (edge p₀ edge₀) (joinRegion p₀ S₀ T)) : S₀ = ∅ := by
  have hlab' : ∀ i, (p₀, i) ∉ S₀ := fun i hi =>
    Finset.notMem_empty i (hlab ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
  let Q : Fin (m + 8) × ZMod 4 → Prop := fun r =>
    Sum.elim (fun p => p = p₀) (fun _ => True) (point.symm r.1)
  have hQ : ∀ u ∈ joinRegion p₀ S₀ T, ∀ v ∈ joinRegion p₀ S₀ T,
      IsStep (edge p₀ edge₀) u v → Q u → Q v := by
    rintro u hu v - (e | e | e) hQu
    · simpa [Q, congrArg Prod.fst e] using hQu
    · simpa [Q, congrArg Prod.fst e] using hQu
    · rw [← e]
      rcases end_cases (p₀ := p₀) u with
        ⟨j, rfl⟩ | ⟨q, j, t, hq, rfl⟩ | ⟨q, j, i, hq, rfl⟩ | ⟨t, rfl⟩
      · simp [faceNext_extra, Q, newPoint]
      · rw [faceNext, edge_inner hq]
        simp [Q, newPoint]
      · simp [faceNext_top hq, Q, oldPoint]
      · have hprev := (mem_joinRegion_reflectEnd hT hl (hlab' 0) t).1 hu
        have hp : t.1 ≠ p₀ := fun e' => hlab' _ (e' ▸ hprev)
        rw [show reflectEnd p₀ t = (oldPoint t.1, 1 - t.2) from reflectEnd_old hp _] at hQu
        simp [Q, oldPoint, hp] at hQu
  obtain ⟨c, hc⟩ := hne
  obtain ⟨s, hs⟩ := exists_corner c (hT c hc)
  refine Finset.eq_empty_of_forall_notMem fun d hd => ?_
  have := hlink Q hQ (newPoint s.1, s.2) ((mem_joinRegion_new _ _).2 (hs ▸ hc))
    (by simp [Q, newPoint]) _ ((mem_joinRegion_reflectCorner hl d).2 hd)
  have hp : d.1 ≠ p₀ := fun e => hlab' d.2 (by rw [← e]; exact hd)
  rw [show d = (d.1, d.2) from rfl, reflectCorner_old hp] at this
  simp [Q, oldPoint, hp] at this

include h hT in
/-- **A connected pattern at the top alone is linked.** -/
theorem isLinked_joinRegion_top (hside : sideLabels T = ∅) (hcon : IsConnectedPattern T) :
    IsLinked (edge p₀ edge₀) (joinRegion p₀ ∅ T) := by
  intro Q hQ d hd hQd a ha
  have hS₀ : IsFaceUnion edge₀ P₀ (∅ : Finset (Fin m × ZMod 4)) :=
    ⟨fun e => by simp, fun e he => absurd he (Finset.notMem_empty e)⟩
  have hl : sideLabels T = pointLabels p₀ (∅ : Finset (Fin m × ZMod 4)) := by
    simp [hside, pointLabels]
  have hS := isFaceUnion_joinRegion h hS₀ hT hl
  have key : ∀ u ∈ joinRegion p₀ ∅ T, ∃ s : Path × ZMod 4, cornerCell s.1 s.2 ∈ T ∧
      (Q u → Q (newPoint s.1, s.2)) ∧ (Q (newPoint s.1, s.2) → Q u) := by
    rintro ⟨z, j⟩ hu
    rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · by_cases hp : p = p₀
      · subst hp
        have hnext := faceNext_extra (p₀ := p) (edge₀ := edge₀) j
        have hm := (hS.1 _).2 hu
        rw [hnext] at hm
        refine ⟨topCorner j, (mem_joinRegion_new _ _).1 hm,
          hQ _ hu _ hm (Or.inr (Or.inr hnext)), fun hQ' => ?_⟩
        exact of_faceNext (edge_edge h.edge_edge) hS.1 hQ hu (hnext.symm ▸ hQ')
      · exact absurd ((mem_joinRegion_old hp j).1 hu) (Finset.notMem_empty _)
    · exact ⟨(q, j), (mem_joinRegion_new _ _).1 hu, id, id⟩
  obtain ⟨s, hs, hds, -⟩ := key d hd
  obtain ⟨s', hs', -, has⟩ := key a ha
  exact has (forall_piece h hS₀ hT hl hcon hQ hs (hds hQd) hs')

end FloerTheory.DiagonalPiece
