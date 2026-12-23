/-
The second and the third Reidemeister move of the proofs are the official ones.
-/
import Canon.Lemmas.Diagram.TriangleSigns
import Canon.Lemmas.Links2.Proofs.PlaneDiagram.FirstMoves

/-!
# The second and the third Reidemeister move

For official diagrams `D` and `D'`, read with period one, the second and the third move of the
proofs lead from `D` to `D'` exactly when the official ones lead from `D` to `D'` with its curves
renumbered in some way.

## Main results

* `Published2.Links.PlaneDiagram.addsBigon_iff`: pushing one strand over another.
* `Published2.Links.PlaneDiagram.isOmega2_iff`: the second move.
* `Published2.Links.PlaneDiagram.isOmega3_iff`: the third move.
-/

noncomputable section

open scoped Real
open Diagram.PlaneDiagram (OnArc InArc ChangedInDisc AddsBigon SlidesTriangle)

namespace Published2.Links.PlaneDiagram

variable {n k : ℕ} {D D' : Diagram.PlaneDiagram n}

/-- Two arcs with a common point of the circles have parameters that name it. -/
theorem exists_sameParam_of_contains {α β : Canon.DiagramArc n} {p : Fin n × ℝ}
    (h : α.Contains p) (h' : β.Contains p) :
    ∃ u ∈ Set.Icc (arcStart α) (arcFinish α), ∃ v ∈ Set.Icc (arcStart β) (arcFinish β),
      Diagram.SameParam α.component β.component u v := by
  obtain ⟨u, hu, hpu⟩ := ((contains_iff α p.1 p.2).1 h).exists_sameParam
  obtain ⟨v, hv, hpv⟩ := ((contains_iff β p.1 p.2).1 h').exists_sameParam
  exact ⟨u, hu, v, hv, hpu.symm.trans hpv⟩

/-- **Pushing one strand over another** in the proofs is the official second move in the direction
that adds crossings, up to a renumbering of the curves. -/
theorem addsBigon_iff : Canon.PlaneDiagram.AddsBigon (toPeriodOne D) (toPeriodOne D') ↔
    ∃ (σ : Equiv.Perm (Fin n)) (c : _) (r : ℝ) (i j : Fin n) (a b a' b' : ℝ) (p q : ℝ × ℝ),
      AddsBigon D (D'.reindex σ) c r i j a b a' b' p q := by
  constructor
  · rintro ⟨e, arc, h, hself, h0, h1, hover⟩
    change Fin 2 → Canon.DiagramArc n at arc
    change Equiv.Perm (Fin n) at e
    obtain ⟨⟨c, r, -, hc⟩, hdis, hD, hD'⟩ := (isLocalChange_iff e).1 h
    simp only [Fin.exists_fin_two] at hc
    have h01 : ∀ p, (arc 0).Contains p → ¬ (arc 1).Contains p := fun p hp hp' =>
      absurd (hdis 0 1 p hp hp') (by simp)
    have hs : ∀ a, D.arcSelfMeet (arc a).component (arcStart (arc a)) (arcFinish (arc a)) = ∅ :=
      fun a => by
        rw [arcSelfMeet_eq_image (hD a).1 (hD a).2]
        exact (congrArg (scalePair '' ·) (hself a).1).trans (Set.image_empty _)
    have hs' : ∀ a, (D'.reindex e).arcSelfMeet (arc a).component (arcStart (arc a))
        (arcFinish (arc a)) = ∅ := fun a => by
      rw [arcSelfMeet_eq_image (hD' a).1 (hD' a).2]
      exact (congrArg (scalePair '' ·) (hself a).2).trans (Set.image_empty _)
    obtain ⟨x, y, hxy, hS⟩ := Set.encard_eq_two.1 h1
    have hmeet : (D'.reindex e).arcMeet (arc 0).component (arcStart (arc 0)) (arcFinish (arc 0))
        (arc 1).component (arcStart (arc 1)) (arcFinish (arc 1)) = {scalePair x, scalePair y} := by
      rw [arcMeet_eq_image (hD' 0) (hD' 1) h01]
      exact (congrArg (scalePair '' ·) hS).trans (Set.image_pair ..)
    have hover' : ∀ st ∈ ({x, y} : Set (ℝ × ℝ)),
        (D'.reindex e).IsOver (arc 0).component (scalePair st).1 := fun st hst =>
      hover st (hS ▸ hst)
    have hx := hmeet ▸ Set.mem_insert (scalePair x) {scalePair y}
    have hy := hmeet ▸ Set.mem_insert_of_mem (scalePair x) (Set.mem_singleton (scalePair y))
    have hne : (scalePair x).1 ≠ (scalePair y).1 := fun he => by
      refine hxy (scalePair.injective (Prod.ext he (not_not.1 fun hne => ?_)))
      exact SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty (hs' 1) hx.2.1 hy.2.1 hne
        (by rw [← hx.2.2, ← hy.2.2, he])
    have hD0 : D.arcMeet (arc 0).component (arcStart (arc 0)) (arcFinish (arc 0))
        (arc 1).component (arcStart (arc 1)) (arcFinish (arc 1)) = ∅ := by
      rw [arcMeet_eq_image (hD 0) (hD 1) h01]
      exact (congrArg (scalePair '' ·) h0).trans (Set.image_empty _)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨e, c, r, _, _, _, _, _, _, _, _, hc, hs 0, hs 1, hD0, hs' 0, hs' 1, hmeet, hlt,
        hover' x (by simp), hover' y (by simp)⟩
    · exact ⟨e, c, r, _, _, _, _, _, _, _, _, hc, hs 0, hs 1, hD0, hs' 0, hs' 1,
        hmeet.trans (Set.pair_comm ..), hlt, hover' y (by simp), hover' x (by simp)⟩
  · rintro ⟨σ, c, r, i, j, a, b, a', b', p, q, h⟩
    have hr := h.radius_pos
    have hp := h.fst_mem_arcMeet
    have hq := h.snd_mem_arcMeet
    have hab : a < b := hp.1.1.trans_lt (h.fst_lt.trans_le hq.1.2)
    have hab' : a' < b' := by
      rcases lt_or_gt_of_ne h.snd_ne with hlt | hlt
      · exact hp.2.1.1.trans_lt (hlt.trans_le hq.2.1.2)
      · exact hq.2.1.1.trans_lt (hlt.trans_le hp.2.1.2)
    let α := arcOf i a b hab h.lt_add_two_pi
    let β := arcOf j a' b' hab' h.lt_add_two_pi'
    have hαs : arcStart α = a := arcStart_arcOf ..
    have hαf : arcFinish α = b := arcFinish_arcOf ..
    have hαi : α.component = i := rfl
    have hβs : arcStart β = a' := arcStart_arcOf ..
    have hβf : arcFinish β = b' := arcFinish_arcOf ..
    have hβi : β.component = j := rfl
    rw [← hαs, ← hαf, ← hαi, ← hβs, ← hβf, ← hβi] at h
    have hαβ : ∀ p, α.Contains p → ¬ β.Contains p := fun p hp hp' => by
      obtain ⟨u, hu, v, hv, huv⟩ := exists_sameParam_of_contains hp hp'
      exact h.not_sameParam hu hv huv
    have hdis : ∀ a b p, ((![α, β] : Fin 2 → Canon.DiagramArc n) a).Contains p →
        ((![α, β] : Fin 2 → Canon.DiagramArc n) b).Contains p → a = b := by
      intro a b p ha hb
      fin_cases a <;> fin_cases b
      exacts [rfl, absurd hb (hαβ p ha), absurd ha (hαβ p hb), rfl]
    have hc : ChangedInDisc D (D'.reindex σ) c r
        (fun l u => ∃ a, OnArc ((![α, β] : Fin 2 → Canon.DiagramArc n) a).component
          (arcStart ((![α, β] : Fin 2 → Canon.DiagramArc n) a))
          (arcFinish ((![α, β] : Fin 2 → Canon.DiagramArc n) a)) l u)
        fun l u => ∃ a, InArc ((![α, β] : Fin 2 → Canon.DiagramArc n) a).component
          (arcStart ((![α, β] : Fin 2 → Canon.DiagramArc n) a))
          (arcFinish ((![α, β] : Fin 2 → Canon.DiagramArc n) a)) l u := by
      simp only [Fin.exists_fin_two]
      exact h.1
    have hD : EndsClear D ![α, β] := by
      have key : ∀ (a : Fin 2) (u : ℝ), u ∈ Set.Icc
          (arcStart ((![α, β] : Fin 2 → Canon.DiagramArc n) a))
          (arcFinish ((![α, β] : Fin 2 → Canon.DiagramArc n) a)) →
          D ((![α, β] : Fin 2 → Canon.DiagramArc n) a).component u ∉ D.crossings := fun a u hu =>
        h.notMem_crossings_of_mem_closedBall
          ((hc.2.1.1 _ _).2 ⟨a, Diagram.PlaneDiagram.onArc_of_mem hu⟩)
      exact fun a => ⟨key a _ (Set.left_mem_Icc.2 (arcStart_lt _).le),
        key a _ (Set.right_mem_Icc.2 (arcStart_lt _).le)⟩
    have hD' := hD.of_changedInDisc hdis hc
    obtain ⟨-, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
    rw [arcSelfMeet_eq_image (α := α) (hD 0).1 (hD 0).2] at h₁
    rw [arcSelfMeet_eq_image (α := β) (hD 1).1 (hD 1).2] at h₂
    rw [arcMeet_eq_image (α := α) (β := β) (hD 0) (hD 1) hαβ] at h₃
    rw [arcSelfMeet_eq_image (α := α) (hD' 0).1 (hD' 0).2] at h₄
    rw [arcSelfMeet_eq_image (α := β) (hD' 1).1 (hD' 1).2] at h₅
    rw [arcMeet_eq_image (α := α) (β := β) (hD' 0) (hD' 1) hαβ] at h₆
    refine ⟨σ, ![α, β], (isLocalChange_iff σ).2 ⟨⟨c, r, hr, hc⟩, hdis, hD, hD'⟩, fun a => ?_,
      Set.image_eq_empty.1 h₃, ?_, fun st hst => ?_⟩
    · fin_cases a
      · exact ⟨Set.image_eq_empty.1 h₁, Set.image_eq_empty.1 h₄⟩
      · exact ⟨Set.image_eq_empty.1 h₂, Set.image_eq_empty.1 h₅⟩
    · have h := congrArg Set.encard h₆
      rw [scalePair.injective.encard_image, Set.encard_pair fun e => h₇.ne (congrArg Prod.fst e)]
        at h
      exact h
    · have h := h₆ ▸ Set.mem_image_of_mem scalePair hst
      rcases h with h | h
      · exact (congrArg (fun z : ℝ × ℝ => (D'.reindex σ).IsOver i z.1) h).mpr h₈
      · exact (congrArg (fun z : ℝ × ℝ => (D'.reindex σ).IsOver i z.1) h).mpr h₉

/-- **The second Reidemeister move** of the proofs is the official one, up to a renumbering of the
curves. -/
theorem isOmega2_iff : Canon.PlaneDiagram.IsOmega2 (toPeriodOne D) (toPeriodOne D') ↔
    ∃ σ : Equiv.Perm (Fin n), D.IsOmega2 (D'.reindex σ) := by
  constructor
  · rintro (h | h)
    · obtain ⟨σ, h⟩ := addsBigon_iff.1 h
      exact ⟨σ, .inl h⟩
    · obtain ⟨σ, c, r, i, j, a, b, a', b', p, q, h⟩ := addsBigon_iff.1 h
      have h₁ := h.reindex σ.symm
      rw [reindex_symm_reindex] at h₁
      exact ⟨σ.symm, .inr ⟨c, r, _, _, a, b, a', b', p, q, h₁⟩⟩
  · rintro ⟨σ, h | ⟨c, r, i, j, a, b, a', b', p, q, h⟩⟩
    · exact .inl (addsBigon_iff.2 ⟨σ, h⟩)
    · have h₁ := h.reindex σ.symm
      rw [reindex_symm_reindex] at h₁
      exact .inr (addsBigon_iff.2 ⟨σ.symm, c, r, _, _, a, b, a', b', p, q, h₁⟩)

/-- The crossings of two arcs with the arcs exchanged. -/
theorem swap_mem_mutualCrossings {E : Canon.PlaneDiagram} {α β : Canon.DiagramArc E.numComponents}
    {p : ℝ × ℝ} (h : p ∈ E.mutualCrossings α β) : p.swap ∈ E.mutualCrossings β α :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- A single crossing of two arcs is a single crossing of the arcs exchanged. -/
theorem mutualCrossings_swap_eq {E : Canon.PlaneDiagram} {α β : Canon.DiagramArc E.numComponents}
    {p : ℝ × ℝ} (h : E.mutualCrossings α β = {p}) : E.mutualCrossings β α = {p.swap} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨swap_mem_mutualCrossings (h ▸ Set.mem_singleton p), fun q hq => ?_⟩
  have hq' : q.swap = p := Set.mem_singleton_iff.1 (h ▸ swap_mem_mutualCrossings hq)
  rw [← hq', Prod.swap_swap]

/-- From the proofs to the official third move. -/
theorem exists_slidesTriangle_of_slidesTriangle {e : Equiv.Perm (Fin n)}
    {arc : Fin 3 → Canon.DiagramArc n}
    (h : Canon.PlaneDiagram.SlidesTriangle (toPeriodOne D) (toPeriodOne D') e arc) :
    D.IsOmega3 (D'.reindex e) := by
  obtain ⟨hl, hself, hone, hover, hord⟩ := h
  obtain ⟨⟨c, r, -, hc⟩, hdis, hD, hD'⟩ := (isLocalChange_iff e).1 hl
  have hapart : ∀ a b, a ≠ b → ∀ p, (arc a).Contains p → ¬ (arc b).Contains p :=
    fun a b hab p hp hp' => hab (hdis a b p hp hp')
  have hs : ∀ a, D.arcSelfMeet (arc a).component (arcStart (arc a)) (arcFinish (arc a)) = ∅ :=
    fun a => by
      rw [arcSelfMeet_eq_image (hD a).1 (hD a).2]
      exact (congrArg (scalePair '' ·) (hself a).1).trans (Set.image_empty _)
  have hs' : ∀ a, (D'.reindex e).arcSelfMeet (arc a).component (arcStart (arc a))
      (arcFinish (arc a)) = ∅ := fun a => by
    rw [arcSelfMeet_eq_image (hD' a).1 (hD' a).2]
    exact (congrArg (scalePair '' ·) (hself a).2).trans (Set.image_empty _)
  obtain ⟨x, hx⟩ := Set.encard_eq_one.1 (hone 0 1 (by simp)).1
  obtain ⟨y, hy⟩ := Set.encard_eq_one.1 (hone 0 2 (by simp)).1
  obtain ⟨z, hz⟩ := Set.encard_eq_one.1 (hone 1 2 (by simp)).1
  obtain ⟨x', hx'⟩ := Set.encard_eq_one.1 (hone 0 1 (by simp)).2
  obtain ⟨y', hy'⟩ := Set.encard_eq_one.1 (hone 0 2 (by simp)).2
  obtain ⟨z', hz'⟩ := Set.encard_eq_one.1 (hone 1 2 (by simp)).2
  have hmeet : ∀ a b, a ≠ b → ∀ w, (toPeriodOne D).mutualCrossings (arc a) (arc b) = {w} →
      D.arcMeet (arc a).component (arcStart (arc a)) (arcFinish (arc a)) (arc b).component
        (arcStart (arc b)) (arcFinish (arc b)) = {scalePair w} := fun a b hab w hw => by
    rw [arcMeet_eq_image (hD a) (hD b) (hapart a b hab)]
    exact (congrArg (scalePair '' ·) hw).trans (Set.image_singleton ..)
  have hmeet' : ∀ a b, a ≠ b → ∀ w,
      (toPeriodOne D').mutualCrossings ((arc a).map e) ((arc b).map e) = {w} →
      (D'.reindex e).arcMeet (arc a).component (arcStart (arc a)) (arcFinish (arc a))
        (arc b).component (arcStart (arc b)) (arcFinish (arc b)) = {scalePair w} :=
    fun a b hab w hw => by
      rw [arcMeet_eq_image (hD' a) (hD' b) (hapart a b hab)]
      exact (congrArg (scalePair '' ·) hw).trans (Set.image_singleton ..)
  have mx := hx ▸ Set.mem_singleton x
  have my := hy ▸ Set.mem_singleton y
  have mz := hz ▸ Set.mem_singleton z
  have mx' := hx' ▸ Set.mem_singleton x'
  have my' := hy' ▸ Set.mem_singleton y'
  have mz' := hz' ▸ Set.mem_singleton z'
  -- no point of the plane lies on all three arcs
  have hsep : ∀ a b, a ≠ b → ∀ s ∈ Set.Ioo (arc a).start (arc a).finish,
      ∀ t ∈ Set.Ioo (arc b).start (arc b).finish,
      ¬ Canon.SameParam ((arc a).component, s) ((arc b).component, t) := by
    rintro a b hab s hs t ht ⟨hi, m, hm⟩
    refine hapart a b hab ((arc a).component, s)
      ⟨rfl, 0, by simpa using Set.Ioo_subset_Icc_self hs⟩ ⟨hi, m, ?_⟩
    change s + m ∈ _
    change t = s + m at hm
    rw [← hm]
    exact Set.Ioo_subset_Icc_self ht
  have htriple : ∀ a b d, a ≠ b → a ≠ d → b ≠ d → ∀ p ∈ (toPeriodOne D).mutualCrossings (arc a)
      (arc b), ∀ q ∈ (toPeriodOne D).mutualCrossings (arc a) (arc d), p.1 ≠ q.1 := by
    intro a b d hab had hbd p hp q hq hpq
    rcases (toPeriodOne D).no_triple ((arc a).component, p.1) ((arc b).component, p.2)
      ((arc d).component, q.2) hp.2.2 (by
        change (toPeriodOne D).curve (arc a).component p.1 = _
        rw [hpq]
        exact hq.2.2) with h | h | h
    · exact hsep a b hab _ hp.1 _ hp.2.1 h
    · exact hsep a d had _ hp.1 _ hq.2.1 h
    · exact hsep b d hbd _ hp.2.1 _ hq.2.1 h
  have hpos : 0 < 2 * π := by positivity
  have horder : ∀ a b d, a ≠ b → a ≠ d → b ≠ d →
      ∀ p ∈ (toPeriodOne D).mutualCrossings (arc a) (arc b),
      ∀ q ∈ (toPeriodOne D).mutualCrossings (arc a) (arc d),
      ∀ p' ∈ (toPeriodOne D').mutualCrossings ((arc a).map e) ((arc b).map e),
      ∀ q' ∈ (toPeriodOne D').mutualCrossings ((arc a).map e) ((arc d).map e),
      2 * π * p.1 < 2 * π * q.1 ∧ 2 * π * q'.1 < 2 * π * p'.1 ∨
        2 * π * q.1 < 2 * π * p.1 ∧ 2 * π * p'.1 < 2 * π * q'.1 := by
    intro a b d hab had hbd p hp q hq p' hp' q' hq'
    rcases lt_or_gt_of_ne (htriple a b d hab had hbd p hp q hq) with hlt | hlt
    · exact .inl ⟨mul_lt_mul_of_pos_left hlt hpos, mul_lt_mul_of_pos_left
        ((hord a b d hab had hbd p hp q hq p' hp' q' hq').1 hlt) hpos⟩
    · exact .inr ⟨mul_lt_mul_of_pos_left hlt hpos, mul_lt_mul_of_pos_left
        ((hord a d b had hab hbd.symm q hq p hp q' hq' p' hp').1 hlt) hpos⟩
  have h3 : ∀ {P : Fin 3 → Prop}, (∃ a, P a) ↔ P 0 ∨ P 1 ∨ P 2 := fun {P} => by
    simp [Fin.exists_fin_succ]
  simp only [h3] at hc
  refine ⟨c, r, _, _, _, _, _, _, _, _, _, scalePair x, scalePair y, scalePair z, scalePair x',
    scalePair y', scalePair z', fun l u hi hj hk => hc.1 l u (by simp [hi, hj, hk]),
    ⟨hc.2.1, hs 0, hs 1, hs 2, hmeet 0 1 (by simp) x hx, hmeet 0 2 (by simp) y hy,
      hmeet 1 2 (by simp) z hz, (hover 0 1 (by simp)).1 x mx, (hover 0 2 (by simp)).1 y my,
      (hover 1 2 (by simp)).1 z mz⟩,
    ⟨hc.2.2, hs' 0, hs' 1, hs' 2, hmeet' 0 1 (by simp) x' hx', hmeet' 0 2 (by simp) y' hy',
      hmeet' 1 2 (by simp) z' hz', (hover 0 1 (by simp)).2 x' mx', (hover 0 2 (by simp)).2 y' my',
      (hover 1 2 (by simp)).2 z' mz'⟩, ?_, ?_, ?_⟩
  · exact horder 0 1 2 (by simp) (by simp) (by simp) x mx y my x' mx' y' my'
  · exact horder 1 0 2 (by simp) (by simp) (by simp) _ (swap_mem_mutualCrossings mx) z mz _
      (swap_mem_mutualCrossings mx') z' mz'
  · exact horder 2 0 1 (by simp) (by simp) (by simp) _ (swap_mem_mutualCrossings my) _
      (swap_mem_mutualCrossings mz) _ (swap_mem_mutualCrossings my') _
      (swap_mem_mutualCrossings mz')

/-- From the official third move to that of the proofs. -/
theorem exists_slidesTriangle_of_isOmega3 {σ : Equiv.Perm (Fin n)}
    (h : D.IsOmega3 (D'.reindex σ)) :
    ∃ arc : Fin 3 → Canon.DiagramArc n,
      Canon.PlaneDiagram.SlidesTriangle (toPeriodOne D) (toPeriodOne D') σ arc := by
  obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩ := h
  have hr := h.radius_pos
  obtain ⟨⟨ix, iy⟩, ⟨jx, jz⟩, ky, kz⟩ := h.mem_Ioo
  have l0 := ix.1.trans ix.2
  have l1 := jx.1.trans jx.2
  have l2 := ky.1.trans ky.2
  have t0 := h.top_lt_add_two_pi
  have t1 := h.middle_lt_add_two_pi
  have t2 := Diagram.PlaneDiagram.lt_add_two_pi_of_arcSelfMeet_eq_empty h.2.1.2.2.2.1
  let arc : Fin 3 → Canon.DiagramArc n :=
    ![arcOf i a b l0 t0, arcOf j a' b' l1 t1, arcOf k a'' b'' l2 t2]
  have s0 : arcStart (arc 0) = a := arcStart_arcOf i a b l0 t0
  have f0 : arcFinish (arc 0) = b := arcFinish_arcOf i a b l0 t0
  have i0 : (arc 0).component = i := rfl
  have s1 : arcStart (arc 1) = a' := arcStart_arcOf j a' b' l1 t1
  have f1 : arcFinish (arc 1) = b' := arcFinish_arcOf j a' b' l1 t1
  have i1 : (arc 1).component = j := rfl
  have s2 : arcStart (arc 2) = a'' := arcStart_arcOf k a'' b'' l2 t2
  have f2 : arcFinish (arc 2) = b'' := arcFinish_arcOf k a'' b'' l2 t2
  have i2 : (arc 2).component = k := rfl
  have hdis01 : ∀ p, (arc 0).Contains p → ¬ (arc 1).Contains p := fun p hp hp' => by
    obtain ⟨u, hu, v, hv, hi, m, hm⟩ := exists_sameParam_of_contains hp hp'
    rw [s0, f0] at hu
    rw [s1, f1] at hv
    exact (h.not_onArc.1 u hu).1 ⟨hi, -m, by
      push_cast
      rwa [show u + -m * (2 * π) = v by linarith]⟩
  have hdis02 : ∀ p, (arc 0).Contains p → ¬ (arc 2).Contains p := fun p hp hp' => by
    obtain ⟨u, hu, v, hv, hi, m, hm⟩ := exists_sameParam_of_contains hp hp'
    rw [s0, f0] at hu
    rw [s2, f2] at hv
    exact (h.not_onArc.1 u hu).2 ⟨hi, -m, by
      push_cast
      rwa [show u + -m * (2 * π) = v by linarith]⟩
  have hdis12 : ∀ p, (arc 1).Contains p → ¬ (arc 2).Contains p := fun p hp hp' => by
    obtain ⟨u, hu, v, hv, hi, m, hm⟩ := exists_sameParam_of_contains hp hp'
    rw [s1, f1] at hu
    rw [s2, f2] at hv
    exact (h.not_onArc.2.1 u hu).2 ⟨hi, -m, by
      push_cast
      rwa [show u + -m * (2 * π) = v by linarith]⟩
  have hdis : ∀ a b p, (arc a).Contains p → (arc b).Contains p → a = b := by
    intro a b p ha hb
    fin_cases a <;> fin_cases b
    exacts [rfl, absurd hb (hdis01 p ha), absurd hb (hdis02 p ha), absurd ha (hdis01 p hb), rfl,
      absurd hb (hdis12 p ha), absurd ha (hdis02 p hb), absurd ha (hdis12 p hb), rfl]
  have hD : EndsClear D arc := by
    intro l
    fin_cases l
    · refine ⟨?_, ?_⟩
      · change D i (arcStart (arc 0)) ∉ _
        rw [s0]
        exact h.notMem_crossings_top (Set.left_mem_Icc.2 l0.le) ix.1.ne iy.1.ne
      · change D i (arcFinish (arc 0)) ∉ _
        rw [f0]
        exact h.notMem_crossings_top (Set.right_mem_Icc.2 l0.le) ix.2.ne' iy.2.ne'
    · refine ⟨?_, ?_⟩
      · change D j (arcStart (arc 1)) ∉ _
        rw [s1]
        exact h.notMem_crossings_middle (Set.left_mem_Icc.2 l1.le) jx.1.ne jz.1.ne
      · change D j (arcFinish (arc 1)) ∉ _
        rw [f1]
        exact h.notMem_crossings_middle (Set.right_mem_Icc.2 l1.le) jx.2.ne'
          jz.2.ne'
    · refine ⟨?_, ?_⟩
      · change D k (arcStart (arc 2)) ∉ _
        rw [s2]
        exact h.notMem_crossings_bottom (Set.left_mem_Icc.2 l2.le) ky.1.ne kz.1.ne
      · change D k (arcFinish (arc 2)) ∉ _
        rw [f2]
        exact h.notMem_crossings_bottom (Set.right_mem_Icc.2 l2.le) ky.2.ne'
          kz.2.ne'
  have h3 : ∀ {P : Fin 3 → Prop}, (∃ a, P a) ↔ P 0 ∨ P 1 ∨ P 2 := fun {P} => by
    simp [Fin.exists_fin_succ]
  have hc : ChangedInDisc D (D'.reindex σ) c r
      (fun l u => ∃ a, OnArc (arc a).component (arcStart (arc a)) (arcFinish (arc a)) l u)
      fun l u => ∃ a, InArc (arc a).component (arcStart (arc a)) (arcFinish (arc a)) l u := by
    simp only [h3, s0, f0, i0, s1, f1, i1, s2, f2, i2]
    exact h.changedInDisc
  have hD' := hD.of_changedInDisc hdis hc
  obtain ⟨x, rfl⟩ := scalePair.surjective x
  obtain ⟨y, rfl⟩ := scalePair.surjective y
  obtain ⟨z, rfl⟩ := scalePair.surjective z
  obtain ⟨x', rfl⟩ := scalePair.surjective x'
  obtain ⟨y', rfl⟩ := scalePair.surjective y'
  obtain ⟨z', rfl⟩ := scalePair.surjective z'
  obtain ⟨-, ⟨-, e0, e1, e2, m01, m02, m12, o0, o1, o2⟩,
    ⟨-, e0', e1', e2', m01', m02', m12', o0', o1', o2'⟩, ord0, ord1, ord2⟩ := h
  rw [← s0, ← f0, ← i0] at e0 e0'
  rw [← s1, ← f1, ← i1] at e1 e1'
  rw [← s2, ← f2, ← i2] at e2 e2'
  rw [← s0, ← f0, ← i0, ← s1, ← f1, ← i1] at m01 m01'
  rw [← s0, ← f0, ← i0, ← s2, ← f2, ← i2] at m02 m02'
  rw [← s1, ← f1, ← i1, ← s2, ← f2, ← i2] at m12 m12'
  rw [arcSelfMeet_eq_image (hD 0).1 (hD 0).2] at e0
  rw [arcSelfMeet_eq_image (hD 1).1 (hD 1).2] at e1
  rw [arcSelfMeet_eq_image (hD 2).1 (hD 2).2] at e2
  rw [arcSelfMeet_eq_image (hD' 0).1 (hD' 0).2] at e0'
  rw [arcSelfMeet_eq_image (hD' 1).1 (hD' 1).2] at e1'
  rw [arcSelfMeet_eq_image (hD' 2).1 (hD' 2).2] at e2'
  rw [arcMeet_eq_image (hD 0) (hD 1) hdis01, ← Set.image_singleton] at m01
  rw [arcMeet_eq_image (hD 0) (hD 2) hdis02, ← Set.image_singleton] at m02
  rw [arcMeet_eq_image (hD 1) (hD 2) hdis12, ← Set.image_singleton] at m12
  rw [arcMeet_eq_image (hD' 0) (hD' 1) hdis01, ← Set.image_singleton] at m01'
  rw [arcMeet_eq_image (hD' 0) (hD' 2) hdis02, ← Set.image_singleton] at m02'
  rw [arcMeet_eq_image (hD' 1) (hD' 2) hdis12, ← Set.image_singleton] at m12'
  replace m01 := scalePair.injective.image_injective m01
  replace m02 := scalePair.injective.image_injective m02
  replace m12 := scalePair.injective.image_injective m12
  replace m01' := scalePair.injective.image_injective m01'
  replace m02' := scalePair.injective.image_injective m02'
  replace m12' := scalePair.injective.image_injective m12'
  -- the crossing of the arcs `a` and `b`, as a pair of parameters in this order
  let M : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → Fin 3 → Fin 3 → ℝ × ℝ := fun x y z =>
    ![![0, x, y], ![x.swap, 0, z], ![y.swap, z.swap, 0]]
  have hM : ∀ a b, a ≠ b → (toPeriodOne D).mutualCrossings (arc a) (arc b) = {M x y z a b} := by
    intro a b hab
    fin_cases a <;> fin_cases b
    exacts [absurd rfl hab, m01, m02, mutualCrossings_swap_eq m01, absurd rfl hab, m12,
      mutualCrossings_swap_eq m02, mutualCrossings_swap_eq m12, absurd rfl hab]
  have hM' : ∀ a b, a ≠ b → (toPeriodOne D').mutualCrossings ((arc a).map σ) ((arc b).map σ) =
      {M x' y' z' a b} := by
    intro a b hab
    fin_cases a <;> fin_cases b
    exacts [absurd rfl hab, m01', m02', mutualCrossings_swap_eq m01', absurd rfl hab, m12',
      mutualCrossings_swap_eq m02', mutualCrossings_swap_eq m12', absurd rfl hab]
  have hpos : 0 < 2 * π := by positivity
  have hord : ∀ {s t s' t' : ℝ}, (2 * π * s < 2 * π * t ∧ 2 * π * t' < 2 * π * s' ∨
      2 * π * t < 2 * π * s ∧ 2 * π * s' < 2 * π * t') →
      (s < t ↔ t' < s') ∧ (t < s ↔ s' < t') := by
    intro s t s' t' h
    simp only [mul_lt_mul_iff_right₀ hpos] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨iff_of_true h h', iff_of_false h.not_gt h'.not_gt⟩
    · exact ⟨iff_of_false h.not_gt h'.not_gt, iff_of_true h h'⟩
  refine ⟨arc, (isLocalChange_iff σ).2 ⟨⟨c, r, hr, hc⟩, hdis, hD, hD'⟩, fun a => ?_,
    fun a b hab => ?_, fun a b hab => ?_, fun a b d hab had hbd p hp q hq p' hp' q' hq' => ?_⟩
  · fin_cases a
    exacts [⟨Set.image_eq_empty.1 e0, Set.image_eq_empty.1 e0'⟩,
      ⟨Set.image_eq_empty.1 e1, Set.image_eq_empty.1 e1'⟩,
      ⟨Set.image_eq_empty.1 e2, Set.image_eq_empty.1 e2'⟩]
  · exact ⟨Set.encard_eq_one.2 ⟨_, hM a b hab⟩, Set.encard_eq_one.2 ⟨_, hM' a b hab⟩⟩
  · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain rfl := Set.mem_singleton_iff.1 (hM a b hab.ne ▸ hp)
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | skip
      exacts [o0, o1, o2]
    · obtain rfl := Set.mem_singleton_iff.1 (hM' a b hab.ne ▸ hp)
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | skip
      exacts [o0', o1', o2']
  · obtain rfl := Set.mem_singleton_iff.1 (hM a b hab ▸ hp)
    obtain rfl := Set.mem_singleton_iff.1 (hM a d had ▸ hq)
    obtain rfl := Set.mem_singleton_iff.1 (hM' a b hab ▸ hp')
    obtain rfl := Set.mem_singleton_iff.1 (hM' a d had ▸ hq')
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | skip
    all_goals fin_cases d <;> first | exact absurd rfl had | exact absurd rfl hbd | skip
    exacts [(hord ord0).1, (hord ord0).2, (hord ord1).1, (hord ord1).2, (hord ord2).1,
      (hord ord2).2]

/-- **The third Reidemeister move** of the proofs is the official one, up to a renumbering of the
curves. -/
theorem isOmega3_iff : Canon.PlaneDiagram.IsOmega3 (toPeriodOne D) (toPeriodOne D') ↔
    ∃ σ : Equiv.Perm (Fin n), D.IsOmega3 (D'.reindex σ) :=
  ⟨fun ⟨e, _, h⟩ => ⟨e, exists_slidesTriangle_of_slidesTriangle h⟩,
    fun ⟨σ, h⟩ => ⟨σ, exists_slidesTriangle_of_isOmega3 h⟩⟩

end Published2.Links.PlaneDiagram
