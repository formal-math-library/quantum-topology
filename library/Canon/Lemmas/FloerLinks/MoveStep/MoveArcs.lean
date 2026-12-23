/-
The arcs and crossings of a positive move in its round disc.
-/
import Canon.Lemmas.FloerLinks.MoveStep.ArcPair
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Positive
import Canon.Lemmas.FoamCategories.Reidemeister.NormalizedMaps

/-!
# The arcs of a move

The two diagrams of a kink, a bigon or a positive triangle meet the disc in the same one, two or
three arcs.  The crossings on the arcs, each given as the over parameter and the under parameter
with their arcs, are those of the move.

## Main definitions

* `FloerLinks.MoveStep.arcCrossings`: the crossings of a diagram on arcs, over first.
* `FloerLinks.MoveStep.IsMoveArcs`: arcs with the crossings of a positive move.

## Main results

* `FloerLinks.MoveStep.exists_isMoveArcs_kink`, `exists_isMoveArcs_bigon`,
  `exists_isMoveArcs_triangle`: the three moves have such arcs.
-/

noncomputable section

open Set Metric
open scoped ContDiff

open Diagram (SameParam PlaneDiagram planeDet)
open Diagram.PlaneDiagram (OnArc InArc onArc_of_mem inArc_of_mem)
open FoamCat (IsMoveKind)

namespace FloerLinks.MoveStep

variable {n : ℕ} {a : ℕ}

/-- The crossings of two parameters on the arcs, the over one first. -/
def arcCrossings (D : PlaneDiagram n) (I : Fin a → Fin n) (lo hi : Fin a → ℝ) :
    Set ((Fin a × ℝ) × Fin a × ℝ) :=
  {y | y.1.2 ∈ Icc (lo y.1.1) (hi y.1.1) ∧ y.2.2 ∈ Icc (lo y.2.1) (hi y.2.1) ∧
    D (I y.1.1) y.1.2 = D (I y.2.1) y.2.2 ∧ ¬ SameParam (I y.1.1) (I y.2.1) y.1.2 y.2.2 ∧
      D.IsOver (I y.1.1) y.1.2}

/-- Two diagrams differ on arcs in a round disc, carrying the crossings of a positive move: their
numbers are those of a move, no arc of several crosses itself, in a second move one arc is over at
both crossings, and in a third move three layers cross pairwise, in a positive triangle, along
each arc in opposite orders. -/
structure IsMoveArcs (D : Fin 2 → PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (I : Fin a → Fin n) (lo hi : Fin a → ℝ) : Prop where
  pair : IsArcPair (fun e => ⇑(D e)) c r I lo hi
  over_agree : ∀ j u, ¬ InArcs I lo hi j u → ((D 1).IsOver j u ↔ (D 0).IsOver j u)
  finite : ∀ e, (arcCrossings (D e) I lo hi).Finite
  kind : IsMoveKind a (arcCrossings (D 0) I lo hi).ncard (arcCrossings (D 1) I lo hi).ncard
  apart : 2 ≤ a → ∀ e, ∀ y ∈ arcCrossings (D e) I lo hi, y.1.1 ≠ y.2.1
  second : a = 2 → ∀ e, ∀ y ∈ arcCrossings (D e) I lo hi, ∀ y' ∈ arcCrossings (D e) I lo hi,
    y.1.1 = y'.1.1
  third : a = 3 → ∃ (T M B : Fin a) (X Y Z : Fin 2 → ℝ × ℝ), T ≠ M ∧ T ≠ B ∧ M ≠ B ∧
    (∀ e, arcCrossings (D e) I lo hi = {((T, (X e).1), M, (X e).2), ((T, (Y e).1), B, (Y e).2),
      ((M, (Z e).1), B, (Z e).2)}) ∧
    CyclicThird.IsPositiveSigns
      (planeDet (deriv (D 0 (I T)) (X 0).1) (deriv (D 0 (I M)) (X 0).2))
      (planeDet (deriv (D 0 (I T)) (Y 0).1) (deriv (D 0 (I B)) (Y 0).2))
      (planeDet (deriv (D 0 (I M)) (Z 0).1) (deriv (D 0 (I B)) (Z 0).2)) ∧
    ((X 0).1 < (Y 0).1 ∧ (Y 1).1 < (X 1).1 ∨ (Y 0).1 < (X 0).1 ∧ (X 1).1 < (Y 1).1) ∧
    ((X 0).2 < (Z 0).1 ∧ (Z 1).1 < (X 1).2 ∨ (Z 0).1 < (X 0).2 ∧ (X 1).2 < (Z 1).1) ∧
    ((Y 0).2 < (Z 0).2 ∧ (Z 1).2 < (Y 1).2 ∨ (Z 0).2 < (Y 0).2 ∧ (Y 1).2 < (Z 1).2)

/-- Crossings on an arc are its double points, either parameter over. -/
theorem mem_arcSelfMeet_of_mem {D : PlaneDiagram n} {I : Fin a → Fin n} {lo hi : Fin a → ℝ}
    {y : (Fin a × ℝ) × Fin a × ℝ} (hy : y ∈ arcCrossings D I lo hi) (he : y.1.1 = y.2.1) :
    (y.1.2, y.2.2) ∈ D.arcSelfMeet (I y.1.1) (lo y.1.1) (hi y.1.1) ∨
      (y.2.2, y.1.2) ∈ D.arcSelfMeet (I y.1.1) (lo y.1.1) (hi y.1.1) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hy
  rw [← he] at h2 h3 h4
  have hne : y.1.2 ≠ y.2.2 := fun e => h4 ⟨rfl, 0, by simp [e]⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Or.inl ⟨h1, h2, hlt, h3⟩
  · exact Or.inr ⟨h2, h1, hlt, h3.symm⟩

/-- Two diagrams changed on arcs that carry their crossings inside form a pair of arcs. -/
theorem isArcPair_of_changed {D : Fin 2 → PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {I : Fin a → Fin n} {lo hi : Fin a → ℝ} (hr : 0 < r)
    (hch : PlaneDiagram.ChangedInDisc (D 0) (D 1) c r (OnArcs I lo hi) (InArcs I lo hi))
    (hlt : ∀ q, lo q < hi q) (hshort : ∀ q, hi q < lo q + 2 * Real.pi)
    (hdisj : ∀ q q' j u, OnArc (I q) (lo q) (hi q) j u → OnArc (I q') (lo q') (hi q') j u → q = q')
    (hball : ∀ e, ∀ y ∈ arcCrossings (D e) I lo hi, D e (I y.1.1) y.1.2 ∈ ball c r) :
    IsArcPair (fun e => ⇑(D e)) c r I lo hi := by
  have hmeet : ∀ e, (D e).MeetsDisc c r (OnArcs I lo hi) (InArcs I lo hi) :=
    Fin.forall_fin_two.2 ⟨hch.2.1, hch.2.2⟩
  have hend : ∀ e q s, s ∈ Icc (lo q) (hi q) → ¬ InArc (I q) (lo q) (hi q) (I q) s →
      ∀ j u, D e j u = D e (I q) s → SameParam j (I q) u s := by
    intro e q s hs hnot j u he
    by_contra hne
    have hnb : D e (I q) s ∉ ball c r := fun hb => by
      obtain ⟨q', hq'⟩ := ((hmeet e).2 _ _).1 hb
      exact hnot (hdisj q' q _ _ hq'.onArc (onArc_of_mem hs) ▸ hq')
    obtain ⟨q', hq'⟩ := ((hmeet e).1 j u).1
      (he ▸ ((hmeet e).1 _ _).2 ⟨q, onArc_of_mem hs⟩)
    obtain ⟨v, hv, hjv⟩ := hq'.exists_sameParam
    have he' : D e (I q') v = D e (I q) s := ((D e).apply_eq_of_sameParam hjv).symm.trans he
    have hne' : ¬ SameParam (I q') (I q) v s := fun h => hne (hjv.trans h)
    by_cases ho : (D e).IsOver (I q') v
    · exact hnb (he' ▸ hball e ((q', v), q, s) ⟨hv, hs, he', hne', ho⟩)
    · exact hnb (hball e ((q, s), q', v) ⟨hs, hv, he'.symm, fun h => hne' h.symm,
        not_not.1 fun h => ho (((D e).isOver_xor he' hne').2 h)⟩)
  exact
    { contDiff := fun e i => (D e).contDiff i
      periodic := fun e i => (D e).periodic i
      deriv_ne := fun e i u => (D e).deriv_ne_zero i u
      pos := hr
      lt := hlt
      short := hshort
      closed_iff := fun e j u => (hmeet e).1 j u
      open_iff := fun e j u => (hmeet e).2 j u
      agree := fun j u hu => (hch.1 j u hu).1.symm
      lo_simple := fun q e j u he =>
        hend e q _ ⟨le_rfl, (hlt q).le⟩ (PlaneDiagram.not_inArc_left (hshort q)) j u he
      hi_simple := fun q e j u he =>
        hend e q _ ⟨(hlt q).le, le_rfl⟩ (PlaneDiagram.not_inArc_right (hshort q)) j u he
      disjoint := hdisj }

variable {D H : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- The arc of a kink. -/
theorem exists_isMoveArcs_kink {i : Fin n} {α β s t : ℝ} (h : D.AddsKink H c r i α β s t) :
    IsMoveArcs ![D, H] c r (fun _ : Fin 1 => i) (fun _ => α) (fun _ => β) := by
  set I : Fin 1 → Fin n := fun _ => i
  set lo : Fin 1 → ℝ := fun _ => α
  set hi : Fin 1 → ℝ := fun _ => β
  have hD : arcCrossings D I lo hi = ∅ := eq_empty_of_forall_notMem fun y hy => by
    rcases mem_arcSelfMeet_of_mem hy (Subsingleton.elim _ _) with hm | hm <;>
      · rw [h.2.1] at hm
        exact hm
  have hne : ¬ SameParam i i s t := fun hs => h.lt.ne
    (PlaneDiagram.eq_of_sameParam_of_mem_Icc h.lt_add_two_pi h.mem_arcSelfMeet.1
      h.mem_arcSelfMeet.2.1 hs)
  obtain ⟨y₀, hH, hy₀⟩ : ∃ y₀ : (Fin 1 × ℝ) × Fin 1 × ℝ, arcCrossings H I lo hi = {y₀} ∧
      H (I y₀.1.1) y₀.1.2 ∈ ball c r := by
    have hm := h.mem_arcSelfMeet
    have hall : ∀ y ∈ arcCrossings H I lo hi, y = ((0, s), 0, t) ∨ y = ((0, t), 0, s) :=
        fun y hy => by
      rcases mem_arcSelfMeet_of_mem hy (Subsingleton.elim _ _) with hm' | hm' <;>
        rw [h.2.2, mem_singleton_iff, Prod.mk.injEq] at hm'
      · exact Or.inl (Prod.ext (Prod.ext (Subsingleton.elim _ _) hm'.1)
          (Prod.ext (Subsingleton.elim _ _) hm'.2))
      · exact Or.inr (Prod.ext (Prod.ext (Subsingleton.elim _ _) hm'.2)
          (Prod.ext (Subsingleton.elim _ _) hm'.1))
    have hball := h.apply_mem_ball
    by_cases ho : H.IsOver i s
    · refine ⟨((0, s), 0, t), Set.ext fun y => ⟨fun hy => ?_, ?_⟩, hball⟩
      · rcases hall y hy with rfl | rfl
        · rfl
        · exact absurd ho ((H.isOver_xor h.apply_eq.symm fun h' => hne h'.symm).1 hy.2.2.2.2)
      · rintro rfl
        exact ⟨hm.1, hm.2.1, h.apply_eq, hne, ho⟩
    · refine ⟨((0, t), 0, s), Set.ext fun y => ⟨fun hy => ?_, ?_⟩, by
        show H i t ∈ ball c r
        rw [← h.apply_eq]
        exact hball⟩
      · rcases hall y hy with rfl | rfl
        · exact absurd hy.2.2.2.2 ho
        · rfl
      · rintro rfl
        exact ⟨hm.2.1, hm.1, h.apply_eq.symm, fun h' => hne h'.symm,
          not_not.1 fun h' => ho ((H.isOver_xor h.apply_eq hne).2 h')⟩
  have hA : OnArcs I lo hi = OnArc i α β := funext fun j => funext fun u =>
    propext ⟨fun ⟨_, hq⟩ => hq, fun hq => ⟨0, hq⟩⟩
  have hB : InArcs I lo hi = InArc i α β := funext fun j => funext fun u =>
    propext ⟨fun ⟨_, hq⟩ => hq, fun hq => ⟨0, hq⟩⟩
  have hch : D.ChangedInDisc H c r (OnArcs I lo hi) (InArcs I lo hi) := by
    rw [hA, hB]
    exact h.1
  refine ⟨isArcPair_of_changed h.radius_pos hch (fun _ => h.left_lt_right)
    (fun _ => h.lt_add_two_pi) (fun q q' _ _ _ _ => Subsingleton.elim q q')
    (Fin.forall_fin_two.2 ⟨fun y hy => by simp [hD] at hy, fun y hy => ?_⟩),
    fun j u hu => (hch.1 j u hu).2,
    Fin.forall_fin_two.2 ⟨by simp [hD], by simp [hH]⟩,
    Or.inr (Or.inl ⟨rfl, by simp [hD], by simp [hH]⟩),
    fun h2 => absurd h2 (by norm_num), fun h2 => absurd h2 (by norm_num),
    fun h3 => absurd h3 (by norm_num)⟩
  obtain rfl : y = y₀ := by simpa [hH] using hy
  exact hy₀

/-- The arcs of a bigon. -/
theorem exists_isMoveArcs_bigon {i j : Fin n} {α β α' β' : ℝ} {p q : ℝ × ℝ}
    (h : D.AddsBigon H c r i j α β α' β' p q) :
    IsMoveArcs ![D, H] c r ![i, j] ![α, α'] ![β, β'] := by
  set I : Fin 2 → Fin n := ![i, j]
  set lo : Fin 2 → ℝ := ![α, α']
  set hi : Fin 2 → ℝ := ![β, β']
  obtain ⟨hch₀, s1, s2, s3, s4, s5, s6, hpq, o1, o2⟩ := id h
  have hD : arcCrossings D I lo hi = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨⟨a₁, u⟩, a₂, v⟩ hy
    fin_cases a₁ <;> fin_cases a₂
    · rcases mem_arcSelfMeet_of_mem hy rfl with hm | hm <;> simp [I, lo, hi, s1] at hm
    · obtain ⟨h1, h2, h3, -⟩ := hy
      exact (s3 ▸ (⟨h1, h2, h3⟩ : (u, v) ∈ D.arcMeet i α β j α' β') : (u, v) ∈ (∅ : Set (ℝ × ℝ)))
    · obtain ⟨h1, h2, h3, -⟩ := hy
      exact (s3 ▸ (⟨h2, h1, h3.symm⟩ : (v, u) ∈ D.arcMeet i α β j α' β') :
        (v, u) ∈ (∅ : Set (ℝ × ℝ)))
    · rcases mem_arcSelfMeet_of_mem hy rfl with hm | hm <;> simp [I, lo, hi, s2] at hm
  have hH : arcCrossings H I lo hi = {((0, p.1), 1, p.2), ((0, q.1), 1, q.2)} := by
    ext ⟨⟨a₁, u⟩, a₂, v⟩
    constructor
    · intro hy
      fin_cases a₁ <;> fin_cases a₂
      · rcases mem_arcSelfMeet_of_mem hy rfl with hm | hm <;> simp [I, lo, hi, s4] at hm
      · obtain ⟨h1, h2, h3, -⟩ := hy
        have hm : (u, v) ∈ ({p, q} : Set (ℝ × ℝ)) := s6 ▸ ⟨h1, h2, h3⟩
        rcases hm with rfl | rfl <;> simp
      · obtain ⟨h1, h2, h3, -, h5⟩ := hy
        have hm : (v, u) ∈ ({p, q} : Set (ℝ × ℝ)) := s6 ▸ ⟨h2, h1, h3.symm⟩
        rcases hm with rfl | rfl
        exacts [absurd h5 h.not_isOver_snd.1, absurd h5 h.not_isOver_snd.2]
      · rcases mem_arcSelfMeet_of_mem hy rfl with hm | hm <;> simp [I, lo, hi, s5] at hm
    · rintro (he | he) <;> simp only [mem_singleton_iff, Prod.mk.injEq] at he <;>
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
      · exact ⟨h.fst_mem_arcMeet.1, h.fst_mem_arcMeet.2.1, h.fst_mem_arcMeet.2.2,
          h.not_sameParam h.fst_mem_arcMeet.1 h.fst_mem_arcMeet.2.1, o1⟩
      · exact ⟨h.snd_mem_arcMeet.1, h.snd_mem_arcMeet.2.1, h.snd_mem_arcMeet.2.2,
          h.not_sameParam h.snd_mem_arcMeet.1 h.snd_mem_arcMeet.2.1, o2⟩
  have hA : OnArcs I lo hi = fun k u => OnArc i α β k u ∨ OnArc j α' β' k u :=
    funext fun k => funext fun u => propext (Fin.exists_fin_two.trans Iff.rfl)
  have hB : InArcs I lo hi = fun k u => InArc i α β k u ∨ InArc j α' β' k u :=
    funext fun k => funext fun u => propext (Fin.exists_fin_two.trans Iff.rfl)
  have hch : D.ChangedInDisc H c r (OnArcs I lo hi) (InArcs I lo hi) := by
    rw [hA, hB]
    exact hch₀
  have hne2 := h.snd_ne
  have hlt : ∀ a, lo a < hi a := Fin.forall_fin_two.2 ⟨show α < β by
      linarith [h.fst_mem_arcMeet.1.1, h.snd_mem_arcMeet.1.2], show α' < β' by
      by_contra hle
      exact hne2 (by linarith [h.fst_mem_arcMeet.2.1.1, h.fst_mem_arcMeet.2.1.2,
        h.snd_mem_arcMeet.2.1.1, h.snd_mem_arcMeet.2.1.2])⟩
  have hdisj : ∀ a a' k u, OnArc (I a) (lo a) (hi a) k u → OnArc (I a') (lo a') (hi a') k u →
      a = a' := by
    have key : ∀ k u, OnArc i α β k u → OnArc j α' β' k u → False := fun k u h1 h2 => by
      obtain ⟨w, hw, -⟩ := D.exists_mem_arcMeet_of_onArc h1 h2 rfl rfl
      rw [s3] at hw
      exact hw
    intro a a' k u h1 h2
    fin_cases a <;> fin_cases a' <;>
      first | rfl | exact (key k u h1 h2).elim | exact (key k u h2 h1).elim
  refine ⟨isArcPair_of_changed h.radius_pos hch hlt
    (Fin.forall_fin_two.2 ⟨h.lt_add_two_pi, h.lt_add_two_pi'⟩) hdisj
    (Fin.forall_fin_two.2 ⟨fun y hy => by simp [hD] at hy, fun y hy => ?_⟩),
    fun k u hu => (hch.1 k u hu).2,
    Fin.forall_fin_two.2 ⟨by simp [hD], by simp [hH]⟩,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [hD], by
      rw [show (![D, H] 1) = H from rfl, hH, ncard_pair]
      exact fun he => hpq.ne (congrArg (fun y => y.1.2) he)⟩))),
    fun _ => Fin.forall_fin_two.2 ⟨by simp [hD], by simp [hH]⟩,
    fun _ => Fin.forall_fin_two.2 ⟨by simp [hD], by simp [hH]⟩,
    fun h3 => absurd h3 (by norm_num)⟩
  replace hy : y ∈ arcCrossings H I lo hi := hy
  rw [hH] at hy
  rcases hy with rfl | rfl
  exacts [h.apply_mem_ball h.fst_mem_arcMeet, h.apply_mem_ball h.snd_mem_arcMeet]

/-- The crossings on the three arcs of a triangle. -/
theorem arcCrossings_triangle {i j k : Fin n} {α β α' β' α'' β'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : D.SlidesTriangle H c r i j k α β α' β' α'' β'' x y z x' y' z') :
    arcCrossings D ![i, j, k] ![α, α', α''] ![β, β', β''] =
      {(((0 : Fin 3), x.1), 1, x.2), ((0, y.1), 2, y.2), ((1, z.1), 2, z.2)} := by
  obtain ⟨-, s1, s2, s3, m1, m2, m3, o1, o2, o3⟩ := id h.2.1
  have hx := h.2.1.mem_top_middle
  have hy := h.2.1.mem_top_bottom
  have hz := h.2.1.mem_middle_bottom
  have n1 := h.not_sameParam_top_middle
  have n2 := h.not_sameParam_top_bottom
  have n3 := h.not_sameParam_middle_bottom
  ext ⟨⟨a₁, u⟩, a₂, v⟩
  constructor
  · intro hy'
    fin_cases a₁ <;> fin_cases a₂
    · rcases mem_arcSelfMeet_of_mem hy' rfl with hm | hm <;> simp [s1] at hm
    · obtain ⟨h1, h2, h3, -⟩ := hy'
      have hm : (u, v) ∈ ({x} : Set (ℝ × ℝ)) := m1 ▸ ⟨h1, h2, h3⟩
      obtain rfl := mem_singleton_iff.1 hm
      simp
    · obtain ⟨h1, h2, h3, -⟩ := hy'
      have hm : (u, v) ∈ ({y} : Set (ℝ × ℝ)) := m2 ▸ ⟨h1, h2, h3⟩
      obtain rfl := mem_singleton_iff.1 hm
      simp
    · obtain ⟨h1, h2, h3, -, h5⟩ := hy'
      have hm : (v, u) ∈ ({x} : Set (ℝ × ℝ)) := m1 ▸ ⟨h2, h1, h3.symm⟩
      obtain rfl := mem_singleton_iff.1 hm
      exact absurd h5 ((D.isOver_xor hx.2.2 n1).1 o1)
    · rcases mem_arcSelfMeet_of_mem hy' rfl with hm | hm <;> simp [s2] at hm
    · obtain ⟨h1, h2, h3, -⟩ := hy'
      have hm : (u, v) ∈ ({z} : Set (ℝ × ℝ)) := m3 ▸ ⟨h1, h2, h3⟩
      obtain rfl := mem_singleton_iff.1 hm
      simp
    · obtain ⟨h1, h2, h3, -, h5⟩ := hy'
      have hm : (v, u) ∈ ({y} : Set (ℝ × ℝ)) := m2 ▸ ⟨h2, h1, h3.symm⟩
      obtain rfl := mem_singleton_iff.1 hm
      exact absurd h5 ((D.isOver_xor hy.2.2 n2).1 o2)
    · obtain ⟨h1, h2, h3, -, h5⟩ := hy'
      have hm : (v, u) ∈ ({z} : Set (ℝ × ℝ)) := m3 ▸ ⟨h2, h1, h3.symm⟩
      obtain rfl := mem_singleton_iff.1 hm
      exact absurd h5 ((D.isOver_xor hz.2.2 n3).1 o3)
    · rcases mem_arcSelfMeet_of_mem hy' rfl with hm | hm <;> simp [s3] at hm
  · rintro (he | he | he) <;> simp only [mem_singleton_iff, Prod.mk.injEq] at he <;>
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    · exact ⟨hx.1, hx.2.1, hx.2.2, n1, o1⟩
    · exact ⟨hy.1, hy.2.1, hy.2.2, n2, o2⟩
    · exact ⟨hz.1, hz.2.1, hz.2.2, n3, o3⟩

/-- The arcs of a positive triangle. -/
theorem exists_isMoveArcs_triangle {i j k : Fin n} {α β α' β' α'' β'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ} (h : D.SlidesTriangle H c r i j k α β α' β' α'' β'' x y z x' y' z')
    (hb : CyclicThird.IsPositiveTriangle D i j k x y z) :
    IsMoveArcs ![D, H] c r ![i, j, k] ![α, α', α''] ![β, β', β''] := by
  set I : Fin 3 → Fin n := ![i, j, k]
  set lo : Fin 3 → ℝ := ![α, α', α'']
  set hi : Fin 3 → ℝ := ![β, β', β'']
  obtain ⟨hag, hT, hT', ho₁, ho₂, ho₃⟩ := id h
  have h' : H.SlidesTriangle D c r i j k α β α' β' α'' β'' x' y' z' x y z :=
    ⟨fun l u h1 h2 h3 => ⟨(hag l u h1 h2 h3).1.symm, (hag l u h1 h2 h3).2.symm⟩, hT', hT,
      by tauto, by tauto, by tauto⟩
  have hD : arcCrossings D I lo hi = _ := arcCrossings_triangle h
  have hH : arcCrossings H I lo hi = _ := arcCrossings_triangle h'
  have hA : OnArcs I lo hi =
      fun l u => OnArc i α β l u ∨ OnArc j α' β' l u ∨ OnArc k α'' β'' l u :=
    funext fun l => funext fun u => propext (by simp [OnArcs, I, lo, hi, Fin.exists_fin_succ])
  have hB : InArcs I lo hi =
      fun l u => InArc i α β l u ∨ InArc j α' β' l u ∨ InArc k α'' β'' l u :=
    funext fun l => funext fun u => propext (by simp [InArcs, I, lo, hi, Fin.exists_fin_succ])
  have hch : D.ChangedInDisc H c r (OnArcs I lo hi) (InArcs I lo hi) := by
    rw [hA, hB]
    exact h.changedInDisc
  have hx := hT.mem_top_middle
  have hy := hT.mem_top_bottom
  have hz := hT.mem_middle_bottom
  have hlt : ∀ a, lo a < hi a := by
    intro a
    fin_cases a <;> simp [lo, hi]
    · rcases ho₁ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
    · rcases ho₂ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith [hx.2.1.1, hx.2.1.2, hz.1.1, hz.1.2]
    · rcases ho₃ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith [hy.2.1.1, hy.2.1.2, hz.2.1.1, hz.2.1.2]
  have hdisj : ∀ a a' l u, OnArc (I a) (lo a) (hi a) l u → OnArc (I a') (lo a') (hi a') l u →
      a = a' := by
    have key : ∀ {i₁ i₂ : Fin n} {a₁ b₁ a₂ b₂ : ℝ} {w : ℝ × ℝ},
        D.arcMeet i₁ a₁ b₁ i₂ a₂ b₂ = {w} → ¬ SameParam i₁ i₂ w.1 w.2 →
        ∀ l u, OnArc i₁ a₁ b₁ l u → OnArc i₂ a₂ b₂ l u → False := by
      intro i₁ i₂ a₁ b₁ a₂ b₂ w hw hne l u h1 h2
      obtain ⟨u₁, hu₁, e₁⟩ := h1.exists_sameParam
      obtain ⟨u₂, hu₂, e₂⟩ := h2.exists_sameParam
      have hm : (u₁, u₂) ∈ D.arcMeet i₁ a₁ b₁ i₂ a₂ b₂ :=
        ⟨hu₁, hu₂, D.apply_eq_of_sameParam (e₁.symm.trans e₂)⟩
      rw [hw, mem_singleton_iff] at hm
      exact hne (hm ▸ e₁.symm.trans e₂)
    have k1 := key hT.2.2.2.2.1 h.not_sameParam_top_middle
    have k2 := key hT.2.2.2.2.2.1 h.not_sameParam_top_bottom
    have k3 := key hT.2.2.2.2.2.2.1 h.not_sameParam_middle_bottom
    intro a a' l u h1 h2
    fin_cases a <;> fin_cases a' <;>
      first | rfl | exact (k1 l u h1 h2).elim | exact (k1 l u h2 h1).elim |
        exact (k2 l u h1 h2).elim | exact (k2 l u h2 h1).elim |
        exact (k3 l u h1 h2).elim | exact (k3 l u h2 h1).elim
  have hcard : ∀ (u v w : ℝ × ℝ), ({(((0 : Fin 3), u.1), 1, u.2), ((0, v.1), 2, v.2),
      ((1, w.1), 2, w.2)} : Set ((Fin 3 × ℝ) × Fin 3 × ℝ)).ncard = 3 := fun u v w =>
    ncard_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  refine ⟨isArcPair_of_changed h.radius_pos hch hlt ?_ hdisj
    (Fin.forall_fin_two.2 ⟨fun w hw => ?_, fun w hw => ?_⟩),
    fun l u hu => (hch.1 l u hu).2,
    Fin.forall_fin_two.2 ⟨by simp [hD], by simp [hH]⟩,
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by simp [hD, hcard],
      by simp [hH, hcard]⟩))),
    fun _ => Fin.forall_fin_two.2 ⟨by simp [hD], by simp [hH]⟩,
    fun h2 => absurd h2 (by norm_num), fun _ => ⟨0, 1, 2, ![x, x'], ![y, y'], ![z, z'],
      by decide, by decide, by decide, Fin.forall_fin_two.2 ⟨hD, hH⟩, hb, ho₁, ho₂, ho₃⟩⟩
  · intro a
    fin_cases a
    exacts [h.top_lt_add_two_pi, h.middle_lt_add_two_pi,
      PlaneDiagram.lt_add_two_pi_of_arcSelfMeet_eq_empty hT.2.2.2.1]
  · replace hw : w ∈ arcCrossings D I lo hi := hw
    rw [hD] at hw
    rcases hw with rfl | rfl | rfl
    exacts [h.apply_top_middle_mem_ball, h.apply_top_bottom_mem_ball,
      h.apply_middle_bottom_mem_ball]
  · replace hw : w ∈ arcCrossings H I lo hi := hw
    rw [hH] at hw
    rcases hw with rfl | rfl | rfl
    exacts [h'.apply_top_middle_mem_ball, h'.apply_top_bottom_mem_ball,
      h'.apply_middle_bottom_mem_ball]

/-- A first or second move run backwards has the same arcs. -/
theorem IsMoveArcs.swap {D : Fin 2 → PlaneDiagram n} {I : Fin a → Fin n} {lo hi : Fin a → ℝ}
    (h : IsMoveArcs D c r I lo hi) (ha : a ≠ 3) : IsMoveArcs ![D 1, D 0] c r I lo hi := by
  obtain ⟨p, o, f, kd, ap, sc, -⟩ := h
  refine ⟨⟨Fin.forall_fin_two.2 ⟨p.contDiff 1, p.contDiff 0⟩,
    Fin.forall_fin_two.2 ⟨p.periodic 1, p.periodic 0⟩,
    Fin.forall_fin_two.2 ⟨p.deriv_ne 1, p.deriv_ne 0⟩, p.pos, p.lt, p.short,
    Fin.forall_fin_two.2 ⟨p.closed_iff 1, p.closed_iff 0⟩,
    Fin.forall_fin_two.2 ⟨p.open_iff 1, p.open_iff 0⟩, fun j u hu => (p.agree j u hu).symm,
    fun q => Fin.forall_fin_two.2 ⟨p.lo_simple q 1, p.lo_simple q 0⟩,
    fun q => Fin.forall_fin_two.2 ⟨p.hi_simple q 1, p.hi_simple q 0⟩, p.disjoint⟩,
    fun j u hu => (o j u hu).symm, Fin.forall_fin_two.2 ⟨f 1, f 0⟩, ?_,
    fun h2 => Fin.forall_fin_two.2 ⟨ap h2 1, ap h2 0⟩,
    fun h2 => Fin.forall_fin_two.2 ⟨sc h2 1, sc h2 0⟩, fun h3 => absurd h3 ha⟩
  rcases kd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
  · exact Or.inl ⟨h1, h3, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3, h2⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h3, h2⟩))
  · exact absurd h1 ha

end FloerLinks.MoveStep

end
