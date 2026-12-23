/-
Moves of webs that respect levels.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsCut
import Canon.Lemmas.LinkPoly.FoamEvaluation.CollarStar
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackLaws
import Mathlib.Data.Set.Function
import Mathlib.Tactic.LinearCombination

/-!
# Moves that respect levels

A web whose segments join consecutive levels is moved by a map of its points that keeps the order
of the levels and the order on every level.  The segments between two levels are ordered sideways,
and the move keeps this order, so at every point it keeps the cyclic order of the segments.

* `GlFoam.IsLevelMove.symm`: it can be undone.
* `GlFoam.IsLevelMove.band`: segments have the same two levels or are apart.
* `GlFoam.IsLevelMove.sideways`: segments with the same levels are ordered.
-/

namespace GlFoam

namespace PlaneWeb

/-- Two points of one level and abscissa are one. -/
theorem ext_level {ε : ℝ} {p q : ℝ × ℝ} (hl : level ε p = level ε q) (hx : p.1 = q.1) : p = q := by
  refine Prod.ext hx ?_
  simp only [level, hx] at hl
  linarith

/-- The lower end of a segment. -/
noncomputable def lowEnd (Γ : PlaneWeb) (ε : ℝ) (e : Fin Γ.numEdges) : ℝ × ℝ :=
  if level ε (Γ.tail e) < level ε (Γ.head e) then Γ.tail e else Γ.head e

/-- The upper end of a segment. -/
noncomputable def highEnd (Γ : PlaneWeb) (ε : ℝ) (e : Fin Γ.numEdges) : ℝ × ℝ :=
  if level ε (Γ.tail e) < level ε (Γ.head e) then Γ.head e else Γ.tail e

/-- The lower and upper end are the two ends. -/
theorem low_high_cases (Γ : PlaneWeb) (ε : ℝ) (e : Fin Γ.numEdges) :
    (Γ.lowEnd ε e = Γ.tail e ∧ Γ.highEnd ε e = Γ.head e) ∨
      (Γ.lowEnd ε e = Γ.head e ∧ Γ.highEnd ε e = Γ.tail e) := by
  unfold lowEnd highEnd
  split_ifs <;> simp

end PlaneWeb

namespace IsLevelMove

open PlaneWeb

variable {Γ Γ' : PlaneWeb} {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges} {f : ℝ × ℝ → ℝ × ℝ} {ε : ℝ}
  (h : IsLevelMove Γ Γ' σ f ε)
include h

/-- Equal levels stay equal. -/
theorem level_eq_iff {p q : ℝ × ℝ} (hp : p ∈ Γ.points) (hq : q ∈ Γ.points) :
    level ε p = level ε q ↔ level ε (f p) = level ε (f q) := by
  have h₁ := (h.order p hp q hq).1
  have h₂ := (h.order q hq p hp).1
  constructor <;> intro e <;>
    rcases lt_trichotomy (level ε (f p)) (level ε (f q)) with hl | hl | hl
  · exact absurd (h₁.2 hl) (by rw [e]; exact lt_irrefl _)
  · exact hl
  · exact absurd (h₂.2 hl) (by rw [e]; exact lt_irrefl _)
  · exact absurd e hl.ne
  · exact le_antisymm (le_of_not_gt fun hg => hl.not_gt (h₂.1 hg))
      (le_of_not_gt fun hg => hl.not_lt (h₁.1 hg))
  · exact absurd e hl.ne'

/-- On a level the weak order is kept. -/
theorem fst_le_iff {p q : ℝ × ℝ} (hp : p ∈ Γ.points) (hq : q ∈ Γ.points)
    (hl : level ε p = level ε q) : p.1 ≤ q.1 ↔ (f p).1 ≤ (f q).1 := by
  rw [← not_lt, ← not_lt, ((h.order q hq p hp).2 hl.symm)]

/-- The points go onto the points. -/
theorem mem_points_iff {q : ℝ × ℝ} : q ∈ Γ'.points ↔ ∃ p ∈ Γ.points, f p = q := by
  classical
  simp only [points, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨e, rfl⟩ | ⟨e, rfl⟩) <;> obtain ⟨e, rfl⟩ := σ.surjective e
    · exact ⟨_, Or.inl ⟨e, rfl⟩, (h.tail_eq e).symm⟩
    · exact ⟨_, Or.inr ⟨e, rfl⟩, (h.head_eq e).symm⟩
  · rintro ⟨_, ⟨e, rfl⟩ | ⟨e, rfl⟩, rfl⟩
    · exact Or.inl ⟨σ e, h.tail_eq e⟩
    · exact Or.inr ⟨σ e, h.head_eq e⟩

/-- The move back. -/
theorem symm : IsLevelMove Γ' Γ σ.symm (Function.invFunOn f Γ.points) ε := by
  have hinv : ∀ p ∈ Γ.points, Function.invFunOn f Γ.points (f p) = p := fun p hp =>
    (show Set.InjOn f Γ.points from fun _ hp _ hq e => h.injOn hp hq e).leftInvOn_invFunOn hp
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e q hq => ?_,
    fun p' hp' q' hq' => ?_⟩
  · obtain ⟨e, rfl⟩ := σ.surjective e
    rw [σ.symm_apply_apply, h.tail_eq, hinv _ (PlaneWeb.tail_mem_points e)]
  · obtain ⟨e, rfl⟩ := σ.surjective e
    rw [σ.symm_apply_apply, h.head_eq, hinv _ (PlaneWeb.head_mem_points e)]
  · obtain ⟨e, rfl⟩ := σ.surjective e
    rw [σ.symm_apply_apply, h.thickness_eq]
  · obtain ⟨e, rfl⟩ := σ.surjective e
    rw [h.tail_eq, h.head_eq]
    exact fun e' => h.level_ne e
      ((h.level_eq_iff (PlaneWeb.tail_mem_points e) (PlaneWeb.head_mem_points e)).2 e')
  · obtain ⟨e, rfl⟩ := σ.surjective e
    obtain ⟨p, hp, rfl⟩ := h.mem_points_iff.1 hq
    have ht := PlaneWeb.tail_mem_points (Γ := Γ) e
    have hh := PlaneWeb.head_mem_points (Γ := Γ) e
    rw [h.tail_eq, h.head_eq, ← (h.order _ ht _ hp).1, ← (h.order _ hp _ hh).1,
      ← (h.order _ hh _ hp).1, ← (h.order _ hp _ ht).1]
    exact h.consecutive e p hp
  · obtain ⟨p, hp, rfl⟩ := h.mem_points_iff.1 hp'
    obtain ⟨q, hq, rfl⟩ := h.mem_points_iff.1 hq'
    rw [hinv p hp, hinv q hq]
    exact ⟨(h.order p hp q hq).1.symm,
      fun e => ((h.order p hp q hq).2 ((h.level_eq_iff hp hq).2 e)).symm⟩

/-- The lower end is below the upper one, and both are points. -/
theorem low_lt_high (e : Fin Γ.numEdges) :
    Γ.lowEnd ε e ∈ Γ.points ∧ Γ.highEnd ε e ∈ Γ.points ∧
      level ε (Γ.lowEnd ε e) < level ε (Γ.highEnd ε e) := by
  have ht := PlaneWeb.tail_mem_points (Γ := Γ) e
  have hh := PlaneWeb.head_mem_points (Γ := Γ) e
  unfold lowEnd highEnd
  split_ifs with hl
  · exact ⟨ht, hh, hl⟩
  · exact ⟨hh, ht, lt_of_le_of_ne (le_of_not_gt hl) (h.level_ne e).symm⟩

/-- Two segments have the same two levels, or one is above the other. -/
theorem band (e e' : Fin Γ.numEdges) :
    (level ε (Γ.lowEnd ε e) = level ε (Γ.lowEnd ε e') ∧
        level ε (Γ.highEnd ε e) = level ε (Γ.highEnd ε e')) ∨
      level ε (Γ.highEnd ε e) ≤ level ε (Γ.lowEnd ε e') ∨
      level ε (Γ.highEnd ε e') ≤ level ε (Γ.lowEnd ε e) := by
  obtain ⟨ha, hb, hl⟩ := h.low_lt_high e
  obtain ⟨ha', hb', hl'⟩ := h.low_lt_high e'
  have out : ∀ a, ∀ p ∈ Γ.points,
      ¬(level ε (Γ.lowEnd ε a) < level ε p ∧ level ε p < level ε (Γ.highEnd ε a)) := by
    intro a p hp hbad
    have := h.consecutive a p hp
    rcases Γ.low_high_cases ε a with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] at hbad
    · exact this (Or.inl hbad)
    · exact this (Or.inr hbad)
  rcases lt_trichotomy (level ε (Γ.lowEnd ε e)) (level ε (Γ.lowEnd ε e')) with hlt | heq | hgt
  · exact Or.inr (Or.inl (le_of_not_gt fun hg => out e _ ha' ⟨hlt, hg⟩))
  · exact Or.inl ⟨heq, le_antisymm (le_of_not_gt fun hg => out e _ hb' ⟨heq ▸ hl', hg⟩)
      (le_of_not_gt fun hg => out e' _ hb ⟨heq ▸ hl, hg⟩)⟩
  · exact Or.inr (Or.inr (le_of_not_gt fun hg => out e' _ ha ⟨hgt, hg⟩))

/-- Segments with the same levels lie side by side. -/
theorem sideways {e e' : Fin Γ.numEdges}
    (hlow : level ε (Γ.lowEnd ε e) = level ε (Γ.lowEnd ε e'))
    (hhigh : level ε (Γ.highEnd ε e) = level ε (Γ.highEnd ε e')) :
    ((Γ.lowEnd ε e).1 ≤ (Γ.lowEnd ε e').1 ∧ (Γ.highEnd ε e).1 ≤ (Γ.highEnd ε e').1) ∨
      ((Γ.lowEnd ε e').1 ≤ (Γ.lowEnd ε e).1 ∧ (Γ.highEnd ε e').1 ≤ (Γ.highEnd ε e).1) := by
  rcases eq_or_ne e e' with rfl | hne
  · exact Or.inl ⟨le_rfl, le_rfl⟩
  set a := Γ.lowEnd ε e
  set b := Γ.highEnd ε e
  set a' := Γ.lowEnd ε e'
  set b' := Γ.highEnd ε e'
  by_contra hno
  simp only [not_or, not_and, not_le] at hno
  -- the segments would cross
  obtain ⟨hl, hr⟩ : (a.1 - a'.1) * (b.1 - b'.1) < 0 ∧ a.1 - a'.1 ≠ b.1 - b'.1 := by
    rcases lt_trichotomy a.1 a'.1 with hlt | heq | hgt
    · have := hno.1 hlt.le
      exact ⟨by nlinarith, by intro hc; linarith⟩
    · exact absurd (hno.1 heq.le) (hno.2 heq.ge).not_gt
    · have := hno.2 hgt.le
      exact ⟨by nlinarith, by intro hc; linarith⟩
  set t := (a.1 - a'.1) / ((a.1 - a'.1) - (b.1 - b'.1))
  have ht : 0 < t ∧ t < 1 := by
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hr) with hd | hd
    · refine ⟨div_pos_of_neg_of_neg ?_ hd, (div_lt_one_of_neg hd).2 ?_⟩ <;> nlinarith
    · refine ⟨div_pos ?_ hd, (div_lt_one hd).2 ?_⟩ <;> nlinarith
  have hseg : ∀ x (a b : ℝ × ℝ), ((a = Γ.tail x ∧ b = Γ.head x) ∨ (a = Γ.head x ∧ b = Γ.tail x)) →
      (1 - t) • a + t • b ∈ segment ℝ (Γ.tail x) (Γ.head x) := by
    rintro x _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1 - t, t, by linarith, by linarith, by ring, rfl⟩
    · exact ⟨t, 1 - t, by linarith, by linarith, by ring, add_comm _ _⟩
  have heq : (1 - t) • a + t • b = (1 - t) • a' + t • b' := by
    have hx : ((1 - t) • a + t • b).1 = ((1 - t) • a' + t • b').1 := by
      have := div_mul_cancel₀ (a.1 - a'.1) (sub_ne_zero.2 hr)
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith
    refine ext_level (ε := ε) ?_ hx
    simp only [level, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hlow hhigh ⊢
    linear_combination (1 - t) * hlow + t * hhigh
  obtain ⟨h₁, -⟩ := Γ.meet e e' hne ⟨hseg e a b (Γ.low_high_cases ε e),
    heq ▸ hseg e' a' b' (Γ.low_high_cases ε e')⟩
  have hab : (1 - t) • a + t • b = a ∨ (1 - t) • a + t • b = b := by
    rcases Γ.low_high_cases ε e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [← e₁, ← e₂] at h₁
    · exact h₁
    · exact h₁.symm
  obtain ⟨-, -, hlt⟩ := h.low_lt_high e
  rcases hab with e₁ | e₁ <;> have := congrArg (level ε) e₁ <;>
    simp only [level, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at this hlt <;> nlinarith

end IsLevelMove

end GlFoam
