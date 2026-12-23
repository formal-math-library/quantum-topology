/-
Circles between two steps that change disjoint sets of points.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Logic.Relation

/-!
# Arcs between two far steps

Two steps are stacked between the heights `1/8` and `1/2`.  A circle of two pigments rises over the
points at which the pigments part in the three webs and runs, at the heights `3/16` and `3/8`,
along the sides of the cycles of the two steps.  If each step changes the pigments only at points
of its own cycle, the cycles have no common point and every path along a cycle meets a point at
which the pigments part, then all these arcs lead out and moving the cycles past each other
carries them to the arcs of the steps taken in the other order.

* `GlFoam.StoreyArc`: the arcs.
* `GlFoam.StoreyArc.exists_outside`: they lead out.
* `GlFoam.StoreyArc.eqvGen_exchange`: they are carried to the other order.
-/

namespace GlFoam

variable {π : Type*}

/-- The arcs in a stack of two steps: `A`, `A₁`, `A''` say where the pigments part in the three
webs, `B₁` and `B₂` along which sides of the two cycles they part. -/
inductive StoreyArc (A A₁ A'' : π → Prop) (B₁ B₂ : π → π → Prop) : π × ℝ → π × ℝ → Prop
  | low₁ (p) : A p → StoreyArc A A₁ A'' B₁ B₂ (p, 0) (p, 1 / 4)
  | high₁ (p) : A₁ p → StoreyArc A A₁ A'' B₁ B₂ (p, 1 / 4) (p, 1 / 2)
  | low₂ (p) : A₁ p → StoreyArc A A₁ A'' B₁ B₂ (p, 1 / 2) (p, 3 / 4)
  | high₂ (p) : A'' p → StoreyArc A A₁ A'' B₁ B₂ (p, 3 / 4) (p, 1)
  | side₁ (p q) : B₁ p q → StoreyArc A A₁ A'' B₁ B₂ (p, 1 / 4) (q, 1 / 4)
  | side₂ (p q) : B₂ p q → StoreyArc A A₁ A'' B₁ B₂ (p, 3 / 4) (q, 3 / 4)

open Classical in
/-- The move of the storeys of steps changing `C` and `D` to those of the other order. -/
noncomputable def storeyShift (C D : Set π) (v : π × ℝ) : π × ℝ :=
  if v.2 ≤ 0 ∨ 1 ≤ v.2 then v
  else if v.1 ∈ C then (v.1, if v.2 = 1 / 4 then 3 / 4 else 1)
  else if v.1 ∈ D then (v.1, if v.2 = 3 / 4 then 1 / 4 else 0)
  else (v.1, 0)

/-- The move fixes the outside. -/
theorem storeyShift_of_outside {C D : Set π} {v : π × ℝ} (hv : v.2 ≤ 0 ∨ 1 ≤ v.2) :
    storeyShift C D v = v :=
  if_pos hv

namespace StoreyArc

variable {A A₁ A₂ A'' : π → Prop} {B₁ B₂ : π → π → Prop} {C D : Set π}

/-- Two arcs that meet outside are one. -/
theorem eq_of_outside {u v u' v' w : π × ℝ} (h : StoreyArc A A₁ A'' B₁ B₂ u v)
    (h' : StoreyArc A A₁ A'' B₁ B₂ u' v') (hw : w.2 ≤ 0 ∨ 1 ≤ w.2)
    (hu : w = u ∨ w = v) (hu' : w = u' ∨ w = v') : u = u' ∧ v = v' := by
  have key : ∀ {u v}, StoreyArc A A₁ A'' B₁ B₂ u v → (w = u ∨ w = v) →
      (u = (w.1, 0) ∧ v = (w.1, 1 / 4) ∧ w.2 = 0) ∨
        (u = (w.1, 3 / 4) ∧ v = (w.1, 1) ∧ w.2 = 1) := by
    intro u v h hu
    cases h <;> rcases hu with rfl | rfl <;> simp at hw ⊢ <;> norm_num at hw
  rcases key h hu with ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ <;>
    rcases key h' hu' with ⟨f₁, f₂, f₃⟩ | ⟨f₁, f₂, f₃⟩ <;> subst e₁ e₂ f₁ f₂ <;>
    first
      | exact ⟨rfl, rfl⟩
      | (exfalso; rw [e₃] at f₃; norm_num at f₃)

/-- Paths along the sides of a cycle are paths at its height. -/
theorem eqvGen_of_sides {R : π × ℝ → π × ℝ → Prop} {B : π → π → Prop} {t : ℝ}
    (hR : ∀ p q, B p q → R (p, t) (q, t)) {p q : π} (h : Relation.EqvGen B p q) :
    Relation.EqvGen R (p, t) (q, t) := by
  induction h with
  | rel p q h => exact .rel _ _ (hR p q h)
  | refl p => exact .refl _
  | symm p q _ ih => exact ih.symm _ _
  | trans p q r _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- **Every arc leads out.**  The first step changes the parting only in `C`, the second only in
`D`, and the paths along either cycle meet points at which the pigments part. -/
theorem exists_outside
    (hCD : Disjoint C D) (h₁ : ∀ p, p ∉ C → (A₁ p ↔ A p)) (h₁' : ∀ p, p ∉ D → (A'' p ↔ A₁ p))
    (exit₁ : ∀ p q, B₁ p q → ∃ r, (A r ∨ A₁ r) ∧ Relation.EqvGen B₁ p r)
    (exit₂ : ∀ p q, B₂ p q → ∃ r, (A₁ r ∨ A'' r) ∧ Relation.EqvGen B₂ p r)
    {u v : π × ℝ} (h : StoreyArc A A₁ A'' B₁ B₂ u v) :
    ∃ w : π × ℝ, (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ Relation.EqvGen (StoreyArc A A₁ A'' B₁ B₂) u w := by
  let R := Relation.EqvGen (StoreyArc A A₁ A'' B₁ B₂)
  have hG : ∀ u v, StoreyArc A A₁ A'' B₁ B₂ u v → R u v := fun u v h => .rel u v h
  have bottom : ∀ p, A p → ∃ w : π × ℝ,
      (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ R (p, 1 / 4) w := fun p hp =>
    ⟨(p, 0), Or.inl le_rfl, (hG _ _ (.low₁ p hp)).symm _ _⟩
  have top : ∀ p, A'' p → ∃ w : π × ℝ,
      (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ R (p, 3 / 4) w := fun p hp =>
    ⟨(p, 1), Or.inr le_rfl, hG _ _ (.high₂ p hp)⟩
  have middle : ∀ p, A₁ p → ∃ w : π × ℝ, (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧
      R (p, 1 / 4) w ∧ R (p, 3 / 4) w := by
    intro p hp
    have mid : R (p, 1 / 4) (p, 3 / 4) :=
      (hG _ _ (.high₁ p hp)).trans _ _ _ (hG _ _ (.low₂ p hp))
    by_cases hD : p ∈ D
    · obtain ⟨w, hw, hr⟩ := bottom p ((h₁ p (Set.disjoint_right.1 hCD hD)).1 hp)
      exact ⟨w, hw, hr, mid.symm _ _ |>.trans _ _ _ hr⟩
    · obtain ⟨w, hw, hr⟩ := top p ((h₁' p hD).2 hp)
      exact ⟨w, hw, mid.trans _ _ _ hr, hr⟩
  cases h with
  | low₁ p _ => exact ⟨_, Or.inl le_rfl, Relation.EqvGen.refl _⟩
  | high₁ p hp =>
    obtain ⟨w, hw, hr, -⟩ := middle p hp
    exact ⟨w, hw, hr⟩
  | low₂ p hp =>
    obtain ⟨w, hw, hr, -⟩ := middle p hp
    exact ⟨w, hw, (hG _ _ (.high₁ p hp)).symm _ _ |>.trans _ _ _ hr⟩
  | high₂ p hp => exact top p hp
  | side₁ p q hp =>
    obtain ⟨r, hr, hpr⟩ := exit₁ p q hp
    obtain ⟨w, hw, hw'⟩ : ∃ w : π × ℝ,
        (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ R (r, 1 / 4) w :=
      hr.elim (bottom r) fun h => (middle r h).imp fun w hw => ⟨hw.1, hw.2.1⟩
    exact ⟨w, hw, (eqvGen_of_sides (fun a b k => StoreyArc.side₁ a b k) hpr).trans _ _ _ hw'⟩
  | side₂ p q hp =>
    obtain ⟨r, hr, hpr⟩ := exit₂ p q hp
    obtain ⟨w, hw, hw'⟩ : ∃ w : π × ℝ,
        (w.2 ≤ 0 ∨ 1 ≤ w.2) ∧ R (r, 3 / 4) w :=
      hr.elim (fun h => (middle r h).imp fun w hw => ⟨hw.1, hw.2.2⟩) (top r)
    exact ⟨w, hw, (eqvGen_of_sides (fun a b k => StoreyArc.side₂ a b k) hpr).trans _ _ _ hw'⟩

/-- **The move carries the arcs to paths of the other order.** -/
theorem eqvGen_exchange
    (hCD : Disjoint C D) (h₁ : ∀ p, p ∉ C → (A₁ p ↔ A p)) (h₁' : ∀ p, p ∉ D → (A'' p ↔ A₁ p))
    (h₂ : ∀ p, p ∉ D → (A₂ p ↔ A p)) (h₂' : ∀ p, p ∉ C → (A'' p ↔ A₂ p))
    (hB₁ : ∀ p q, B₁ p q → p ∈ C ∧ q ∈ C) (hB₂ : ∀ p q, B₂ p q → p ∈ D ∧ q ∈ D)
    {u v : π × ℝ} (h : StoreyArc A A₁ A'' B₁ B₂ u v) :
    Relation.EqvGen (StoreyArc A A₂ A'' B₂ B₁) (storeyShift C D u) (storeyShift C D v) := by
  have hG : ∀ u v, StoreyArc A A₂ A'' B₂ B₁ u v →
      Relation.EqvGen (StoreyArc A A₂ A'' B₂ B₁) u v := fun u v h => .rel u v h
  have m₁₆ : ¬((1 / 4 : ℝ) ≤ 0 ∨ (1 : ℝ) ≤ 1 / 4) := by norm_num
  have m₄ : ¬((1 / 2 : ℝ) ≤ 0 ∨ (1 : ℝ) ≤ 1 / 2) := by norm_num
  have m₈ : ¬((3 / 4 : ℝ) ≤ 0 ∨ (1 : ℝ) ≤ 3 / 4) := by norm_num
  have e₁ : ¬ (1 / 2 : ℝ) = 1 / 4 := by norm_num
  have e₂ : ¬ (3 / 4 : ℝ) = 1 / 4 := by norm_num
  have e₃ : ¬ (1 / 2 : ℝ) = 3 / 4 := by norm_num
  have e₄ : ¬ (1 / 4 : ℝ) = 3 / 4 := by norm_num
  have notD : ∀ {p}, p ∈ C → p ∉ D := fun h => Set.disjoint_left.1 hCD h
  cases h with
  | low₁ p hp =>
    by_cases hc : p ∈ C
    · have k := (h₂ p (notD hc)).2 hp
      simp only [storeyShift, le_refl, true_or, if_true, m₁₆, if_false, hc]
      exact ((hG _ _ (.low₁ p hp)).trans _ _ _ (hG _ _ (.high₁ p k))).trans _ _ _ (hG _ _ (.low₂ p k))
    · by_cases hd : p ∈ D <;>
        simp only [storeyShift, le_refl, true_or, if_true, m₁₆, if_false, hc, hd, e₄] <;> exact .refl _
  | high₁ p hp =>
    by_cases hc : p ∈ C
    · have k := (h₁' p (notD hc)).2 hp
      simp only [storeyShift, m₁₆, m₄, if_false, hc, if_true, e₁]
      exact hG _ _ (.high₂ p k)
    · by_cases hd : p ∈ D <;>
        simp only [storeyShift, m₁₆, m₄, if_false, if_true, hc, hd, e₃, e₄] <;> exact .refl _
  | low₂ p hp =>
    by_cases hc : p ∈ C
    · simp only [storeyShift, m₈, m₄, if_false, hc, if_true, e₁, e₂]
      exact .refl _
    · by_cases hd : p ∈ D
      · simp only [storeyShift, m₈, m₄, if_false, if_true, hc, hd, e₃]
        exact hG _ _ (.low₁ p ((h₁ p hc).1 hp))
      · simp only [storeyShift, m₈, m₄, if_false, hc, hd]
        exact .refl _
  | high₂ p hp =>
    have k₂ := hG _ _ (.high₂ p hp)
    by_cases hc : p ∈ C
    · simp only [storeyShift, m₈, le_refl, or_true, if_false, hc, if_true, e₂]
      exact .refl _
    · have k := (h₂' p hc).1 hp
      have k' := ((hG _ _ (.high₁ p k)).trans _ _ _ (hG _ _ (.low₂ p k))).trans _ _ _ k₂
      by_cases hd : p ∈ D
      · simp only [storeyShift, m₈, le_refl, or_true, if_false, if_true, hc, hd]
        exact k'
      · simp only [storeyShift, m₈, le_refl, or_true, if_false, if_true, hc, hd]
        exact (hG _ _ (.low₁ p ((h₂ p hd).1 k))).trans _ _ _ k'
  | side₁ p q hp =>
    simp only [storeyShift, m₁₆, if_false, (hB₁ p q hp).1, (hB₁ p q hp).2, if_true]
    exact hG _ _ (.side₂ p q hp)
  | side₂ p q hp =>
    have hc₁ := Set.disjoint_right.1 hCD (hB₂ p q hp).1
    have hc₂ := Set.disjoint_right.1 hCD (hB₂ p q hp).2
    simp only [storeyShift, m₈, if_false, (hB₂ p q hp).1, (hB₂ p q hp).2, hc₁, hc₂, if_true]
    exact hG _ _ (.side₁ p q hp)

end StoreyArc

end GlFoam
