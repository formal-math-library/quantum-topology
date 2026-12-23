/-
Twist equivalence of crossings is an equivalence relation.
-/
import Canon.Lemmas.FurtherTheory.TwistReduced
import Canon.Lemmas.KhovanovRozansky.ResolutionPlanar

/-!
# Twist equivalence is transitive

Two closed curves in the plane, one through the crossings `c` and `c'`, the other through `c'` and
`c''`, that cross each other at `c'` must cross once more.  The regions that they pass have
different colours in a checkerboard colouring, so they can only do so at a crossing, and
`c'' = c`.  The proof counts how often the first curve, pushed to the boundary of its two regions,
winds around the regions of the diagram.

## Main result

* `FurtherTheory.isTwistEquivalent_equivalence`: twist equivalence is an equivalence relation.
-/

namespace FurtherTheory

open Diagram

/-- How often the first `m` steps of the walk of `φ` from `a` start at `d`. -/
def visits {α : Type*} [DecidableEq α] (φ : Equiv.Perm α) (a : α) (m : ℕ) (d : α) : ℚ :=
  ∑ t ∈ Finset.range m, if (φ ^ t) a = d then 1 else 0

/-- The steps that start at `d` end at `φ d`. -/
theorem visits_apply {α : Type*} [DecidableEq α] (φ : Equiv.Perm α) (a : α) (m : ℕ) (d : α) :
    visits φ a m d = visits φ a m (φ d) + (if (φ ^ m) a = φ d then 1 else 0) -
      if a = φ d then 1 else 0 := by
  have h₁ := Finset.sum_range_succ (fun t => if (φ ^ t) a = φ d then (1 : ℚ) else 0) m
  have h₂ := Finset.sum_range_succ' (fun t => if (φ ^ t) a = φ d then (1 : ℚ) else 0) m
  simp only [pow_succ', Equiv.Perm.mul_apply, φ.injective.eq_iff, pow_zero,
    Equiv.Perm.one_apply] at h₂
  unfold visits
  linarith

/-- Nothing is visited outside the cycle. -/
theorem visits_eq_zero {α : Type*} [DecidableEq α] {φ : Equiv.Perm α} {a d : α}
    (h : ¬ φ.SameCycle a d) (m : ℕ) : visits φ a m d = 0 :=
  Finset.sum_eq_zero fun t _ => if_neg fun e => h ⟨t, by simpa using e⟩

variable {D : PD}

/-- **Two closed curves cross an even number of times.**  A curve through the crossings `c` and `c'`
separates the other two corners at `c'`, so these do not lie in the regions of opposite corners of a
third crossing. -/
theorem not_sameCycle_opposite {c c' x : D.Crossing} (hc : c ≠ c') (hx : x ≠ c) (hx' : x ≠ c')
    {i j l : ZMod 4} (h₁ : D.nextCorner.SameCycle (c, i) (c', j))
    (h₂ : D.nextCorner.SameCycle (c, i + 2) (c', j + 2))
    (h₃ : D.nextCorner.SameCycle (c', j + 1) (x, l)) :
    ¬ D.nextCorner.SameCycle (c', j + 3) (x, l + 2) := by
  intro h₄
  obtain ⟨χ, hχ₁, hχ₂⟩ := D.isPlanar.exists_checkerboard
  have hχ : ∀ {d d'}, D.nextCorner.SameCycle d d' → χ d = χ d' := fun h =>
    CombinatorialMapB.eq_of_sameCycle (θ := D.nextCorner) (o := χ) hχ₁ h
  have hrot : ∀ (x : D.Crossing) (l : ZMod 4), χ (x, l + 1) = !χ (x, l) := fun x l =>
    D.checkerboard_rot hχ₁ hχ₂ (x, l)
  obtain ⟨m, -, hm⟩ := h₁.exists_pow_eq'
  obtain ⟨n, -, hn⟩ := h₂.symm.exists_pow_eq'
  obtain ⟨V, hV⟩ : ∃ V, V = fun d => visits D.nextCorner (c, i) m d +
    visits D.nextCorner (c', j + 2) n d := ⟨_, rfl⟩
  have hV₀ : ∀ d, χ d ≠ χ (c', j) → V d = 0 := fun d hd => by
    have e : ∀ j : ZMod 4, j + 2 = j + 1 + 1 := by decide
    rw [hV]
    simp only
    rw [visits_eq_zero fun h => hd ((hχ h).symm.trans (hχ h₁)), zero_add,
      visits_eq_zero fun h => hd ((hχ h).symm.trans (by rw [e, hrot, hrot, Bool.not_not]))]
  have hV₁ : ∀ d, V (D.edge d) = V (D.rot d) + (if (c', j) = D.rot d then 1 else 0) -
      (if (c, i) = D.rot d then 1 else 0) + (if (c, i + 2) = D.rot d then 1 else 0) -
        if (c', j + 2) = D.rot d then 1 else 0 := fun d => by
    have e : D.nextCorner (D.edge d) = D.rot d := congrArg D.rot (D.edge_edge d)
    have e₁ := visits_apply D.nextCorner (c, i) m (D.edge d)
    have e₂ := visits_apply D.nextCorner (c', j + 2) n (D.edge d)
    rw [e, hm] at e₁
    rw [e, hn] at e₂
    rw [hV]
    simp only
    rw [e₁, e₂]
    ring
  have e₂ : ∀ j : ZMod 4, j + 2 = j + 1 + 1 := by decide
  obtain ⟨g, hg₁, hg₂⟩ := KhovanovRozansky.hasFacePotentials_rotPerm D
    (fun d => V d - V (D.edge d)) ⟨fun d => by
      change V (D.edge d) - V (D.edge (D.edge d)) = -(V d - V (D.edge d))
      rw [D.edge_edge, neg_sub], fun u hu => by
      have hu' : ∀ (x : D.Crossing) (l : ZMod 4), u (x, l + 2) = u (x, l) := fun x l => by
        rw [e₂]
        exact (hu (x, l + 1)).trans (hu (x, l))
      have key : ∑ d, u d * V (D.edge d) = ∑ d, u d * V d := by
        rw [← Equiv.sum_comp D.rotPerm fun d => u d * V d, ← sub_eq_zero, ← Finset.sum_sub_distrib]
        refine (Finset.sum_congr rfl fun d _ => ?_).trans ((Equiv.sum_comp D.rotPerm fun d =>
          u d * ((if (c', j) = d then 1 else 0) - (if (c, i) = d then 1 else 0) +
            (if (c, i + 2) = d then 1 else 0) - if (c', j + 2) = d then 1 else 0)).trans ?_)
        · rw [hu, hV₁, show D.rotPerm d = D.rot d from rfl]
          ring
        · simp [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hu']
      simp only [mul_sub, Finset.sum_sub_distrib, key, sub_self]⟩
  have hrot' : ∀ d, g (D.edge d) = g (D.rot d) := fun d => by
    have := hg₁ (D.edge d)
    change g (D.rot (D.edge (D.edge d))) = g (D.edge d) at this
    rw [← this, D.edge_edge]
  have hstep : ∀ d, g d - V d - (g (D.rot d) - V (D.rot d)) =
      -(if (c', j) = D.rot d then 1 else 0) + (if (c, i) = D.rot d then 1 else 0) -
        (if (c, i + 2) = D.rot d then 1 else 0) + if (c', j + 2) = D.rot d then 1 else 0 := by
    intro d
    have := hg₂ d
    change V d - V (D.edge d) = g d - g (D.edge d) at this
    rw [hV₁, hrot'] at this
    linarith
  have hface : ∀ {d d'}, D.nextCorner.SameCycle d d' → g d = g d' := fun h =>
    CombinatorialMapB.eq_of_sameCycle (θ := D.nextCorner) (o := g) hg₁ h
  have hr : ∀ (y : D.Crossing) (l : ZMod 4), D.rot (y, l) = (y, l + 1) := fun _ _ => rfl
  have e₃ : ∀ j : ZMod 4, j ≠ j + 2 ∧ j ≠ j + 3 ∧ j + 2 ≠ j + 3 ∧ j + 1 + 1 = j + 2 ∧
      j + 2 + 1 = j + 3 := by decide
  have e₄ : ∀ j : ZMod 4, j + 3 = j + 1 + 1 + 1 := by decide
  have s₁ := hstep (x, l)
  have s₂ := hstep (x, l + 1)
  have s₃ := hstep (c', j + 1)
  have s₄ := hstep (c', j + 2)
  simp only [hr, e₃, Prod.mk.injEq, hc, hx.symm, hx'.symm, false_and, true_and, if_false, if_true]
    at s₁ s₂ s₃ s₄
  have v₁ : V (c', j + 1) = 0 := hV₀ _ (by rw [hrot]; simp)
  have v₂ : V (c', j + 3) = 0 := hV₀ _ (by rw [e₄, hrot, hrot, hrot]; simp)
  have v₃ : V (x, l) = 0 := hV₀ _ (by rw [← hχ h₃, hrot]; simp)
  have v₄ : V (x, l + 2) = 0 := hV₀ _ (by rw [← hχ h₄, e₄, hrot, hrot, hrot]; simp)
  have f₁ := hface h₃
  have f₂ := hface h₄
  linarith

/-- **Twist equivalence is an equivalence relation.** -/
theorem isTwistEquivalent_equivalence (D : PD) : Equivalence (IsTwistEquivalent D) := by
  have hrefl : ∀ c, IsTwistEquivalent D c c := fun c => ⟨0, 0, .refl _ _, .refl _ _⟩
  refine ⟨hrefl, IsTwistEquivalent.symm, ?_⟩
  rintro c c' x ⟨i, j, h₁, h₂⟩ ⟨k, l, h₃, h₄⟩
  have e : ∀ j : ZMod 4, j + 2 + 2 = j ∧ j + 1 + 2 = j + 3 ∧ j + 3 + 2 = j + 1 := by decide
  by_cases hc : c = c'
  · exact hc ▸ ⟨k, l, h₃, h₄⟩
  by_cases hx : x = c
  · exact hx ▸ hrefl _
  by_cases hx' : x = c'
  · exact hx' ▸ ⟨i, j, h₁, h₂⟩
  have key := fun {l} => not_sameCycle_opposite (l := l) hc hx hx' h₁ h₂
  rcases (by decide : ∀ j k : ZMod 4, k = j ∨ k = j + 1 ∨ k = j + 2 ∨ k = j + 3) j k with
    rfl | rfl | rfl | rfl
  · exact ⟨i, l, h₁.trans h₃, h₂.trans h₄⟩
  · exact absurd (by rwa [(e j).2.1] at h₄) (key h₃)
  · exact ⟨i, l + 2, h₁.trans (by rwa [(e j).1] at h₄), by rw [(e l).1]; exact h₂.trans h₃⟩
  · exact absurd (by rwa [(e l).1]) (key (by rwa [(e j).2.2] at h₄))

end FurtherTheory
