/-
Sums of jumps along a list.
-/
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRight

/-!
# Sums of jumps

A function of a real variable with finitely many jumps becomes continuous when the jumps before each
point are added. The jumps are integers, and they are given by a list.

## Main definitions

* `FurtherProofs.KuperbergFramed.jumpSum`: the sum of the jumps.

## Main results

* `FurtherProofs.KuperbergFramed.continuousAt_add_jumpSum`: the function with the jumps added.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {X : Type*}

/-- The sum over a list of `d x` for the labels whose parameter is before `t` and of `e x` for those
whose parameter is `t`. -/
def jumpSum (u : X → ℝ) (d e : X → ℤ) (l : List X) (t : ℝ) : ℤ :=
  (l.map fun x => if u x < t then d x else if u x = t then e x else 0).sum

variable {u : X → ℝ} {d e : X → ℤ} {l : List X} {t : ℝ}

/-- The sum for a list with one more label. -/
theorem jumpSum_cons (x : X) : jumpSum u d e (x :: l) t =
    (if u x < t then d x else if u x = t then e x else 0) + jumpSum u d e l t := rfl

/-- Before all parameters the sum is empty. -/
theorem jumpSum_of_lt (h : ∀ x ∈ l, t < u x) : jumpSum u d e l t = 0 := by
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  rw [if_neg (h x hx).not_gt, if_neg (h x hx).ne']

/-- After all parameters all jumps are added. -/
theorem jumpSum_of_gt (h : ∀ x ∈ l, u x < t) : jumpSum u d e l t = (l.map d).sum :=
  congrArg List.sum (List.map_congr_left fun x hx => if_pos (h x hx))

/-- The value at the parameter of a label of the list. -/
theorem jumpSum_append {l₁ l₂ : List X} {x : X}
    (h : (l₁ ++ x :: l₂).Pairwise fun x y => u x < u y) :
    jumpSum u d e (l₁ ++ x :: l₂) (u x) = (l₁.map d).sum + e x := by
  obtain ⟨-, h₂, h₁⟩ := List.pairwise_append.1 h
  have h₃ := jumpSum_of_gt (d := d) (e := e) fun y hy => h₁ y hy x List.mem_cons_self
  have h₄ := jumpSum_of_lt (d := d) (e := e) (List.pairwise_cons.1 h₂).1
  rw [jumpSum] at h₃ h₄ ⊢
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, h₃, h₄, if_neg (lt_irrefl _),
    if_pos rfl, add_zero]

/-- **A function with jumps becomes continuous** when the jumps are added. -/
theorem continuousAt_add_jumpSum (hu : l.Pairwise fun x y => u x < u y) : ∀ {f : ℝ → ℝ},
    ((∀ x ∈ l, u x ≠ t) → ContinuousAt f t) →
    (∀ x ∈ l, u x = t → Tendsto f (𝓝[<] t) (𝓝 (f t + e x)) ∧
      Tendsto f (𝓝[>] t) (𝓝 (f t + e x - d x))) →
    ContinuousAt (fun s => f s + jumpSum u d e l s) t := by
  induction l with
  | nil =>
    intro f h₀ _
    simpa [jumpSum] using h₀ (by simp)
  | cons x l ih =>
    intro f h₀ h₁
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 hu
    have e₁ : (fun s => f s + jumpSum u d e (x :: l) s) = fun s =>
        (f s + ((if u x < s then d x else if u x = s then e x else 0 : ℤ) : ℝ)) +
          jumpSum u d e l s := by
      funext s
      rw [jumpSum_cons, Int.cast_add, add_assoc]
    rw [e₁]
    by_cases hxt : u x = t
    · subst hxt
      refine ih hl (fun _ => ?_) fun y hy h => absurd h (hx y hy).ne'
      obtain ⟨h₂, h₃⟩ := h₁ x List.mem_cons_self rfl
      rw [continuousAt_iff_continuous_left'_right', ContinuousWithinAt, ContinuousWithinAt]
      simp only [if_neg (lt_irrefl _), if_true]
      constructor
      · refine h₂.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [if_neg (not_lt.2 (le_of_lt hs)), if_neg (ne_of_gt hs), Int.cast_zero, add_zero]
      · have h₄ := h₃.add_const (d x : ℝ)
        rw [sub_add_cancel] at h₄
        refine h₄.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [if_pos (mem_Ioi.1 hs)]
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ᶠ s in 𝓝 t,
          (if u x < s then d x else if u x = s then e x else 0) = k := by
        rcases lt_or_gt_of_ne hxt with h | h
        · refine ⟨d x, ?_⟩
          filter_upwards [lt_mem_nhds h] with s hs using if_pos hs
        · refine ⟨0, ?_⟩
          filter_upwards [gt_mem_nhds h] with s hs
          rw [if_neg (not_lt.2 (le_of_lt hs)), if_neg (ne_of_gt hs)]
      have hf : ∀ {F : Filter ℝ} {y : ℝ}, F ≤ 𝓝 t → Tendsto f F (𝓝 y) → Tendsto (fun s => f s +
          ((if u x < s then d x else if u x = s then e x else 0 : ℤ) : ℝ)) F (𝓝 (y + k)) :=
        fun hF h => (h.add_const (k : ℝ)).congr' ((hk.filter_mono hF).mono fun s hs =>
          congrArg (fun z : ℤ => f s + z) hs.symm)
      refine ih hl (fun h => ?_) fun y hy h => ?_
      · have h₂ := hf le_rfl (h₀ fun y hy => ?_)
        · rw [ContinuousAt, hk.self_of_nhds]
          exact h₂
        · rcases List.mem_cons.1 hy with rfl | hy
          exacts [hxt, h y hy]
      · obtain ⟨h₂, h₃⟩ := h₁ y (List.mem_cons_of_mem x hy) h
        have h₄ := hf nhdsWithin_le_nhds h₂
        have h₅ := hf nhdsWithin_le_nhds h₃
        rw [hk.self_of_nhds]
        refine ⟨?_, ?_⟩
        · convert h₄ using 2
          ring
        · convert h₅ using 2
          ring

end FurtherProofs.KuperbergFramed

end
