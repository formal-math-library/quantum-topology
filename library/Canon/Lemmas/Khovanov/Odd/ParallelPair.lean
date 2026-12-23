/-
Two parallel surgery arcs: the tails at the bottom and at the top of their square.
-/
import Canon.Lemmas.Khovanov.LadybugPlanar
import Mathlib.Tactic.ApplyFun

/-!
# Parallel surgery arcs

Two surgery arcs that join the same two circles, on one side of them, are parallel.  The surgery
along both leaves again two circles.  If the two arcs start on one circle, the tails of the turned
arcs lie on different circles after both surgeries: the first tail goes with the second head.

* `Equiv.Perm.sameCycle_mul_swap_mul_swap_of_parallel`: the statement on cycles of a permutation.
* `Diagram.PD.dartCircle_parallel`: the statement for a checkerboard coloured code.
-/

namespace Equiv.Perm

variable {α : Type*} [DecidableEq α] [Finite α]

/-- Cutting and gluing two cycles along two parallel chords `u₁ w₁`, `u₂ w₂`, where `u₁`, `u₂`
lie on one cycle and `w₁`, `w₂` on another, leaves `u₁` with `w₂`. -/
theorem sameCycle_mul_swap_mul_swap_of_parallel {g : Perm α} {u₁ w₁ u₂ w₂ : α}
    (hd : [u₁, w₁, u₂, w₂].Nodup) (hne : ¬ g.SameCycle u₁ w₁) (hu : g.SameCycle u₁ u₂)
    (hw : g.SameCycle w₁ w₂) : (g * swap u₁ w₁ * swap u₂ w₂).SameCycle u₁ w₂ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨h11, h12, h1w⟩, ⟨hw1u2, hw12⟩, h22, -⟩ := hd
  have klein : swap u₁ w₁ * swap u₂ w₂ =
      swap u₁ u₂ * swap w₁ w₂ * swap u₂ w₁ * swap u₁ w₂ := by
    ext x
    clear hne hu hw
    have := Ne.symm h11
    have := Ne.symm h12
    have := Ne.symm h1w
    have := Ne.symm hw1u2
    have := Ne.symm hw12
    have := Ne.symm h22
    simp only [Perm.mul_apply, swap_apply_def]
    by_cases x1 : x = u₁
    · simp [*]
    by_cases x2 : x = w₁
    · simp [*]
    by_cases x3 : x = u₂
    · simp [*]
    by_cases x4 : x = w₂
    · simp [*]
    simp [*]
  rw [mul_assoc, klein, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  -- cut the cycle of `u₁`, `u₂`
  have s1 : ∀ {x y : α}, (g * swap u₁ u₂).SameCycle x y → g.SameCycle x y :=
    fun h => SameCycle.of_mul_swap_of_sameCycle h12 hu h
  have hw' : (g * swap u₁ u₂).SameCycle w₁ w₂ := by
    rcases (sameCycle_iff_mul_swap_of_sameCycle h12 hu w₁ w₂).1 hw with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (s1 h).symm hne
    · exact absurd ((s1 h).trans hu.symm).symm hne
  -- cut the cycle of `w₁`, `w₂`
  have s2 : ∀ {x y : α}, (g * swap u₁ u₂ * swap w₁ w₂).SameCycle x y →
      (g * swap u₁ u₂).SameCycle x y :=
    fun h => SameCycle.of_mul_swap_of_sameCycle hw12 hw' h
  have d1 : ¬ (g * swap u₁ u₂ * swap w₁ w₂).SameCycle u₁ u₂ := fun h =>
    not_sameCycle_mul_swap_self_of_sameCycle h12 hu (s2 h)
  have d2 : ¬ (g * swap u₁ u₂ * swap w₁ w₂).SameCycle u₂ w₁ := fun h =>
    hne (hu.trans (s1 (s2 h)))
  have d3 : ¬ (g * swap u₁ u₂ * swap w₁ w₂).SameCycle u₁ w₂ := fun h =>
    hne ((s1 (s2 h)).trans hw.symm)
  have d4 : ¬ (g * swap u₁ u₂ * swap w₁ w₂).SameCycle u₁ w₁ := fun h => hne (s1 (s2 h))
  -- glue `u₂` to `w₁`, then `u₁` to `w₂`
  refine sameCycle_mul_swap_self_of_not_sameCycle fun h => ?_
  rcases (sameCycle_mul_swap_iff_of_not_sameCycle d2 u₁ w₂).1 h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact d3 h
  · exact d1 h
  · exact d4 h

end Equiv.Perm

namespace Diagram

namespace PD

open Equiv Equiv.Perm

variable {D : PD} {χ : D.Dart → Bool}

/-- **Parallel surgery arcs of a checkerboard coloured code.**  Let the surgery arcs at `a` and
`b` run in regions of one colour and join the same two circles of `s`, and let the under darts
`(a, k)` and `(b, l)` lie on one of them.  After both surgeries `(a, k)` lies on the circle of
`(b, l + 2)`. -/
theorem dartCircle_parallel (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) {s : D.State} {a b : D.Crossing} (hab : a ≠ b)
    (hsa : s a = false) (hsb : s b = false)
    (hσ : (D.isOver (a, 0) != χ (a, 0)) = (D.isOver (b, 0) != χ (b, 0)))
    {k l : ZMod 4} (hk : D.isOver (a, k) = false) (hl : D.isOver (b, l) = false)
    (hne : D.dartCircle s (a, k) ≠ D.dartCircle s (a, k + 2))
    (hu : D.dartCircle s (a, k) = D.dartCircle s (b, l))
    (hw : D.dartCircle s (a, k + 2) = D.dartCircle s (b, l + 2)) :
    D.dartCircle (Function.update (Function.update s a true) b true) (a, k) =
      D.dartCircle (Function.update (Function.update s a true) b true) (b, l + 2) := by
  have hχ : χ (a, k) = χ (b, l) := by
    have ea := isOver_eq_xor_checkerboard h1 h2 ((a, k) : D.Dart)
    have eb := isOver_eq_xor_checkerboard h1 h2 ((b, l) : D.Dart)
    rw [hk] at ea
    rw [hl, ← hσ] at eb
    revert ea eb
    cases (D.isOver (a, 0) != χ (a, 0)) <;> cases χ (a, k) <;> cases χ (b, l) <;> simp
  have hka : χ (a, k) = χ (a, k + 2) := (D.checkerboard_opp h1 h2 (a, k)).symm
  have hlb : χ (b, l) = χ (b, l + 2) := (D.checkerboard_opp h1 h2 (b, l)).symm
  set f := D.smoothPerm s * D.edgePerm with hf
  have hb : Function.update s a true b = false := by rw [Function.update_of_ne hab.symm, hsb]
  rw [D.dartCircle_update_eq_iff_sameCycle h1 h2 _ b hb l hχ hlb.symm]
  -- the permutation of the state switched at `a`, on the colour of the four darts
  have hstep : ∀ d, χ d = χ (a, k) →
      (D.smoothPerm (Function.update s a true) * D.edgePerm) d =
        (swap ((a, k) : D.Dart) (a, k + 2) * f) d := by
    intro d hd
    rw [D.smoothPerm_update_dart s a hsa k, hf]
    exact InvolutionPair.repair_mul_apply (e := D.edgePerm) (a := D.smoothPerm s) h2
      (D.checkerboard_smooth h1 h2 s) hka hd
  have hpres : ∀ (t : D.State) d, χ d = χ (a, k) →
      χ ((D.smoothPerm t * D.edgePerm) d) = χ (a, k) := by
    intro t d hd
    rw [Perm.mul_apply]
    show χ (D.smooth t (D.edge d)) = χ (a, k)
    rw [D.checkerboard_smooth h1 h2 t, h2, Bool.not_not, hd]
  have hswap : ∀ x y d : D.Dart, χ x = χ (a, k) → χ y = χ (a, k) → χ d = χ (a, k) →
      χ (swap x y d) = χ (a, k) := by
    intro x y d hx hy hd
    rw [swap_apply_def]
    split_ifs <;> assumption
  rw [InvolutionPair.sameCycle_congr_of_agree (P := fun d => χ d = χ (a, k))
    (g := swap ((b, l) : D.Dart) (b, l + 2) * (swap ((a, k) : D.Dart) (a, k + 2) * f))
    (fun d hd => by
      rw [Perm.mul_apply]
      exact hswap _ _ _ hχ.symm (hlb.symm.trans hχ.symm) (hpres _ d hd))
    (fun d hd => by
      rw [Perm.mul_apply, hstep d hd]
      rfl) rfl]
  rw [← mul_assoc, ← sameCycle_inv]
  have e : (swap ((b, l) : D.Dart) (b, l + 2) * swap ((a, k) : D.Dart) (a, k + 2) * f)⁻¹ =
      f⁻¹ * swap ((a, k) : D.Dart) (a, k + 2) * swap ((b, l) : D.Dart) (b, l + 2) := by
    simp [mul_inv_rev, swap_inv, mul_assoc]
  rw [e]
  refine sameCycle_mul_swap_mul_swap_of_parallel (D.nodup_opposite_darts hab k l) ?_ ?_ ?_
  · rw [sameCycle_inv, ← D.dartCircle_eq_iff_sameCycle h1 h2 s hka]
    exact hne
  · rw [sameCycle_inv, ← D.dartCircle_eq_iff_sameCycle h1 h2 s hχ]
    exact hu
  · rw [sameCycle_inv, ← D.dartCircle_eq_iff_sameCycle h1 h2 s
      (hka.symm.trans (hχ.trans hlb))]
    exact hw

end PD

end Diagram
