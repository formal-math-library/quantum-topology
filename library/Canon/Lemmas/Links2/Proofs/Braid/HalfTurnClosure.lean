/-
The circles of a pure braid word are a closure of its braid.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Clasper.BraidCircles

/-!
# Circles that contain a pure braid over half a turn

The proofs on claspers close a pure braid word to circles around the vertical axis that perform the
braid during the first half of their turn and rest during the second half.  The official closed
braid performs the braid at constant speed over the whole turn, at other distances from the axis.

## Main results

* `Published2.Links.Braid.isClosure_braidCircles`: the circles are a closure of the braid.
-/

open scoped ContDiff
open Braid Braid.ClosedBraid

namespace Published2.Links.Braid

/-- The strands of a loop of configurations may be moved to the distances `exp (r - c)` from the
axis. -/
theorem confHomotopic_exp {A : Type*} {π : Equiv.Perm A} {r z : A → ℝ → ℝ} (h : IsConfLoop π r z)
    (c : ℝ) : ConfHomotopic π r z (fun a θ => Real.exp (r a θ - c)) z := by
  refine ⟨fun u a θ => (1 - u) * r a θ + u * Real.exp (r a θ - c), fun _ => z, fun a => ?_,
    fun a => (h.contDiff_z a).comp contDiff_snd, fun u hu => ?_, by simp, rfl, by simp, rfl⟩
  · have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => r a p.2 := (h.contDiff_r a).comp contDiff_snd
    exact ((contDiff_const.sub contDiff_fst).mul hr).add
      (contDiff_fst.mul (Real.contDiff_exp.comp (hr.sub contDiff_const)))
  · have hmono : StrictMono fun x : ℝ => (1 - u) * x + u * Real.exp (x - c) := by
      intro x y hxy
      have he : Real.exp (x - c) < Real.exp (y - c) := Real.exp_lt_exp.2 (by linarith)
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using hxy
      · simp only
        nlinarith [mul_lt_mul_of_pos_left he h0,
          mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 hu.2)]
    refine
      { contDiff_r := fun a => (contDiff_const.mul (h.contDiff_r a)).add
          (contDiff_const.mul (Real.contDiff_exp.comp ((h.contDiff_r a).sub contDiff_const)))
        contDiff_z := h.contDiff_z
        pos := fun a θ => ?_
        inj := fun θ a b hr hz => h.inj θ a b (hmono.injective hr) hz
        shift_r := fun a θ => by simp only [h.shift_r]
        shift_z := h.shift_z }
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using h.pos a θ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) (h.pos a θ).le)
        (mul_pos h0 (Real.exp_pos _))

variable {n : ℕ}

/-- **The circles are a closure of the braid**: for every word `w` of a pure braid on `n` strands,
the link `Clasper.braidCircles w` of `n` circles is a closure, in the official sense, of the braid
that `w` represents. -/
theorem isClosure_braidCircles (w : List (Fin (n - 1) × Bool)) (hw : strandPerm w = 1) :
    IsClosure (BraidGroup.mk n (FreeGroup.mk w)) (Clasper.braidCircles w hw) := by
  have hf : ∀ k : Fin n, ∃! c : Fin n, (strandPerm w).SameCycle (id c) k := fun k =>
    ⟨k, .refl _ _, fun c hc => by rwa [hw, Equiv.Perm.sameCycle_one] at hc⟩
  have h : ConfHomotopic (strandPerm w) (fun k θ => (strandPos w k θ).1)
      (fun k θ => (strandPos w k θ).2) (pathLoopR (strandPerm w) (strand w) (2 * w.length))
      (pathLoopZ (strandPerm w) (strand w) (2 * w.length)) := by
    rcases w.eq_nil_or_concat with rfl | ⟨v, x, rfl⟩
    · convert confHomotopic_strandPos_pathLoop ([] : List (Fin (n - 1) × Bool)) (Λ := 1) (by simp)
        one_pos using 1 <;> simp [pathLoopR, pathLoopZ, strand_nil]
    · exact confHomotopic_strandPos_pathLoop _ (by simp; linarith) (by simp; positivity)
  refine ⟨w, closedBraid w id hf, rfl, isClosedBraid_closedBraid w id hf,
    isotopic_of_confHomotopic (h.trans (confHomotopic_exp h.isConfLoop_right n)) id hf _ _
      (fun _ _ => rfl) fun c t => ?_⟩
  have h1 : Function.minimalPeriod (strandPerm w) (id c) = 1 := by
    rw [hw]
    exact Function.minimalPeriod_id
  rw [h1, Nat.cast_one, one_mul]
  rfl

end Published2.Links.Braid
