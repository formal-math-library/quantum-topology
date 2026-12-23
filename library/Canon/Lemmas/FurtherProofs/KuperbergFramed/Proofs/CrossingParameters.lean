/-
The parameters of the common points of circles.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Parameters of common points

The common points of the circles of a Heegaard diagram have parameters between `0` and `2π`. There
are finitely many of them, so that they stay away from the base points.

## Main results

* `exists_pos_forall_mem_Ioo`: finitely many parameters stay away from the base points.
* `eq_and_eq_of_disjoint`: a point on disjoint circles has one parameter.
-/

open Set Filter Topology
open scoped Real

namespace FurtherProofs.KuperbergFramed

/-- Finitely many numbers between `0` and `2π` stay away from both ends. -/
theorem exists_pos_forall_mem_Ioo {c : ℕ} {s u : Fin c → ℝ} (hs : ∀ x, s x ∈ Ioo 0 (2 * π))
    (hu : ∀ x, u x ∈ Ioo 0 (2 * π)) :
    ∃ δ > 0, ∀ x, s x ∈ Ioo δ (2 * π - δ) ∧ u x ∈ Ioo δ (2 * π - δ) := by
  have key : ∀ {a : ℝ}, a ∈ Ioo 0 (2 * π) → ∀ᶠ δ in 𝓝 (0 : ℝ), a ∈ Ioo δ (2 * π - δ) :=
    fun {a} ha => (eventually_lt_nhds ha.1).and
      ((eventually_lt_nhds (sub_pos.2 ha.2)).mono fun δ hδ => lt_sub_comm.1 hδ)
  obtain ⟨δ, h, hδ⟩ := (((eventually_all.2 fun x => (key (hs x)).and (key (hu x))).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  exact ⟨δ, hδ, h⟩

/-- The points of a circle off an arc about the base point. -/
theorem le_abs_arg_exp {δ s : ℝ} (hs : s ∈ Ioo δ (2 * π - δ)) (hδ : 0 < δ) :
    δ ≤ |Complex.arg (Circle.exp s)| := by
  rcases le_or_gt s π with h | h
  · rw [Circle.arg_exp (by linarith [hs.1, Real.pi_pos]) h, abs_of_pos (hδ.trans hs.1)]
    exact hs.1.le
  · rw [← Circle.periodic_exp.sub_eq, Circle.arg_exp (by linarith)
      (by linarith [hs.2, Real.pi_pos]), abs_of_neg (by linarith [hs.2])]
    linarith [hs.2]

/-- A point on disjoint circles has one circle and one parameter. -/
theorem eq_and_eq_of_disjoint {M : Type*} {g : ℕ} {γ : Fin g → Circle → M}
    (hγ : ∀ i, Function.Injective (γ i))
    (hd : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i'))) {i i' : Fin g} {z z' : Circle}
    (h : γ i z = γ i' z') : i = i' ∧ z = z' := by
  obtain rfl : i = i' := by
    by_contra h1
    exact disjoint_left.1 (hd h1) (mem_range_self z) (h ▸ mem_range_self z')
  exact ⟨rfl, hγ i h⟩

end FurtherProofs.KuperbergFramed
