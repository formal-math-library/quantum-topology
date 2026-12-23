/-
The integer read on a fibred solid torus from a section with a linear trace.
-/
import Canon.Manifold3.FibredTube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Sections with a linear trace

On the boundary torus of a fibred solid torus a set given by an equation `uᵈ = κ wᵃ` is a closed
curve with the classes `(a, d)`, as soon as `a α - d p = 1` for the type `(p, α)` of the tube.  So
the integer `β` for which the meridian is `α Q + β H` is `-d`.

## Main results

* `FurtherTheory.KeyChainInvariants.hasBoundaryPair_of_mem_iff`: this integer.
-/

open Set

namespace FurtherTheory.KeyChainInvariants

open Manifold3

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- **The integer of a linear trace.**  If a set meets the boundary torus of a tube of type
`(p, α)` in the curve `uᵈ = κ wᵃ`, where `a α - d p = 1`, then the meridian is `α Q - d H`. -/
theorem hasBoundaryPair_of_mem_iff (V : S.FibredTube) {σ : Set M} {a d : ℤ} {κ : Circle}
    (had : a * V.α - d * V.p = 1)
    (hσ : ∀ u w, V.boundaryPoint (u, w) ∈ σ ↔ u ^ d = κ * w ^ a) : V.HasBoundaryPair σ (-d) := by
  -- the curve, and its deformation to the linear one
  let H : Circle → Circle → Circle × Circle := fun y z =>
    (y ^ (-V.p) * z ^ a, y ^ (-(V.α : ℤ)) * z ^ d)
  have hH : Continuous fun x : Circle × Circle => H x.1 x.2 := by
    have hz : ∀ m : ℤ, Continuous fun y : Circle => y ^ m := continuous_zpow
    exact (((hz _).comp continuous_fst).mul ((hz _).comp continuous_snd)).prodMk
      (((hz _).comp continuous_fst).mul ((hz _).comp continuous_snd))
  have hinv : ∀ z, ((H κ z).1 * κ ^ V.p) ^ (V.α : ℤ) * ((H κ z).2 * κ ^ (V.α : ℤ)) ^ (-V.p) = z :=
    fun z => by
    have h1 : (H κ z).1 * κ ^ V.p = z ^ a := by simp [H, mul_right_comm]
    have h2 : (H κ z).2 * κ ^ (V.α : ℤ) = z ^ d := by simp [H]
    rw [h1, h2, ← zpow_mul, ← zpow_mul, ← zpow_add, show a * (V.α : ℤ) + d * -V.p = 1 by
      linear_combination had, zpow_one]
  refine ⟨⟨H κ, hH.comp (Continuous.prodMk_right κ)⟩, a, d, fun z z' h => ?_, ?_, ?_, had, ?_, ?_⟩
  · rw [← hinv z, ← hinv z', show H κ z = H κ z' from h]
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(hσ _ _).2 ?_, mem_range_self _⟩
      rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← mul_assoc,
        ← zpow_one_add, mul_comm d a]
      congr 2
      linear_combination had
    · rintro ⟨hx, ⟨u, w⟩, rfl⟩
      rw [hσ] at hx
      have hx' : (u * κ ^ V.p) ^ d = (w * κ ^ (V.α : ℤ)) ^ a := by
        rw [mul_zpow, hx, mul_zpow, mul_comm κ, mul_assoc, ← zpow_mul, ← zpow_mul, ← zpow_one_add]
        congr 2
        linear_combination -had
      have h1 : ((u * κ ^ V.p) ^ (V.α : ℤ) * (w * κ ^ (V.α : ℤ)) ^ (-V.p)) ^ a = u * κ ^ V.p := by
        rw [mul_zpow, ← zpow_mul, zpow_comm _ (-V.p) a, ← hx', ← zpow_mul, ← zpow_add,
          show (V.α : ℤ) * a + d * -V.p = 1 by linear_combination had, zpow_one]
      have h2 : ((u * κ ^ V.p) ^ (V.α : ℤ) * (w * κ ^ (V.α : ℤ)) ^ (-V.p)) ^ d =
          w * κ ^ (V.α : ℤ) := by
        rw [mul_zpow, zpow_comm _ (V.α : ℤ) d, hx', ← zpow_mul, ← zpow_mul, ← zpow_add,
          show a * (V.α : ℤ) + -V.p * d = 1 by linear_combination had, zpow_one]
      refine ⟨(u * κ ^ V.p) ^ (V.α : ℤ) * (w * κ ^ (V.α : ℤ)) ^ (-V.p),
        congrArg V.boundaryPoint (Prod.ext ?_ ?_)⟩
      · simp only [ContinuousMap.coe_mk, H, h1]
        rw [mul_left_comm, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      · simp only [ContinuousMap.coe_mk, H, h2]
        rw [mul_left_comm, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  · obtain ⟨k, rfl⟩ := Circle.exp_surjective κ
    refine ⟨⟨⟨fun x => H (Circle.exp ((1 - x.1) * k)) x.2, hH.comp ((Circle.exp.continuous.comp
      (by fun_prop)).prodMk continuous_snd)⟩, fun z => ?_, fun z => ?_⟩⟩
    · simp [H]
    · simp [H]
  · linear_combination had
  · ring

end FurtherTheory.KeyChainInvariants
