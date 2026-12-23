/-
Generic closed curves on a surface in terms of Mathlib's immersions.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.QuantumTrace.SLn.Monodromy
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Generic immersions of the circle

On a surface without boundary `Surface.IsGenericLoop` says that the closed curve is an immersion in
the sense of Mathlib, that it passes through every point at most twice, and that the two tangent
lines at a double point span the tangent plane.

## Main results

* `FurtherNotions.isGenericLoop_iff_isImmersion`
-/

open Manifold Module Set
open scoped ContDiff

namespace FurtherNotions

/-- Two vectors of the plane are independent exactly when their lines span it. -/
private theorem linearIndependent_pair_iff (u v : EuclideanSpace ℝ (Fin 2)) :
    LinearIndependent ℝ ![u, v] ↔ Submodule.span ℝ {u} ⊔ Submodule.span ℝ {v} = ⊤ := by
  have h : Submodule.span ℝ {u} ⊔ Submodule.span ℝ {v} = Submodule.span ℝ (range ![u, v]) := by
    rw [← Submodule.span_union, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      union_empty]
  rw [h]
  exact ⟨fun h => h.span_eq_top_of_card_eq_finrank' (by simp),
    fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by simp)⟩

/-- The range of a linear map on the line. -/
private theorem range_eq_span (L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    L.range = Submodule.span ℝ {L 1} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨1, rfl⟩)
  rintro _ ⟨r, rfl⟩
  exact Submodule.mem_span_singleton.2 ⟨r, by simp [← map_smul]⟩

/-- A linear map on the line is injective unless it vanishes. -/
private theorem injective_iff_ne_zero (L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Function.Injective L ↔ L 1 ≠ 0 := by
  refine ⟨fun h h1 => one_ne_zero (h (h1.trans L.map_zero.symm)), fun h a b hab => ?_⟩
  have key : (a - b) • L 1 = 0 := by simp [← map_smul, hab]
  exact sub_eq_zero.1 ((smul_eq_zero.1 key).resolve_right h)

/-- `Surface.IsGenericLoop` in terms of Mathlib's immersions: the curve is immersed, reaches no
point of the surface more than twice, and has two different tangent lines where it passes twice. -/
theorem isGenericLoop_iff_isImmersion {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (α : C(AddCircle (1 : ℝ), S)) :
    Surface.IsGenericLoop (𝓡 2) α ↔
      IsImmersion 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t : ℝ => α t) ∧ (∀ p, (α ⁻¹' {p}).encard ≤ 2) ∧
      ∀ s t : ℝ, (s : AddCircle (1 : ℝ)) ≠ t → α s = α t →
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => α t) s).range :
          Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ⊔
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => α t) t).range = ⊤ := by
  have hline (t : ℝ) : (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => α t) t).range =
      Submodule.span ℝ {Surface.loopVelocity (𝓡 2) α t} := range_eq_span _
  have hinj (t : ℝ) : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => α t) t) ↔
      Surface.loopVelocity (𝓡 2) α t ≠ 0 := injective_iff_ne_zero _
  have htwo : (∀ a b c, α a = α b → α b = α c → a = b ∨ b = c ∨ a = c) ↔
      ∀ p, (α ⁻¹' {p}).encard ≤ 2 := by
    constructor
    · intro h p
      by_contra hp
      obtain ⟨T, hT, h3⟩ := exists_subset_encard_eq (k := 3) (Order.add_one_le_of_lt (not_le.1 hp))
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := encard_eq_three.1 h3
      have ha : α a = p := hT (by simp)
      have hb : α b = p := hT (by simp)
      have hc : α c = p := hT (by simp)
      rcases h a b c (ha.trans hb.symm) (hb.trans hc.symm) with h | h | h
      exacts [hab h, hbc h, hac h]
    · intro h a b c hab hbc
      by_contra! hne
      have h3 : ({a, b, c} : Set (AddCircle (1 : ℝ))).encard = 3 :=
        encard_eq_three.2 ⟨a, b, c, hne.1, hne.2.2, hne.2.1, rfl⟩
      have hle := (encard_le_encard (s := {a, b, c}) (t := α ⁻¹' {α a}) (by
        simp [insert_subset_iff, hab, hbc])).trans (h (α a))
      rw [h3] at hle
      exact absurd hle (by decide)
  rw [isImmersion_iff_injective_mfderiv (by simp)]
  simp only [Surface.IsGenericLoop, hinj, htwo, hline, linearIndependent_pair_iff, and_assoc]
  rfl

end FurtherNotions
