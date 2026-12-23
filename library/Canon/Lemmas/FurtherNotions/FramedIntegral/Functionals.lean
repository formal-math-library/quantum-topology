/-
Limits of terms of series of chord diagrams, tested by linear functionals.
-/
import Canon.ChordDiagram.CompletedSpace
import Canon.Lemmas.ChordDiagram.DegreeLimit
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Limits of terms of series of chord diagrams

A family of series of chord diagrams on a circle converges in degree `m`, in the usual topology of
the space of chord diagrams with `m` chords, exactly when its image under every linear functional
on chord diagrams does.

* `ComparisonTheorems.FramedIntegral.tendsto_term_iff`: the criterion.
* `ComparisonTheorems.FramedIntegral.eq_of_tendsto_term`: the limit is unique.
-/

open Filter Topology

namespace ComparisonTheorems.FramedIntegral

open ChordDiagram

variable {α : Type*} {l : Filter α} {F : α → Space.Completed ℂ 1} {Z Z' : Space.Completed ℂ 1}
  {m : ℕ}

/-- The terms of degree `m` of a family of series of chord diagrams tend to the term of degree `m`
of `Z` exactly when this holds for the values of every linear functional on chord diagrams. -/
theorem tendsto_term_iff :
    Tendsto (fun a => F a m) l (@nhds _ (moduleTopology ℂ (Space.degree ℂ 1 m)) (Z m)) ↔
      ∀ φ : Space ℂ 1 →ₗ[ℂ] ℂ, Tendsto (fun a => φ (F a m)) l (𝓝 (φ (Z m))) := by
  let _ : TopologicalSpace (Space.degree ℂ 1 m) := moduleTopology ℂ (Space.degree ℂ 1 m)
  have _ : IsModuleTopology ℂ (Space.degree ℂ 1 m) := ⟨rfl⟩
  have _ := Space.finite_degree ℂ 1 m
  constructor
  · intro h φ
    exact ((IsModuleTopology.continuous_of_linearMap
      (φ ∘ₗ (Space.degree ℂ 1 m).subtype)).tendsto (Z m)).comp h
  · intro h
    refine tendsto_of_forall_linearMap fun φ => ?_
    obtain ⟨ψ, rfl⟩ := φ.exists_extend
    exact h ψ

/-- A family of series of chord diagrams has at most one limit in each degree. -/
theorem eq_of_tendsto_term [l.NeBot]
    (h : Tendsto (fun a => F a m) l (@nhds _ (moduleTopology ℂ (Space.degree ℂ 1 m)) (Z m)))
    (h' : Tendsto (fun a => F a m) l (@nhds _ (moduleTopology ℂ (Space.degree ℂ 1 m)) (Z' m))) :
    Z m = Z' m := by
  refine Subtype.ext (sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_))
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique (tendsto_term_iff.1 h φ) (tendsto_term_iff.1 h' φ)

end ComparisonTheorems.FramedIntegral
