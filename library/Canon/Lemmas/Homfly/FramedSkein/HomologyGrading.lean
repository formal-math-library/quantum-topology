/-
The grading of the skein of the torus by homology.
-/
import Canon.Homfly.MortonSamuelson
import Canon.Lemmas.Braid.BraidedFamily
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegreeHom

/-!
# Links on the torus graded by homology

## Main results

* `Homfly.TorusAlgebra.one_mem_gradedPiece`, `mul_mem_gradedPiece`: the empty link has class zero
  and classes add under stacking.
* `Homfly.TorusAlgebra.IsSlopePowerSum.mem_gradedPiece`: `P_x` has class `x`.
-/

noncomputable section

namespace Homfly.TorusAlgebra

open scoped Manifold ContDiff
open Matrix Skein Braid Braid.ClosedBraid

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The empty link has class zero. -/
theorem one_mem_gradedPiece : (1 : TorusAlgebra v s) ∈ gradedPiece v s 0 :=
  Submodule.subset_span
    ⟨0, Fin.elim0, IsBandFamily.of_fin_zero _, Fin.elim0, fun i => i.elim0, by simp, rfl⟩

/-- Classes add under stacking. -/
theorem mul_mem_gradedPiece {n n' : ℤ × ℤ} {P Q : TorusAlgebra v s}
    (hP : P ∈ gradedPiece v s n) (hQ : Q ∈ gradedPiece v s n') :
    P * Q ∈ gradedPiece v s (n + n') := by
  have key : ∀ x ∈ gradedPiece v s n, ∀ y ∈ gradedPiece v s n',
      FramedSkeinAlgebra.mul Surface.torusOrientation _ _ _ x y ∈ gradedPiece v s (n + n') := by
    intro x hx y hy
    refine Submodule.span_induction (fun x hx => ?_) ?_ (fun a b _ _ ha hb => ?_)
      (fun c a _ ha => ?_) hx
    · obtain ⟨m, b, hb, d, hd, rfl, rfl⟩ := hx
      refine Submodule.span_induction (fun y hy => ?_) ?_ (fun a b _ _ ha hb => ?_)
        (fun c a _ ha => ?_) hy
      · obtain ⟨m', b', hb', d', hd', rfl, rfl⟩ := hy
        rw [FramedSkeinAlgebra.mul_mk]
        refine Submodule.subset_span ⟨_, _, hb.stack hb', Fin.append d d', fun i => ?_, ?_, rfl⟩
        · induction i using Fin.addCases with
          | left i => simpa using hd i
          | right i => simpa using hd' i
        · simp [Fin.sum_univ_add]
      · rw [map_zero]; exact zero_mem _
      · rw [map_add]; exact add_mem ha hb
      · rw [map_smul]; exact Submodule.smul_mem _ c ha
    · rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
    · rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
    · rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha
  exact key P hP Q hQ

/-- A closed braid on `n` strands, decorated along the first column of `γ`, has class `n` times
that column. -/
theorem decorate_closure_mem_gradedPiece {n : ℕ} (γ : SpecialLinearGroup (Fin 2) ℤ)
    (w : List (Fin (n - 1) × Bool)) :
    decorate _ _ _ γ (FramedAnnulus.closure _ _ _ w) ∈
      gradedPiece v s ((n : ℤ) * γ 0 0, (n : ℤ) * γ 1 0) := by
  set ρ := strandPerm w
  have hb := FramedAnnulus.isBandFamily_braidBands w
  rw [FramedAnnulus.closure, decorate, FramedSkein.map_mk]
  refine Submodule.subset_span ⟨_, _, _,
    fun c => (Function.minimalPeriod ρ (cycleMin ρ c) * γ 0 0,
      Function.minimalPeriod ρ (cycleMin ρ c) * γ 1 0), fun c => ?_, ?_, rfl⟩
  · set y : ℝ → ℝ := fun u => (FramedAnnulus.braidBands w c (u, 0)).1.2 with hy
    have hc : Continuous y := continuous_snd.comp (continuous_fst.comp
      ((hb.1 c).continuous.comp (Continuous.prodMk_left 0)))
    have hp : ∀ u, y (u + 1) = y u := fun u =>
      congrArg (fun q : (Circle × ℝ) × ℝ => q.1.2) (hb.2.1 c u 0)
    obtain ⟨L, hL, hLγ, hLk⟩ := FramedAnnulus.hasDegree_braidBands w c
    constructor
    · refine ⟨fun u => (γ 0 0 : ℝ) * L u + (γ 0 1 : ℝ) * Real.arctan (y u), by fun_prop,
        fun u => ?_, fun u => by simp only [hLk, hp]; push_cast; ring⟩
      simp [TorusPlacement.slopeEmbedding, TorusPlacement.thickMatrix, TorusPlacement.axisAnnulus,
        hy, Circle.exp_add, Circle.exp_intCast_mul, hLγ]
    · refine ⟨fun u => (γ 1 0 : ℝ) * L u + (γ 1 1 : ℝ) * Real.arctan (y u), by fun_prop,
        fun u => ?_, fun u => by simp only [hLk, hp]; push_cast; ring⟩
      simp [TorusPlacement.slopeEmbedding, TorusPlacement.thickMatrix, TorusPlacement.axisAnnulus,
        hy, Circle.exp_add, Circle.exp_intCast_mul, hLγ]
  · have hn : (∑ c, (Function.minimalPeriod ρ (cycleMin ρ c) : ℤ)) = n := by
      exact_mod_cast Braid.sum_minimalPeriod ρ _ (existsUnique_sameCycle_cycleMin ρ)
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum, ← Finset.sum_mul, hn]

/-- The element `P_x` has class `x`. -/
theorem IsSlopePowerSum.mem_gradedPiece {x : ℤ × ℤ} {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s x P) : P ∈ gradedPiece v s x := by
  obtain ⟨-, γ, k, -, rfl, rfl⟩ := h
  rw [FramedAnnulus.powerSum, map_smul, map_sum]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun i _ => decorate_closure_mem_gradedPiece γ _)

end Homfly.TorusAlgebra

end
