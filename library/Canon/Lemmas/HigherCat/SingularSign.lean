import Canon.HigherCat.ExtendedSingular
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# The sign of a path of invertible real numbers

The simplicial group of `GL(1, ℝ)` is not connected: the entry of a continuous family of
invertible matrices of size one over an extended simplex does not change its sign, so two
vertices of the simplicial group in one path component have entries of the same sign.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The entry of a continuous family of invertible real matrices of size one, parametrised by an
extended simplex, has the same sign at any two parameters. -/
theorem pos_iff_pos_of_continuousMap_extSimplex {l : ℕ}
    (γ : C(HigherBord.ExtSimplex l, Matrix.GeneralLinearGroup (Fin 1) ℝ))
    (p q : HigherBord.ExtSimplex l) :
    0 < (γ p : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ↔ 0 < (γ q : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
  have : PreconnectedSpace (HigherBord.ExtSimplex l) :=
    Subtype.preconnectedSpace
      (convex_hyperplane (𝕜 := ℝ) (f := fun x : Fin (l + 1) → ℝ => ∑ i, x i)
        ⟨fun x y => by simp [Finset.sum_add_distrib], fun c x => by simp [Finset.mul_sum]⟩
        1).isPreconnected
  have hc : Continuous fun s => (γ s : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
    (Units.continuous_val.comp γ.continuous).matrix_elem 0 0
  have hne : ∀ s, (γ s : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ≠ 0 := fun s h => by
    have h₁ := (γ s).det_ne_zero
    rw [Matrix.det_fin_one, h] at h₁
    exact h₁ rfl
  have key : ∀ a b : HigherBord.ExtSimplex l,
      0 < (γ a : Matrix (Fin 1) (Fin 1) ℝ) 0 0 → 0 < (γ b : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
    intro a b ha
    by_contra hb
    obtain ⟨s, hs⟩ := intermediate_value_univ b a hc ⟨not_lt.1 hb, ha.le⟩
    exact hne s hs
  exact ⟨key p q, key q p⟩

/-- Two vertices of the simplicial group of `GL(1, ℝ)` in one path component have entries of the
same sign. -/
theorem pos_iff_pos_of_π₀_mk_eq
    (a b : C(HigherBord.ExtSimplex 0, Matrix.GeneralLinearGroup (Fin 1) ℝ))
    (h : SSet.π₀.mk (X := ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.GeneralLinearGroup (Fin 1) ℝ)) a = SSet.π₀.mk b)
    (s : HigherBord.ExtSimplex 0) :
    0 < (a s : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ↔ 0 < (b s : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
  have hl := congrArg (SSet.π₀.lift
    (X := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin 1) ℝ))
    (fun c : C(HigherBord.ExtSimplex 0, Matrix.GeneralLinearGroup (Fin 1) ℝ) =>
      0 < (c s : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
    (fun x₀ x₁ e =>
      (congrArg (fun c : C(HigherBord.ExtSimplex 0, Matrix.GeneralLinearGroup (Fin 1) ℝ) =>
          0 < (c s : Matrix (Fin 1) (Fin 1) ℝ) 0 0) e.src_eq.symm).trans
        ((propext (pos_iff_pos_of_continuousMap_extSimplex (l := 1) e.edge
          (extSimplexMap (SimplexCategory.δ 1) s) (extSimplexMap (SimplexCategory.δ 0) s))).trans
        (congrArg (fun c : C(HigherBord.ExtSimplex 0, Matrix.GeneralLinearGroup (Fin 1) ℝ) =>
          0 < (c s : Matrix (Fin 1) (Fin 1) ℝ) 0 0) e.tgt_eq)))) h
  exact iff_of_eq hl

end HigherCat
