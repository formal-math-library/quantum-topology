import Canon.Lemmas.Lie.ClassicalRMatrix.CayleyPairs
import Canon.Published.Lie.RMatrixSubalgebra

/-!
# The pairs of a classical r-matrix

An operator `f` on a Lie algebra gives the pairs `(f y, f y - y)`. For the operator `R = 2 f - 1`
they are the pairs `(R₊ y, R₋ y)`, provided that one can divide by `2`. They form a Lie subalgebra
of the sum of two copies of the Lie algebra exactly if `R` solves the modified classical Yang–Baxter
equation with constant `1`, and then this is the subalgebra attached to the classical r-matrix `R`.

## Main results

* `Published.Links.RMatrixSubalgebra.isPair_iff`: `LieAlgebra.BelavinDrinfeld.IsPair` is membership
  in `Published.Lie.rMatrixSubalgebra`.
* `Published.Links.RMatrixSubalgebra.mem_rMatrixSubalgebra_iff`: every such subalgebra consists of
  the pairs of an operator.
* `Published.Links.RMatrixSubalgebra.isModifiedYangBaxter_iff`: the operators whose pairs are a
  subalgebra.
-/

namespace Published.Links.RMatrixSubalgebra

open LieAlgebra.BelavinDrinfeld Published.Lie

variable {K L : Type*} [Field K] [Invertible (2 : K)] [LieRing L] [LieAlgebra K L]
  {B : LinearMap.BilinForm K L} {f R : Module.End K L}

/-- **`LieAlgebra.BelavinDrinfeld.IsPair` is membership in `Published.Lie.rMatrixSubalgebra`.** For
every operator `f` such that `2 f - 1` is a classical r-matrix, the pairs of `f` are the elements of
the subalgebra attached to `2 f - 1`. -/
theorem isPair_iff (hR : IsModifiedYangBaxter B 1 ((2 : K) • f - 1)) (u v : L) :
    IsPair f u v ↔ (u, v) ∈ rMatrixSubalgebra ((2 : K) • f - 1) hR := by
  have hplus (y : L) : rPlus ((2 : K) • f - 1) y = f y := by
    change ⅟(2 : K) • ((2 : K) • f y - y + y) = f y
    rw [sub_add_cancel, invOf_smul_smul]
  have hminus (y : L) : rMinus ((2 : K) • f - 1) y = f y - y := by
    change ⅟(2 : K) • ((2 : K) • f y - y - y) = f y - y
    rw [show (2 : K) • f y - y - y = (2 : K) • (f y - y) by module, invOf_smul_smul]
  refine exists_congr fun y => ?_
  rw [← hminus, ← hplus]
  exact Prod.mk_inj.symm

/-- The subalgebra attached to a classical r-matrix `R` consists of the pairs of the operator
`R₊ = (R + 1) / 2`. -/
theorem mem_rMatrixSubalgebra_iff (hR : IsModifiedYangBaxter B 1 R) (u v : L) :
    (u, v) ∈ rMatrixSubalgebra R hR ↔ IsPair (rPlus R) u v := by
  obtain ⟨f, rfl⟩ : ∃ f : Module.End K L, R = (2 : K) • f - 1 :=
    ⟨rPlus R, by
      change R = (2 : K) • ⅟(2 : K) • (R + 1) - 1
      rw [smul_invOf_smul, add_sub_cancel_right]⟩
  have hf : rPlus ((2 : K) • f - 1) = f := by
    change ⅟(2 : K) • ((2 : K) • f - 1 + 1) = f
    rw [sub_add_cancel, invOf_smul_smul]
  rw [hf, isPair_iff hR]

/-- The pairs of an operator `f` form a Lie subalgebra exactly if `2 f - 1` solves the modified
classical Yang–Baxter equation with constant `1`. -/
theorem isModifiedYangBaxter_iff : IsModifiedYangBaxter 0 1 ((2 : K) • f - 1) ↔
    ∀ u v u' v' : L, IsPair f u v → IsPair f u' v' → IsPair f ⁅u, u'⁆ ⁅v, v'⁆ := by
  constructor
  · intro hR u v u' v' h h'
    rw [isPair_iff hR] at h h' ⊢
    exact (rMatrixSubalgebra _ hR).lie_mem h h'
  · refine fun h => ⟨fun x y => by simp, fun x y => ?_⟩
    obtain ⟨z, hz, hz'⟩ := h _ _ _ _ ⟨x, rfl, rfl⟩ ⟨y, rfl, rfl⟩
    obtain rfl : z = ⁅f x, y⁆ + ⁅x, f y⁆ - ⁅x, y⁆ := by
      rw [hz, sub_lie, lie_sub, lie_sub] at hz'
      linear_combination (norm := module) -hz'
    change ⁅(2 : K) • f x - x, (2 : K) • f y - y⁆ -
      ((2 : K) • f (⁅(2 : K) • f x - x, y⁆ + ⁅x, (2 : K) • f y - y⁆) -
        (⁅(2 : K) • f x - x, y⁆ + ⁅x, (2 : K) • f y - y⁆)) = -((1 : K) • ⁅x, y⁆)
    simp only [sub_lie, lie_sub, smul_lie, lie_smul, map_add, map_sub, map_smul] at hz ⊢
    linear_combination (norm := module) -(4 : K) • hz

end Published.Links.RMatrixSubalgebra
