/-
The multiplication by an imaginary quaternion on pairs of a vector and three vectors.
-/
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Multiplication by an imaginary quaternion on pairs

## Main results

* `FurtherProofs.InstantonKnot.fieldMap`: the left multiplication by an imaginary quaternion on
  the pairs of a vector and three vectors, which are the real part and the imaginary part of a
  quaternion.
-/

open scoped Topology RealInnerProductSpace Matrix
open Set Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

section Values

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The left multiplication by an imaginary quaternion on the pairs of a vector and three vectors,
which are the real part and the imaginary part of a quaternion. -/
def fieldMap (v : Fin 3 → ℝ) : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) →ₗ[ℝ]
    WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) where
  toFun p := WithLp.toLp 2 (-∑ j, v j • p.snd j, WithLp.toLp 2 fun i =>
    v i • p.fst + (v (i + 1) • p.snd (i + 2) - v (i + 2) • p.snd (i + 1)))
  map_add' p q := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
    · change -∑ j, v j • (p.snd j + q.snd j) = -∑ j, v j • p.snd j + -∑ j, v j • q.snd j
      rw [← neg_add, ← Finset.sum_add_distrib]
      simp only [smul_add]
    · change v i • (p.fst + q.fst) + (v (i + 1) • (p.snd (i + 2) + q.snd (i + 2)) -
          v (i + 2) • (p.snd (i + 1) + q.snd (i + 1))) =
        v i • p.fst + (v (i + 1) • p.snd (i + 2) - v (i + 2) • p.snd (i + 1)) +
          (v i • q.fst + (v (i + 1) • q.snd (i + 2) - v (i + 2) • q.snd (i + 1)))
      simp only [smul_add]
      abel
  map_smul' c p := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
    · change -∑ j, v j • c • p.snd j = c • -∑ j, v j • p.snd j
      simp only [smul_neg, Finset.smul_sum, smul_comm c]
    · change v i • c • p.fst + (v (i + 1) • c • p.snd (i + 2) - v (i + 2) • c • p.snd (i + 1)) =
        c • (v i • p.fst + (v (i + 1) • p.snd (i + 2) - v (i + 2) • p.snd (i + 1)))
      simp only [smul_add, smul_sub, smul_comm c]

end Values

end FurtherProofs.InstantonKnot
