import Canon.Lemmas.Tangle.GraphBraid.Basic
import Canon.Published3.Braid.SmoothIsotopy
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Braids of graphs are smooth braids in a rectangle

The proofs describe the strands of a braid in a box of width `W` and height `H` by plane curves `P
i`, which give the place of the `i`-th strand at each height. Read at the constant speed `H`, these
curves are the official smooth braids in the rectangle `(0, W) × (-1, 1)` whose end points lie on
the real axis.

## Main result

* `Published3.Links.GraphBraid.isGraphBraid_iff_isSmoothBraid`
-/

open Complex Set
open scoped ContDiff

namespace Published3.Links.GraphBraid

/-- **Braids of graphs.** In a box of positive width and height, plane curves over the height are
the strands of a braid of graphs exactly when the moving points that run along them form a smooth
braid in the open rectangle from points of the real axis to points of the real axis. -/
theorem isGraphBraid_iff_isSmoothBraid {n : ℕ} {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    {P : Fin n → ℝ → ℝ × ℝ} : TangleB.IsGraphBraid W H P ↔
      IsSmoothBraid (Ioo 0 W ×ℂ Ioo (-1) 1) (fun i => ((P i 0).1 : ℂ)) (fun i => ((P i H).1 : ℂ))
        fun i t => ⟨(P i (H * t)).1, (P i (H * t)).2⟩ := by
  have hz {z : ℝ} (h : z ∈ Icc (0 : ℝ) H) : z / H ∈ Icc (0 : ℝ) 1 ∧ H * (z / H) = z :=
    ⟨⟨div_nonneg h.1 hH.le, (div_le_one hH).2 h.2⟩, mul_div_cancel₀ z hH.ne'⟩
  have ht {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : H * t ∈ Icc (0 : ℝ) H :=
    ⟨mul_nonneg hH.le h.1, mul_le_of_le_one_right hH.le h.2⟩
  constructor
  · refine fun h => ⟨fun i => equivRealProdCLM.symm.contDiff.comp
      ((h.contDiff i).comp (contDiff_const.mul contDiff_id)), fun i => ?_, fun i => ?_,
      fun t t01 i j e => h.inj i j _ (ht t01) ?_, fun t t01 i => ?_⟩
    · exact Complex.ext (by simp) (by simp [h.bot i])
    · exact Complex.ext (by simp) (by simp [h.top i])
    · exact Prod.ext (congrArg re e) (congrArg im e)
    · have := h.mem i _ (ht t01)
      exact ⟨⟨this.1, this.2.1⟩, this.2.2.1, this.2.2.2⟩
  · refine fun h => ⟨hW, hH, fun i => ?_, fun i z z01 => ?_, fun i => ?_, fun i => ?_,
      fun i j z z01 e => h.injective _ (hz z01).1 ?_⟩
    · have := (equivRealProdCLM.contDiff.comp (h.contDiff i)).comp (contDiff_id.div_const H)
      simpa [Function.comp_def, mul_div_cancel₀ _ hH.ne'] using this
    · have := h.mem _ (hz z01).1 i
      rw [(hz z01).2] at this
      exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩
    · simpa using congrArg im (h.apply_zero i)
    · simpa using congrArg im (h.apply_one i)
    · simp only [(hz z01).2, e]

end Published3.Links.GraphBraid
