import Canon.Lemmas.CobordismGeneral.Sites.SaddleFunction
import Canon.Lemmas.Links3.Analysis.SaddleFunction

/-!
# Strict saddle functions

The functions of the squeezing argument for critical points are the strict saddle functions of
class `C²` on open sets whose second derivative is definite in each of the two variables.

## Main result

* `Published3.Links.SaddleFunction.isSaddleFun_iff`
-/

namespace Published3.Links.SaddleFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The functions of the squeezing argument are the strict saddle functions of class `C²`, on open
domains, whose second derivative is negative definite in the first variable and positive definite
in the second. -/
theorem isSaddleFun_iff {f : E × F → ℝ} {U : Set E} {V : Set F} :
    CobordismGeneral.IsSaddleFun f U V ↔
      IsStrictSaddleOn f U V ∧ IsOpen U ∧ IsOpen V ∧ ContDiffOn ℝ 2 f (U ×ˢ V) ∧
        (∀ p ∈ U ×ˢ V, ∀ u : E, u ≠ 0 → fderiv ℝ (fderiv ℝ f) p (u, 0) (u, 0) < 0) ∧
          ∀ p ∈ U ×ˢ V, ∀ v : F, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p (0, v) (0, v) :=
  ⟨fun h => ⟨isStrictSaddleOn_of_fderiv h.convex_fst h.convex_snd
      (fun _ hp => h.contDiffOn.contDiffAt ((h.isOpen_fst.prod h.isOpen_snd).mem_nhds hp)) h.neg
        h.pos, h.isOpen_fst, h.isOpen_snd, h.contDiffOn, h.neg, h.pos⟩,
    fun ⟨h, hU, hV, hf, h₁, h₂⟩ => ⟨h.convex_left, h.convex_right, hU, hV, hf, h₁, h₂⟩⟩

end Published3.Links.SaddleFunction
