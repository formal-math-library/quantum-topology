/-
A criterion for strict saddle functions, and their critical points.
-/
import Canon.Lemmas.Links3.Analysis.SecondDerivativeLine
import Canon.Published3.Analysis.SaddleFunction
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Order.SaddlePoint

/-!
# Second derivatives and critical points of strict saddle functions

## Main results

* `Published3.isStrictSaddleOn_of_fderiv`: a function whose second derivative is negative definite
  in the first variable and positive definite in the second is a strict saddle function.
* `Published3.IsStrictSaddleOn.neg_swap`: the negative of a strict saddle function, with the two
  variables exchanged, is again one.
* `Published3.IsStrictSaddleOn.isSaddlePointOn`: the critical points of a strict saddle function are
  saddle points.
-/

open Set SecondDerivative

namespace Published3

section Algebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {f : E × F → ℝ} {U : Set E} {V : Set F}

/-- The negative of a strict saddle function, with the two variables exchanged, is a strict saddle
function. -/
theorem IsStrictSaddleOn.neg_swap (h : IsStrictSaddleOn f U V) :
    IsStrictSaddleOn (fun q : F × E => -f q.swap) V U :=
  ⟨h.convex_right, h.convex_left, fun x hx => (h.strictConvexOn x hx).neg,
    fun y hy => (h.strictConcaveOn y hy).neg⟩

end Algebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × F → ℝ} {U : Set E} {V : Set F}

/-- A function whose second derivative is positive definite in the second variable is strictly
convex in that variable. -/
theorem strictConvexOn_of_fderiv (hV : Convex ℝ V) {x : E}
    (hf : ∀ y ∈ V, ContDiffAt ℝ 2 f (x, y))
    (h : ∀ y ∈ V, ∀ v : F, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) (x, y) (0, v) (0, v)) :
    StrictConvexOn ℝ V fun y => f (x, y) := by
  refine ⟨hV, fun y hy z hz hyz a b ha hb hab => ?_⟩
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (z - y) ∈ V := fun t ht => hV.add_smul_sub_mem hy hz ht
  have := lt_chord (f := f) (p := (x, y)) (w := (0, z - y)) (fun t ht => by
      simpa using hf _ (hm t ht)) (fun t ht => by
      simpa using h _ (hm t ht) _ (sub_ne_zero.2 hyz.symm)) ha hb hab
  have e : y + b • (z - y) = a • y + b • z := by
    rw [← sub_eq_iff_eq_add.2 hab.symm]
    module
  simpa [e] using this

/-- A function of class `C²` whose second derivative is negative definite in the first variable and
positive definite in the second is a strict saddle function. -/
theorem isStrictSaddleOn_of_fderiv (hU : Convex ℝ U) (hV : Convex ℝ V)
    (hf : ∀ p ∈ U ×ˢ V, ContDiffAt ℝ 2 f p)
    (h₁ : ∀ p ∈ U ×ˢ V, ∀ u : E, u ≠ 0 → fderiv ℝ (fderiv ℝ f) p (u, 0) (u, 0) < 0)
    (h₂ : ∀ p ∈ U ×ˢ V, ∀ v : F, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p (0, v) (0, v)) :
    IsStrictSaddleOn f U V := by
  refine ⟨hU, hV, fun y hy => neg_strictConvexOn_iff.1 ?_, fun x hx =>
    strictConvexOn_of_fderiv hV (fun y hy => hf _ ⟨hx, hy⟩) fun y hy => h₂ _ ⟨hx, hy⟩⟩
  have hs : ∀ x ∈ U, ContDiffAt ℝ 2 (fun q : F × E => -f q.swap) (y, x) := fun x hx =>
    (ContDiffAt.comp (g := f) (f := Prod.swap) (y, x) (hf (x, y) ⟨hx, hy⟩)
      (contDiff_snd.prodMk contDiff_fst).contDiffAt).neg
  refine strictConvexOn_of_fderiv (f := fun q : F × E => -f q.swap) (x := y) hU hs
    fun x hx u hu => ?_
  have e1 := iterate_deriv_line (f := fun q : F × E => -f q.swap) (p := (y, x)) (w := (0, u))
    (t := 0) (by simpa using hs x hx)
  have e2 := iterate_deriv_line (f := f) (p := (x, y)) (w := (u, 0)) (t := 0)
    (by simpa using hf (x, y) ⟨hx, hy⟩)
  rw [zero_smul, add_zero] at e1 e2
  have e : fderiv ℝ (fderiv ℝ fun q : F × E => -f q.swap) (y, x) (0, u) (0, u) =
      -fderiv ℝ (fderiv ℝ f) (x, y) (u, 0) (u, 0) := by
    rw [← e1, ← e2]
    simp [deriv.fun_neg']
  rw [e, neg_pos]
  exact h₁ _ ⟨hx, hy⟩ u hu

namespace IsStrictSaddleOn

/-- At a critical point the function is minimal in the second variable. -/
theorem le_of_hasFDerivAt_zero (h : IsStrictSaddleOn f U V) {x : E} {y z : F} (hx : x ∈ U)
    (hy : y ∈ V) (hz : z ∈ V) (hc : HasFDerivAt f (0 : E × F →L[ℝ] ℝ) (x, y)) :
    f (x, y) ≤ f (x, z) := by
  have hl : HasDerivAt (fun s : ℝ => (x, AffineMap.lineMap y z s)) ((0 : E), z - y) 0 :=
    (hasDerivAt_const 0 x).prodMk AffineMap.hasDerivAt_lineMap
  have hd : HasDerivAt (fun s : ℝ => f (x, AffineMap.lineMap y z s)) 0 0 := by
    have h0 : HasFDerivAt f (0 : E × F →L[ℝ] ℝ) (x, AffineMap.lineMap y z (0 : ℝ)) := by
      simpa using hc
    exact h0.comp_hasDerivAt (0 : ℝ) hl
  have hs := ((h.strictConvexOn x hx).convexOn.comp_affineMap
    (AffineMap.lineMap y z)).le_slope_of_hasDerivAt (x := 0) (y := 1) (by simpa using hy)
    (by simpa using hz) one_pos hd
  simpa [slope_def_field] using hs

/-- A critical point of a strict saddle function is a saddle point: the function is maximal there
in the first variable and minimal in the second. -/
theorem isSaddlePointOn (h : IsStrictSaddleOn f U V) {x : E} {y : F} (hx : x ∈ U) (hy : y ∈ V)
    (hc : HasFDerivAt f (0 : E × F →L[ℝ] ℝ) (x, y)) :
    IsSaddlePointOn V U (fun y x => f (x, y)) y x := by
  have h1 : HasFDerivAt (fun q : F × E => -f q.swap) (0 : F × E →L[ℝ] ℝ) (y, x) := by
    have := (HasFDerivAt.comp (f := Prod.swap) (y, x) hc
      (hasFDerivAt_snd.prodMk hasFDerivAt_fst)).neg
    exact this.congr_fderiv (by simp)
  intro z hz w hw
  exact (neg_le_neg_iff.1 (h.neg_swap.le_of_hasFDerivAt_zero hy hx hw h1)).trans
    (h.le_of_hasFDerivAt_zero hx hy hz hc)

end IsStrictSaddleOn

end Published3
