/-
The directions of the tangent vectors of a surface immersed in the plane.
-/
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Surface.SpinStructureChart

/-!
# Directions of tangent vectors under an immersion in the plane

Let `f : S → ℂ` be a map of class `C¹` with injective differentials.  The differential of `f` sends
a nonzero tangent vector of `S` to a nonzero complex number, whose direction is a continuous map
from the bundle of nonzero tangent vectors to the unit circle.

## Main definitions and results

* `Manifold.PuncturedTangentBundle.planeVector f`: the complex number `df(w)` of a nonzero tangent
  vector `w`.
* `Manifold.PuncturedTangentBundle.planeDirection f hf hf'`: its direction `df(w) / ‖df(w)‖`.
* `Manifold.PuncturedTangentBundle.planeDirection_fibreCircle_neg`: on a fibre circle the direction
  commutes with the antipodal map.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold.PuncturedTangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S]

/-- The image `df(w)` of a nonzero tangent vector `w` of `S` under the differential of a map `f`
from `S` to the complex plane, as a complex number. -/
def planeVector (f : S → ℂ) (v : PuncturedTangentBundle I S) : ℂ :=
  mfderiv I 𝓘(ℝ, ℂ) f v.1.1 v.1.2

omit [IsManifold I 1 S] in
/-- The image of a nonzero tangent vector under the differential of an immersion is nonzero. -/
theorem planeVector_ne_zero {f : S → ℂ} (hf' : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, ℂ) f p))
    (v : PuncturedTangentBundle I S) : planeVector f v ≠ 0 :=
  (map_ne_zero_iff (mfderiv I 𝓘(ℝ, ℂ) f v.1.1) (hf' v.1.1)).2 v.2

/-- The image of a nonzero tangent vector under the differential of a map of class `C¹` depends
continuously on the vector. -/
theorem continuous_planeVector {f : S → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) 1 f) :
    Continuous (planeVector f : PuncturedTangentBundle I S → ℂ) :=
  ((continuous_snd.comp (continuous_tangentBundle_toProd (I := 𝓘(ℝ, ℂ)) (M := ℂ))).comp
    (hf.continuous_tangentMap le_rfl)).comp continuous_subtype_val

/-- The direction `df(w) / ‖df(w)‖` of the image of a nonzero tangent vector `w` of `S` under the
differential of an immersion `f` of `S` in the complex plane. -/
def planeDirection (f : S → ℂ) (hf : ContMDiff I 𝓘(ℝ, ℂ) 1 f)
    (hf' : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, ℂ) f p)) :
    C(PuncturedTangentBundle I S, Circle) :=
  Circle.unitDirection ⟨planeVector f, continuous_planeVector hf⟩ (planeVector_ne_zero hf')

/-- The direction of a nonzero tangent vector `w` is `df(w) / ‖df(w)‖`. -/
theorem coe_planeDirection (f : S → ℂ) (hf : ContMDiff I 𝓘(ℝ, ℂ) 1 f)
    (hf' : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, ℂ) f p)) (v : PuncturedTangentBundle I S) :
    (planeDirection f hf hf' v : ℂ) = planeVector f v / ‖planeVector f v‖ :=
  rfl

/-- The image of the vectors of a fibre circle under a differential commutes with the antipodal
map. -/
theorem planeVector_fibreCircle_neg (f : S → ℂ) (v : PuncturedTangentBundle I S)
    (e : TangentSpace I v.1.1) (h : LinearIndependent ℝ ![v.1.2, e]) (z : Circle) :
    planeVector f (Surface.fibreCircle v e h (-z)) =
      -planeVector f (Surface.fibreCircle v e h z) := by
  have h1 : (((-z : Circle) : ℂ).re • v.1.2 + ((-z : Circle) : ℂ).im • e : TangentSpace I v.1.1) =
      -((z : ℂ).re • v.1.2 + (z : ℂ).im • e) := by
    rw [Circle.coe_neg, Complex.neg_re, Complex.neg_im, neg_smul, neg_smul, neg_add]
  exact (congrArg (mfderiv I 𝓘(ℝ, ℂ) f v.1.1) h1).trans (map_neg _ _)

/-- The direction of the vectors of a fibre circle commutes with the antipodal map. -/
theorem planeDirection_fibreCircle_neg (f : S → ℂ) (hf : ContMDiff I 𝓘(ℝ, ℂ) 1 f)
    (hf' : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, ℂ) f p)) (v : PuncturedTangentBundle I S)
    (e : TangentSpace I v.1.1) (h : LinearIndependent ℝ ![v.1.2, e]) (z : Circle) :
    planeDirection f hf hf' (Surface.fibreCircle v e h (-z)) =
      -planeDirection f hf hf' (Surface.fibreCircle v e h z) := by
  apply Circle.ext
  rw [Circle.coe_neg, coe_planeDirection, coe_planeDirection, planeVector_fibreCircle_neg, norm_neg,
    neg_div]

end Manifold.PuncturedTangentBundle
