/-
The Leibniz rule of the Levi-Civita derivative, and its values on Euclidean space.
-/
import Canon.Lemmas.Manifold.LeviCivita
import Canon.Lemmas.Manifold.LeviCivita.ModelSpace
import Canon.Lemmas.Riemannian.Warped

/-!
# The Levi-Civita derivative of a multiple of a field, and on Euclidean space

* `FurtherNotions.LeviCivita.leviCivita_smul`: the Leibniz rule `∇_v (f Y) = df(v) Y + f ∇_v Y`.
* `FurtherNotions.LeviCivita.leviCivita_flatMetric`: on Euclidean space `∇_v f` is the directional
  derivative.
* `FurtherNotions.LeviCivita.leviCivita_expLineMetric`: for `exp (2t) dt²` on the line `∇_{∂t} ∂t = ∂t`.
-/

open Bundle Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.LeviCivita

open Manifold Manifold.leviCivita

/-- Christoffel symbols are homogeneous in the second vector. -/
theorem christoffel_smul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y a w : E) (c : ℝ) :
    Riemannian.christoffel G y a (c • w) = c • Riemannian.christoffel G y a w := by
  have h : Riemannian.christoffelLower G y a (c • w) =
      c • Riemannian.christoffelLower G y a w := by
    ext d
    simp only [Riemannian.christoffelLower_eq, map_smul, smul_apply, smul_eq_mul]
    ring
  simp only [Riemannian.christoffel, h, map_smul]

section Leibniz

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- **The Leibniz rule** `∇_v (f Y) = df(v) Y + f ∇_v Y`. -/
theorem leviCivita_smul {f : M → ℝ} {Y : (x : M) → TangentSpace (𝓡 n) x} {x : M}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (v : TangentSpace (𝓡 n) x) :
    leviCivita g (fun y => f y • Y y) x v =
      (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v) • Y x + f x • leviCivita g Y x v := by
  have h1 : chartField (fun y => f y • Y y) x =
      fun z => f ((extChartAt (𝓡 n) x).symm z) • chartField Y x z :=
    funext fun z => map_smul _ _ _
  have hfd : DifferentiableAt ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z))
      (extChartAt (𝓡 n) x x) := by
    have h := hf
    rw [mdifferentiableAt_iff] at h
    simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq,
      differentiableWithinAt_univ] using h.2
  have hm : (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v) =
      fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z)) (extChartAt (𝓡 n) x x) v := by
    rw [hf.mfderiv]
    simp [writtenInExtChartAt, Function.comp_def]
    rfl
  set z₀ := extChartAt (𝓡 n) x x
  set u : EuclideanSpace ℝ (Fin n) := v
  set a : EuclideanSpace ℝ (Fin n) := Y x
  have h2 : fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z) • chartField Y x z) z₀ u =
      f x • fderiv ℝ (chartField Y x) z₀ u +
        fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z)) z₀ u • a := by
    rw [fderiv_fun_smul hfd (differentiableAt_chartField hY)]
    simp only [z₀, a, chartField_self, extChartAt_to_inv, add_apply, smul_apply]
    rfl
  rw [hm]
  show fderiv ℝ (chartField (fun y => f y • Y y) x) z₀ u +
      Riemannian.christoffel (chartMetric g x) z₀ u (f x • a) =
    fderiv ℝ (fun z => f ((extChartAt (𝓡 n) x).symm z)) z₀ u • a + f x •
      (fderiv ℝ (chartField Y x) z₀ u + Riemannian.christoffel (chartMetric g x) z₀ u a)
  rw [h1, h2, christoffel_smul_right]
  module

end Leibniz

/-- On Euclidean space the Levi-Civita derivative is the directional derivative. -/
theorem leviCivita_flatMetric {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    leviCivita (Riemannian.flatMetric (EuclideanSpace ℝ (Fin n))) f x v = fderiv ℝ f x v := by
  have hx : extChartAt (𝓡 n) x x = x := by simp [chartAt_self_eq]
  show fderiv ℝ (chartField f x) (extChartAt (𝓡 n) x x) v +
    Riemannian.christoffel (chartMetric _ x) (extChartAt (𝓡 n) x x) v (f x) = _
  rw [chartField_modelSpace, chartMetric_modelSpace, hx]
  exact (congrArg (fderiv ℝ f x v + ·) (christoffel_constForm _ x v (f x))).trans (add_zero _)

/-- For `exp (2t) dt²` on the line the unit field has derivative the unit vector along itself. -/
theorem leviCivita_expLineMetric (x : EuclideanSpace ℝ (Fin 1)) :
    leviCivita expLineMetric (fun _ => EuclideanSpace.single 0 1) x (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 := by
  refine (leviCivita_coordinateMetric _ _ _ _ x _).trans ?_
  rw [christoffel_expLineForm]
  simp
  rfl

end FurtherNotions.LeviCivita

end
