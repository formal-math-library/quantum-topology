import Canon.InstantonFloer.Admissible.Orientation.PathOperators
import Canon.Lemmas.InstantonFloer.Admissible.TorusMetric
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The extended Hessian over the flat torus is complex linear

* `GaugeAnalysis.TorusParity.star_neg_of_skew`: the opposite of a skew map is skew.
* `GaugeAnalysis.TorusParity.neg_mul_of_end`: signs in the first factor of a product.
* `GaugeAnalysis.TorusParity.mul_neg_of_end`: signs in the second factor of a product.
* `GaugeAnalysis.TorusParity.isForm_pairI`: the complex structure preserves the pairs of a section and
  a 1-form.
* `GaugeAnalysis.TorusParity.along`: the covariant derivative along an axis.
* `GaugeAnalysis.TorusParity.extendedHessian_apply`: the extended Hessian of a connection of the flat
  torus.
* `GaugeAnalysis.TorusParity.pderiv_neg`: the partial derivatives of the opposite function.
* `GaugeAnalysis.TorusParity.extendedHessian_pairI`: the Hessian of a connection commutes with the
  complex structure.
-/

open scoped Manifold ContDiff Topology
open Set Module
open InstantonWeb InstantonWeb.FlatModel InstantonFloer.Admissible

noncomputable section

namespace GaugeAnalysis.TorusParity

section Algebra

/-- A real space with an operator of square `-1` has even dimension. -/
theorem even_finrank {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (J : V →ₗ[ℝ] V) (h : ∀ v, J (J v) = -v) : Even (finrank ℝ V) := by
  by_contra hodd
  have e : J.comp J = (-1 : ℝ) • LinearMap.id := LinearMap.ext fun v => by simp [h]
  have hd := congrArg LinearMap.det e
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one,
    (Nat.not_even_iff_odd.1 hodd).neg_one_pow] at hd
  nlinarith [mul_self_nonneg (LinearMap.det J)]

end Algebra

section Torus

open InstantonFloer.Admissible.TorusModel

/-- The constant field along the first axis of the flat torus. -/
def axisField : UnitField metric where
  toFun _ _ := EuclideanSpace.single 0 1
  contDiffOn_toFun _ := contDiffOn_const
  unit _ _ _ := by simp [metric, Matrix.one_apply, PiLp.single_apply]
  fderiv_lift i j U ψ hl r hr := by
    refine coord_ext fun ν => ?_
    have h := congrFun (congrFun (jacobian_lift hl hr) ν) 0
    simpa [jacobian, Matrix.one_apply, PiLp.single_apply] using h

/-- The complex structure of the field along the first axis. -/
theorem pairI_axisField (u : FramePair atlas) :
    axisField.pairI u = (fun i x => -u.2 i x 0,
      fun i x => ![u.1 i x, -u.2 i x 2, u.2 i x 1]) := by
  refine Prod.ext ?_ ?_
  · funext i x
    simp [UnitField.pairI, axisField, zero_smul_end]
  · funext i x μ
    fin_cases μ <;>
      simp [UnitField.pairI, UnitField.flat, axisField, starTwo, gram_metric,
        Matrix.one_apply, zero_smul_end]

theorem pairI_add (u v : FramePair atlas) :
    axisField.pairI (u + v) = axisField.pairI u + axisField.pairI v := by
  simp only [pairI_axisField]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · show -(u.2 i x 0 + v.2 i x 0) = -u.2 i x 0 + -v.2 i x 0
    exact neg_add _ _
  · fin_cases μ
    · rfl
    · show -(u.2 i x 2 + v.2 i x 2) = -u.2 i x 2 + -v.2 i x 2
      exact neg_add _ _
    · rfl

theorem pairI_smul (c : ℝ) (u : FramePair atlas) :
    axisField.pairI (c • u) = c • axisField.pairI u := by
  simp only [pairI_axisField]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp
  · fin_cases μ <;> simp

theorem pairI_pairI (u : FramePair atlas) : axisField.pairI (axisField.pairI u) = -u := by
  simp only [pairI_axisField]
  refine Prod.ext rfl (funext fun i => funext fun x => funext fun μ => ?_)
  fin_cases μ <;> simp

/-- The complex structure on paths. -/
def turn : FramePairPath atlas →ₗ[ℝ] FramePairPath atlas where
  toFun u t := axisField.pairI (u t)
  map_add' u v := funext fun t => pairI_add (u t) (v t)
  map_smul' c u := funext fun t => pairI_smul c (u t)

theorem turn_apply (u : FramePairPath atlas) (t : ℝ) : turn u t = axisField.pairI (u t) := rfl

theorem turn_turn (u : FramePairPath atlas) : turn (turn u) = -u :=
  funext fun t => pairI_pairI (u t)

theorem norm_iteratedFDeriv_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : E → F) (p : E) :
    ‖iteratedFDeriv ℝ k (fun q => -f q) p‖ = ‖iteratedFDeriv ℝ k f p‖ := by
  rw [show (fun q => -f q) = -f from rfl, iteratedFDeriv_neg_apply, norm_neg]

theorem star_neg_of_skew {a : End3} (h : star a = -a) : star (-a) = - -a :=
  (star_neg a).trans (congrArg Neg.neg h)

theorem neg_mul_of_end (a b : End3) : -a * b = -(a * b) := neg_mul a b

theorem mul_neg_of_end (a b : End3) : a * -b = -(a * b) := mul_neg a b

variable {w : Set Torus} {P : BifoldBundle atlas}

/-- The complex structure preserves the pairs of a section and a 1-form. -/
theorem isForm_pairI {u : FramePair atlas} (h : P.IsZeroForm u.1 ∧ P.IsOneForm u.2) :
    P.IsZeroForm (axisField.pairI u).1 ∧ P.IsOneForm (axisField.pairI u).2 := by
  obtain ⟨⟨zc, z0, zs, ze⟩, oc, o0, os, oe⟩ := h
  have oe' : ∀ i j U ψ, atlas.IsLift i j U ψ → ∀ r ∈ U, ∀ μ,
      u.2 j (ψ r) μ * P.transition i j r (ψ r) =
        P.transition i j r (ψ r) * u.2 i r μ := fun i j U ψ hl r hr μ => by
    simpa [jacobian_lift hl hr, Matrix.one_apply, Fin.sum_univ_three,
      zero_smul_end] using oe i j U ψ hl r hr (isFree_empty r) μ
  simp only [pairI_axisField]
  refine ⟨⟨fun i => (oc i 0).neg, fun i x hx => by simp [o0 i x hx],
    fun i x => star_neg_of_skew (os i x 0), fun i j U ψ hl r hr _ => ?_⟩,
    fun i μ => ?_, fun i x hx => ?_, fun i x μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
  · simp [neg_mul_of_end, mul_neg_of_end, oe' i j U ψ hl r hr 0]
  · fin_cases μ
    · exact zc i
    · exact (oc i 2).neg
    · exact oc i 1
  · funext μ
    fin_cases μ <;> simp [o0 i x hx, z0 i x hx]
  · fin_cases μ
    · exact zs i x
    · exact star_neg_of_skew (os i x 2)
    · exact os i x 1
  · fin_cases μ <;> simp [jacobian_lift hl hr, Matrix.one_apply,
      zero_smul_end, neg_mul_of_end, mul_neg_of_end, ze i j U ψ hl r hr (isFree_empty r),
      oe' i j U ψ hl r hr]

variable (L : SpinLift P (univ \ (∅ ∪ w))) (B : FrameOneForm atlas)

/-- The covariant derivative along an axis. -/
def along (i : atlas.Index) (μ : Fin 3) (f : Coord 3 → End3) (x : Coord 3) : End3 :=
  pderiv μ f x + (B i x μ * f x - f x * B i x μ)

/-- The extended Hessian of a connection of the flat torus. -/
theorem extendedHessian_apply (u : FramePair atlas) (i : atlas.Index) (x : Coord 3) :
    (extendedHessian metric ([] : Perturbation atlas univ w) L B u).1 i x =
        ∑ μ, along B i μ (fun y => u.2 i y μ) x ∧
      ∀ μ, (extendedHessian metric ([] : Perturbation atlas univ w) L B u).2 i x μ =
        along B i (μ + 1) (fun y => u.2 i y (μ + 2)) x -
          along B i (μ + 2) (fun y => u.2 i y (μ + 1)) x - along B i μ (u.1 i) x := by
  have hr : ∀ μ, raised metric u.2 i μ = fun y => u.2 i y μ := fun μ => funext fun y => by
    fin_cases μ <;> simp [raised, gram_metric, Matrix.one_apply, zero_smul_end]
  have hg : Perturbation.gradientDeriv ([] : Perturbation atlas univ w) metric L B u.2 = 0 := by
    funext i x μ
    simp [Perturbation.gradientDeriv, gradient_nil_eq]
  refine ⟨?_, fun μ => ?_⟩
  · simp [extendedHessian, covAdjoint, along, hr, gram_metric]
  · simp only [extendedHessian, hg, along]
    fin_cases μ <;> simp [starTwo, covCurl, covDeriv, gram_metric, Matrix.one_apply,
      zero_smul_end] <;> abel

theorem pderiv_neg (μ : Fin 3) (f : Coord 3 → End3) (x : Coord 3) :
    pderiv μ (fun y => -f y) x = -pderiv μ f x := by
  simp [pderiv, fderiv_fun_neg]

/-- The Hessian of a connection commutes with the complex structure. -/
theorem extendedHessian_pairI (u : FramePair atlas) :
    extendedHessian metric ([] : Perturbation atlas univ w) L B
        (axisField.pairI u) =
      axisField.pairI
        (extendedHessian metric ([] : Perturbation atlas univ w) L B u) := by
  simp only [pairI_axisField]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp [extendedHessian_apply, along, pderiv_neg, mul_neg_of_end, neg_mul_of_end,
      Fin.sum_univ_three]
    module
  · fin_cases μ <;> simp [extendedHessian_apply, along, pderiv_neg, mul_neg_of_end, neg_mul_of_end,
      Fin.sum_univ_three] <;> module

end Torus

end GaugeAnalysis.TorusParity

end
