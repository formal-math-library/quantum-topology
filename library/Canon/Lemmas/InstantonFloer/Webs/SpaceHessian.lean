/-
The extended Hessian at the product connection on space, without perturbation.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# The extended Hessian on space

Space carries the product connection and the perturbation with no terms.  The extended Hessian there
is computed from partial derivatives of components.

## Main definitions

* `InstantonWeb.SpaceHessian.spaceLift`: the lift of the product bundle in one piece.
* `InstantonWeb.SpaceHessian.productForm`: the product connection.
* `InstantonWeb.SpaceHessian.constPair`: a constant section.
* `InstantonWeb.SpaceHessian.constForm`: a constant 1-form.
-/

noncomputable section

namespace InstantonWeb.SpaceHessian

open Set FlatModel

/-- The lift in one piece on all of space. -/
def spaceLift : SpinLift trivialBundle (univ \ ((∅ : Set (Coord 3)) ∪ ∅)) :=
  flatLift (by simp)

/-- The components of the product connection. -/
def productForm : FrameOneForm (smoothAtlas 3) := fun _ _ _ => 0

/-- The perturbation with no terms. -/
abbrev noTerms : Perturbation (smoothAtlas 3) univ ∅ := []

/-- The pair of a constant section and zero. -/
def constPair : FramePair (smoothAtlas 3) := (fun _ _ => generator, 0)

/-- The generator of the rotations about the axis `1`. -/
def generator' : End3 := ofMatrix !![0, 0, 1; 0, 0, 0; -1, 0, 0]

/-- The components `c J dx₀`. -/
def constForm (c : ℝ) : FrameOneForm (smoothAtlas 3) :=
  fun _ _ μ => if μ = 0 then c • generator else 0

theorem generator_ne_zero : generator ≠ 0 := fun e => by
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [generator, ofMatrix_apply] at this

theorem generator_ne_neg : generator ≠ -generator := fun e => by
  have := congrArg (fun a : End3 => a (EuclideanSpace.single 1 1) 2) e
  simp [generator, ofMatrix_apply] at this
  norm_num at this

theorem pderiv_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin 3) (c : F)
    (x : Coord 3) : pderiv μ (fun _ => c) x = 0 := by
  simp [pderiv]

theorem pderiv_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin 3)
    (x : Coord 3) : pderiv μ (0 : Coord 3 → F) x = 0 :=
  pderiv_const μ 0 x

theorem gram_flat (x : Coord 3) : flatMetric.gram () x = 1 := rfl

theorem form_zero_apply (x : Coord 3) (μ : Fin 3) :
    (0 : FrameOneForm (smoothAtlas 3)) () x μ = 0 := rfl

theorem section_zero_apply (x : Coord 3) : (0 : FrameZeroForm (smoothAtlas 3)) () x = 0 := rfl

theorem section_zero_eq : (0 : FrameZeroForm (smoothAtlas 3)) () = fun _ => (0 : End3) := rfl

theorem sub_apply_form (a b : FrameOneForm (smoothAtlas 3)) (x : Coord 3) (μ : Fin 3) :
    (a - b) () x μ = a () x μ - b () x μ := rfl

theorem neg_apply_section (a : FrameZeroForm (smoothAtlas 3)) (x : Coord 3) :
    (-a) () x = -a () x := rfl

theorem gradientDeriv_noTerms (B b : FrameOneForm (smoothAtlas 3)) :
    noTerms.gradientDeriv flatMetric spaceLift B b = 0 := by
  funext i x μ
  simp [Perturbation.gradientDeriv, gradient_nil_eq]

end InstantonWeb.SpaceHessian

end
