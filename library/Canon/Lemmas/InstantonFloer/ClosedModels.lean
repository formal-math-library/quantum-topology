/-
Oriented frames of the flat torus, of the half-turn manifold and of the product of the hyperbolic
plane with a line, on which the calculus of connections in a frame can be computed.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Manifold.HalfTurnOrientation
import Canon.Lemmas.Manifold.TorusFrameHalfSpace
import Canon.Manifold.Orientation.Euclidean

/-!
# Model frames for connections on three-manifolds

* `InstantonFloer.Closed.torusModel`: the coordinate frame of `ℝ³ / ℤ³`, commuting fields.
* `InstantonFloer.Closed.halfTurnModel`: the twisted frame of the half-turn manifold, constant
  structure functions and vanishing divergences.
* `InstantonFloer.Closed.hyperbolicModel`: the frame `∂₀, exp x₀ ∂₁, ∂₂` of `ℝ³`, for which the
  first field has divergence `-1`.
-/

open scoped Manifold ContDiff Quaternion
open Set Module

noncomputable section

namespace InstantonFloer.Closed

/-- The coordinate frame of the flat torus, as an oriented frame. -/
def torusModel : OrientedFrame (Manifold.FlatTorus.orientation 3) where
  toFun := Manifold.FlatTorus.torusFrame
  isFrame := Manifold.FlatTorus.isLocalFrameOn_torusFrame
  positive := Manifold.FlatTorus.orientation_torusFrame 3

/-- The derivative along the coordinate frame is the partial derivative of the pull-back. -/
theorem torusModel_deriv_proj (a : Fin 3) (f : Manifold.FlatTorus 3 → ℍ[ℝ])
    (z : EuclideanSpace ℝ (Fin 3)) :
    torusModel.deriv a f (Manifold.FlatTorus.proj z) =
      fderiv ℝ (f ∘ Manifold.FlatTorus.proj) z (EuclideanSpace.single a 1) :=
  Manifold.FlatTorus.frameDeriv_torusFrame_proj a f z

/-- A constant function has derivative zero along the coordinate frame. -/
theorem torusModel_deriv_const (a : Fin 3) (p : ℍ[ℝ]) (x : Manifold.FlatTorus 3) :
    torusModel.deriv a (fun _ => p) x = 0 :=
  Manifold.FlatTorus.frameDeriv_torusFrame_const a p x

/-- The coordinate fields of the torus commute. -/
theorem torusModel_structureFunction (i j k : Fin 3) (x : Manifold.FlatTorus 3) :
    Manifold.structureFunction torusModel.isFrame i j k x = 0 :=
  Manifold.FlatTorus.structureFunction_torusFrame i j k x

/-- The coordinate fields of the torus are divergence free. -/
theorem torusModel_frameDivergence (i : Fin 3) (x : Manifold.FlatTorus 3) :
    Manifold.frameDivergence torusModel.isFrame i x = 0 :=
  Manifold.FlatTorus.frameDivergence_torusFrame i x

/-- The twisted frame of the half-turn manifold, as an oriented frame. -/
def halfTurnModel : OrientedFrame Manifold.HalfTurn.orientation where
  toFun := Manifold.HalfTurn.frame
  isFrame := Manifold.HalfTurn.isLocalFrameOn_frame
  positive := Manifold.HalfTurn.orientation_frame

/-- The brackets of the twisted frame are `[e₀, e₁] = 2π e₂` and `[e₀, e₂] = -2π e₁`. -/
theorem halfTurnModel_structureFunction (i j k : Fin 3) (x : Manifold.HalfTurn) :
    Manifold.structureFunction halfTurnModel.isFrame i j k x =
      Manifold.HalfTurn.structureConst i j k :=
  Manifold.HalfTurn.structureFunction_frame i j k x

/-- The factors of the hyperbolic frame: `exp x₀` for the second field and one for the others. -/
def hyperbolicFactor (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if i = 1 then Real.exp (x 0) else 1

/-- The factors are smooth. -/
theorem contDiff_hyperbolicFactor (i : Fin 3) : ContDiff ℝ ∞ (hyperbolicFactor i) := by
  unfold hyperbolicFactor
  split_ifs
  · exact Real.contDiff_exp.comp
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  · exact contDiff_const

/-- The factors are positive. -/
theorem hyperbolicFactor_pos (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < hyperbolicFactor i x := by
  unfold hyperbolicFactor
  split_ifs
  · exact Real.exp_pos _
  · exact one_pos

/-- The fields `∂₀, exp x₀ ∂₁, ∂₂` of `ℝ³`. -/
def hyperbolicFrame (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : TangentSpace (𝓡 3) x :=
  (hyperbolicFactor i x • EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- The values of the hyperbolic frame at a point, as a basis. -/
def hyperbolicBasis (x : EuclideanSpace ℝ (Fin 3)) : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.unitsSMul
    fun i => Units.mk0 (hyperbolicFactor i x) (hyperbolicFactor_pos i x).ne'

/-- The basis consists of the values of the frame. -/
theorem hyperbolicBasis_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    hyperbolicBasis x i = hyperbolicFrame i x := by
  rw [hyperbolicBasis, Basis.unitsSMul_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, Units.smul_def]
  rfl

/-- The hyperbolic fields form a smooth frame. -/
theorem isLocalFrameOn_hyperbolicFrame :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ hyperbolicFrame univ where
  linearIndependent {x} _ := by
    have h := (hyperbolicBasis x).linearIndependent
    rw [show ⇑(hyperbolicBasis x) = fun i => hyperbolicFrame i x from
      funext (hyperbolicBasis_apply x)] at h
    exact h
  generating {x} _ := by
    have h := (hyperbolicBasis x).span_eq
    rw [show ⇑(hyperbolicBasis x) = fun i => hyperbolicFrame i x from
      funext (hyperbolicBasis_apply x)] at h
    exact h.ge
  contMDiffOn i := by
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    exact ((contDiff_hyperbolicFactor i).smul contDiff_const).contDiffOn

/-- The hyperbolic frame is positive for the standard orientation. -/
theorem orientation_hyperbolicFrame (x : EuclideanSpace ℝ (Fin 3)) :
    ((isLocalFrameOn_hyperbolicFrame.toBasisAt (mem_univ x)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
      (Manifold.Orientation.euclidean 3).toFun x := by
  have hB : (show Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) from
      isLocalFrameOn_hyperbolicFrame.toBasisAt (mem_univ x)) = hyperbolicBasis x :=
    Basis.eq_of_apply_eq fun j =>
      (IsLocalFrameOn.toBasisAt_coe _ (mem_univ x) j).trans (hyperbolicBasis_apply x j).symm
  have ho : (hyperbolicBasis x).orientation =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, hyperbolicBasis, Basis.det_unitsSMul_self]
    exact Finset.prod_pos fun i _ => hyperbolicFactor_pos i x
  rw [Basis.orientation_reindex]
  exact congrArg _ ((congrArg Basis.orientation hB).trans ho)

/-- The frame `∂₀, exp x₀ ∂₁, ∂₂` of `ℝ³`, as an oriented frame. -/
def hyperbolicModel : OrientedFrame (Manifold.Orientation.euclidean 3) where
  toFun := hyperbolicFrame
  isFrame := isLocalFrameOn_hyperbolicFrame
  positive := orientation_hyperbolicFrame

/-- The coefficients of the values of the frame in the frame. -/
theorem coeff_hyperbolicFrame (j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    isLocalFrameOn_hyperbolicFrame.coeff j x (hyperbolicFrame k x) = if k = j then 1 else 0 := by
  rw [IsLocalFrameOn.coeff, dif_pos (mem_univ x),
    ← IsLocalFrameOn.toBasisAt_coe isLocalFrameOn_hyperbolicFrame (mem_univ x) k,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

/-- The first field of the hyperbolic frame has divergence `-1`. -/
theorem hyperbolicModel_frameDivergence_zero (x : EuclideanSpace ℝ (Fin 3)) :
    Manifold.frameDivergence hyperbolicModel.isFrame 0 x = -1 := by
  have hd : ∀ k, DifferentiableAt ℝ (hyperbolicFactor k) x := fun k =>
    ((contDiff_hyperbolicFactor k).differentiable (by simp)).differentiableAt
  have h1 : ∀ k, fderiv ℝ (fun y => hyperbolicFactor k y •
      EuclideanSpace.single k (1 : ℝ)) x =
      (fderiv ℝ (hyperbolicFactor k) x).smulRight (EuclideanSpace.single k (1 : ℝ)) := fun k =>
    ((hd k).hasFDerivAt.smul_const (EuclideanSpace.single k (1 : ℝ))).fderiv
  have hbr : ∀ j, VectorField.mlieBracket (𝓡 3) (hyperbolicFrame j) (hyperbolicFrame 0) x =
      ((hyperbolicFactor j x * fderiv ℝ (hyperbolicFactor 0) x (EuclideanSpace.single j 1)) •
          EuclideanSpace.single 0 1 -
        (hyperbolicFactor 0 x * fderiv ℝ (hyperbolicFactor j) x (EuclideanSpace.single 0 1)) •
          EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 3)) := by
    intro j
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ
      (fun y => hyperbolicFactor j y • EuclideanSpace.single j (1 : ℝ))
      (fun y => hyperbolicFactor 0 y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) univ x = _
    rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
    beta_reduce
    rw [h1, h1]
    simp [mul_smul]
  have h0 : fderiv ℝ (hyperbolicFactor 0) x = 0 := by
    have e : hyperbolicFactor 0 = fun _ => (1 : ℝ) := funext fun y => by simp [hyperbolicFactor]
    rw [e]; simp
  have he : fderiv ℝ (hyperbolicFactor 1) x (EuclideanSpace.single 0 1) = Real.exp (x 0) := by
    have e : hyperbolicFactor 1 = fun y : EuclideanSpace ℝ (Fin 3) => Real.exp (y 0) :=
      funext fun y => by simp [hyperbolicFactor]
    rw [e]
    have h := ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)).exp
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) => Real.exp (y 0)) = fun y =>
      Real.exp ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y) from rfl,
      h.fderiv]
    simp
  have h2 : fderiv ℝ (hyperbolicFactor 2) x = 0 := by
    have e : hyperbolicFactor 2 = fun _ => (1 : ℝ) := funext fun y => by simp [hyperbolicFactor]
    rw [e]; simp
  have hz : ∀ j : Fin 3, j ≠ 1 → VectorField.mlieBracket (𝓡 3) (hyperbolicFrame j)
      (hyperbolicFrame 0) x = 0 := by
    intro j hj
    rw [hbr j, h0]
    fin_cases j <;> simp_all <;> rfl
  have ho : VectorField.mlieBracket (𝓡 3) (hyperbolicFrame 1) (hyperbolicFrame 0) x =
      (-1 : ℝ) • hyperbolicFrame 1 x := by
    rw [hbr 1, h0, he]
    simp [hyperbolicFrame, hyperbolicFactor]
    exact (neg_one_smul ℝ _).symm
  change ∑ j, isLocalFrameOn_hyperbolicFrame.coeff j x
    (VectorField.mlieBracket (𝓡 3) (hyperbolicFrame j) (hyperbolicFrame 0) x) = -1
  rw [Fin.sum_univ_three, hz 0 (by decide), hz 2 (by decide), ho, map_zero, map_zero, map_smul,
    coeff_hyperbolicFrame]
  simp

end InstantonFloer.Closed
