import Canon.Lemmas.BandInsulator.FrameLift
import Canon.Lemmas.FurtherNotions.FredholmK.Gradation
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The Hilbert bundle of a frame

An action of a twisting by unitary matrices, with a field of Hermitian involutions, is a twisted
graded Hilbert bundle with finite-dimensional fibre.

## Main definitions

* `FurtherNotions.frameBundle`: the bundle.
* `FurtherNotions.frameGradation`: the second gradation given by a second field of involutions.
-/

noncomputable section

open KTheory Matrix
open FreeFermion (cj cjVec sgn)
open scoped InnerProductSpace

namespace FurtherNotions

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]

/-- The map of a matrix. -/
def euclid (A : Matrix m n ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

lemma euclid_apply (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    euclid A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := rfl

lemma continuous_euclid :
    Continuous (euclid : Matrix m n ℂ → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m)) :=
  ((LinearMap.toContinuousLinearMap (𝕜 := ℂ)).toLinearMap.comp
    (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).toLinearMap).continuous_of_finiteDimensional

lemma euclid_mul [DecidableEq m] {k : Type} [Fintype k] (A : Matrix k m ℂ) (B : Matrix m n ℂ)
    (v : EuclideanSpace ℂ n) :
    euclid (A * B) v = euclid A (euclid B v) := by
  simp [euclid_apply]

lemma euclid_one (v : EuclideanSpace ℂ n) : euclid (1 : Matrix n n ℂ) v = v := by
  simp [euclid_apply]

lemma inner_euclid_left [DecidableEq m] (A : Matrix m n ℂ) (v : EuclideanSpace ℂ n)
    (w : EuclideanSpace ℂ m) :
    ⟪euclid A v, w⟫_ℂ = ⟪v, euclid Aᴴ w⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, euclid_apply]
  rw [star_mulVec, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

/-- Isometric matrices give isometric maps. -/
lemma norm_euclid [DecidableEq m] {A : Matrix m n ℂ} (hA : Aᴴ * A = 1) (v : EuclideanSpace ℂ n) :
    ‖euclid A v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_euclid_left, ← euclid_mul, hA, euclid_one, inner_self_eq_norm_sq]

lemma isSelfAdjoint_euclid {A : Matrix n n ℂ} (hA : A.IsHermitian) : IsSelfAdjoint (euclid A) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun v w => by
    have h := inner_euclid_left A v w
    rwa [hA.eq] at h

variable (n) in
/-- The conjugation of the coordinates, if the flag is set. -/
def conjVec (b : Bool) : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (cjVec b v.ofLp)
      map_add' := fun v w => by cases b <;> simp [cjVec]
      map_smul' := fun r v => by cases b <;> simp [cjVec] }

omit [DecidableEq n] in
lemma conjVec_apply (b : Bool) (v : EuclideanSpace ℂ n) :
    conjVec n b v = WithLp.toLp 2 (cjVec b v.ofLp) := rfl

variable {τ : EquivariantTwist} (M : TwistFrame τ n) {s : τ.space → Matrix n n ℂ} (hs : M.IsSign s)

/-- The action of a lift on the coordinates. -/
def frameOp (e : τ.extension.carrier) (x : τ.space) : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n :=
  ((euclid (M.U e x)).restrictScalars ℝ).comp (conjVec n (τ.antiFlag e))

lemma frameOp_apply (e : τ.extension.carrier) (x : τ.space) (v : EuclideanSpace ℂ n) :
    frameOp M e x v = WithLp.toLp 2 (M.U e x *ᵥ cjVec (τ.antiFlag e) v.ofLp) := rfl

lemma continuous_frameOp (e : τ.extension.carrier) : Continuous (frameOp M e) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n) ℝ
    ℝ).continuous.comp (continuous_euclid.comp (M.U e).continuous)).clm_comp continuous_const

variable {M} in
/-- An odd field has the parity `c`. -/
lemma frameOp_euclid {a : τ.space → Matrix n n ℂ} (ha : M.IsOdd a) (e : τ.extension.carrier)
    (x : τ.space) (v : EuclideanSpace ℂ n) : frameOp M e x (euclid (a x) v) =
      ((τ.parity e : ℤ) : ℂ) • euclid (a (τ.liftAct e x)) (frameOp M e x v) := by
  simp only [frameOp_apply, euclid_apply]
  rw [← FreeFermion.cj_mulVec, mulVec_mulVec, ha.2, smul_mulVec, mulVec_mulVec]
  rfl

/-- The Hilbert bundle of a frame with a field of involutions. -/
def frameBundle : TwistedHilbertBundle τ where
  fiber := EuclideanSpace ℂ n
  op e := ⟨frameOp M e, continuous_frameOp M e⟩
  op_mul e e' x v := by
    show frameOp M (e * e') x v = frameOp M e (τ.liftAct e' x) (frameOp M e' x v)
    simp only [frameOp_apply]
    rw [← FreeFermion.cj_mulVec, mulVec_mulVec, M.mul, τ.antiFlag_mul]
    congr 2
    cases τ.antiFlag e <;> cases τ.antiFlag e' <;> simp [cjVec]
  op_inl z x v := by
    show frameOp M _ x v = _
    rw [frameOp_apply, M.inl, τ.antiFlag_inl, smul_mulVec, one_mulVec]
    rfl
  op_lift k x v := by
    show frameOp M _ x v = _
    rw [frameOp_apply, M.lift, τ.antiFlag_lift, smul_mulVec, one_mulVec]
    rfl
  inner_op e x v w := by
    have h : ⟪frameOp M e x v, frameOp M e x w⟫_ℂ =
        ⟪conjVec n (τ.antiFlag e) v, conjVec n (τ.antiFlag e) w⟫_ℂ := by
      refine (inner_euclid_left _ _ _).trans (congrArg (inner ℂ _) ?_)
      show euclid _ (euclid _ _) = _
      rw [← euclid_mul, M.unitary, euclid_one]
      rfl
    refine h.trans ?_
    rw [τ.signConj_apply]
    cases τ.antiFlag e
    · rfl
    · simp only [EuclideanSpace.inner_eq_star_dotProduct, conjVec_apply, cjVec, cond_true]
      rw [star_dotProduct_star, dotProduct_comm]
      rfl
  grading := ⟨fun x => euclid (s x), continuous_euclid.comp hs.odd.1⟩
  isSelfAdjoint_grading x := isSelfAdjoint_euclid (hs.herm x)
  grading_grading x v := by
    show euclid (s x) (euclid (s x) v) = v
    rw [← euclid_mul, hs.sq, euclid_one]
  op_grading := frameOp_euclid hs.odd

variable {M} {a : τ.space → Matrix n n ℂ} (ha : M.IsSign a)

/-- The second gradation given by a second field of involutions. -/
def frameGradation : (frameBundle M hs).SecondGradation where
  toFun := ⟨fun x => euclid (a x), continuous_euclid.comp ha.odd.1⟩
  isField := ⟨fun x => isSelfAdjoint_euclid (ha.herm x), frameOp_euclid ha.odd⟩
  mul_self x := ContinuousLinearMap.ext fun (v : EuclideanSpace ℂ n) => by
    show euclid (a x) (euclid (a x) v) = v
    rw [← euclid_mul, ha.sq, euclid_one]

instance : FiniteDimensional ℂ (frameBundle M hs).fiber :=
  inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ n))

/-- Operators on the fibre are compact. -/
lemma isCompactOperator_frameBundle (A : (frameBundle M hs).fiber →L[ℂ] (frameBundle M hs).fiber) :
    IsCompactOperator A := by
  have := FiniteDimensional.proper ℂ (frameBundle M hs).fiber
  exact isCompactOperator_of_locallyCompactSpace_dom _

/-- The class of two fields of involutions on a frame. -/
def frameClass : FredholmK τ :=
  (frameGradation hs ha).cls fun _ => isCompactOperator_frameBundle hs _

end FurtherNotions

end
