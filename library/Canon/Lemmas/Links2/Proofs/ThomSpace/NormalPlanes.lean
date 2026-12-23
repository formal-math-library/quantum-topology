import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Stable
import Canon.CobordismProgram.ThomZoom.Proofs.ThomPlanes
import Mathlib.LinearAlgebra.Trace

/-!
# The Thom space of the normal planes is a Thom space

The proofs form the Thom space of the normal planes of a family of planes in a Euclidean space `E`,
with the Euclidean length of vectors. The official Thom space belongs to a family of projections of
`ι → ℝ` and uses the maximum norm. For an orthonormal basis of `E` the two are homeomorphic: write
the projections onto the normal planes as matrices and rescale the vectors on each ray.

## Main definitions

* `Published2.Links.ThomSpace.rescale`: a linear isomorphism, rescaled to keep the norms.
* `Published2.Links.ThomSpace.normalMatrix`: the projections onto the normal planes, as matrices.

## Main results

* `Published2.Links.ThomSpace.thomPlanesHomeomorph`: the two Thom spaces are homeomorphic.
* `Published2.Links.ThomSpace.normalMatrix_mem`: the matrices lie in the official Grassmannian.
-/

noncomputable section

open CobordismProgram.Submanifolds Matrix

namespace Published2.Links.ThomSpace

section Rescale

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A linear isomorphism of normed spaces, rescaled on each ray so that it keeps the norm. -/
def rescaleFun (b : V ≃L[ℝ] W) (v : V) : W :=
  (‖v‖ / ‖b v‖) • b v

/-- The rescaled isomorphism keeps the norm. -/
theorem norm_rescaleFun (b : V ≃L[ℝ] W) (v : V) : ‖rescaleFun b v‖ = ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [rescaleFun]
  · have h : ‖b v‖ ≠ 0 := by simpa using hv
    rw [rescaleFun, norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ h]

/-- The rescaled inverse is the inverse. -/
theorem rescaleFun_symm_rescaleFun (b : V ≃L[ℝ] W) (v : V) :
    rescaleFun b.symm (rescaleFun b v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [rescaleFun]
  · have h : ‖b v‖ ≠ 0 := by simpa using hv
    have h' : ‖v‖ ≠ 0 := by simpa using hv
    rw [rescaleFun, norm_rescaleFun, rescaleFun, map_smul, b.symm_apply_apply, norm_smul,
      Real.norm_of_nonneg (by positivity), smul_smul]
    convert one_smul ℝ v using 2
    field_simp

/-- The rescaled isomorphism is continuous. -/
theorem continuous_rescaleFun (b : V ≃L[ℝ] W) : Continuous (rescaleFun b) := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, show rescaleFun b 0 = 0 by simp [rescaleFun],
      tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_rescaleFun]
    exact tendsto_norm_zero
  · have h : ‖b v‖ ≠ 0 := by simpa using hv
    exact (continuous_norm.continuousAt.div b.continuous.norm.continuousAt h).smul
      b.continuous.continuousAt

/-- A linear isomorphism of normed spaces, rescaled on each ray so that it keeps the norm, is a
homeomorphism. -/
def rescale (b : V ≃L[ℝ] W) : V ≃ₜ W where
  toFun := rescaleFun b
  invFun := rescaleFun b.symm
  left_inv := rescaleFun_symm_rescaleFun b
  right_inv := rescaleFun_symm_rescaleFun b.symm
  continuous_toFun := continuous_rescaleFun b
  continuous_invFun := continuous_rescaleFun b.symm

end Rescale

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {D : FieldKind E} (L : C(PlaneValue D d, RealGrassmannian d E))
  {ι : Type} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

/-- The orthogonal projection onto the normal plane, as a matrix. -/
def normalMatrix (y : PlaneValue D d) : Matrix ι ι ℝ :=
  LinearMap.toMatrixOrthonormal b (1 - (L y).1 : E →L[ℝ] E).toLinearMap

/-- The coordinates of a vector. -/
def coordinates : E ≃L[ℝ] (ι → ℝ) :=
  b.repr.toContinuousLinearEquiv.trans (EuclideanSpace.equiv ι ℝ)

/-- The matrix fixes the coordinates of the normal vectors. -/
theorem normalMatrix_mulVec {y : PlaneValue D d} {v : E} :
    normalMatrix L b y *ᵥ coordinates b v = coordinates b v ↔ (L y).1 v = 0 := by
  have h : normalMatrix L b y *ᵥ coordinates b v = coordinates b (v - (L y).1 v) :=
    LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis _ v
  rw [h, (coordinates b).injective.eq_iff, sub_eq_self]

/-- The projections onto the normal planes are points of the official Grassmannian of planes of the
complementary dimension. -/
theorem normalMatrix_mem (y : PlaneValue D d) :
    normalMatrix L b y ∈ grassmannian ι (Fintype.card ι - d : ℤ) := by
  have hP : IsStarProjection (1 - (L y).1 : E →L[ℝ] E).toLinearMap :=
    LinearMap.isStarProjection_toContinuousLinearMap_iff.1 (L y).2.1.one_sub
  have hM : IsStarProjection (normalMatrix L b y) := hP.map (LinearMap.toMatrixOrthonormal b)
  refine ⟨(conjTranspose_eq_transpose_of_trivial _).symm.trans hM.isSelfAdjoint.star_eq,
    hM.isIdempotentElem, ?_⟩
  have h₁ : (normalMatrix L b y).trace =
      LinearMap.trace ℝ E (1 - (L y).1 : E →L[ℝ] E).toLinearMap :=
    (LinearMap.trace_eq_matrix_trace ℝ b.toBasis _).symm
  have h₂ : LinearMap.trace ℝ E (L y).1.toLinearMap = d := by
    rw [(LinearMap.IsIdempotentElem.isProj_range _
      (LinearMap.isStarProjection_toContinuousLinearMap_iff.1 (L y).2.1).isIdempotentElem).trace]
    exact congrArg Nat.cast (L y).2.2
  rw [h₁, ContinuousLinearMap.toLinearMap_sub, map_sub, h₂]
  have h₃ : LinearMap.trace ℝ E (1 : E →L[ℝ] E).toLinearMap = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis b.toBasis]
    exact LinearMap.trace_one ℝ E
  rw [h₃]
  push_cast
  rfl

/-- A vector of the disc bundle of the normal planes, with its coordinates. -/
def discHomeomorph : NormalDisc L ≃ₜ _root_.ThomSpace.disc (normalMatrix L b) :=
  ((Homeomorph.refl _).prodCongr (rescale (coordinates b))).subtype fun q => by
    have h : normalMatrix L b q.1 *ᵥ rescaleFun (coordinates b) q.2 =
        rescaleFun (coordinates b) q.2 ↔ (L q.1).1 q.2 = 0 := by
      rcases eq_or_ne q.2 0 with h0 | h0
      · simp [h0, rescaleFun]
      · have hc : ‖q.2‖ / ‖coordinates b q.2‖ ≠ 0 :=
          div_ne_zero (by simpa using h0) (by simpa using h0)
        rw [rescaleFun, ← map_smul, normalMatrix_mulVec, map_smul, smul_eq_zero_iff_right hc]
    exact and_congr h.symm (by
      show _ ↔ ‖rescaleFun (coordinates b) q.2‖ ≤ 1
      rw [norm_rescaleFun])

/-- **The Thom space of the normal planes, as the proofs use it, is the official Thom space** of the
projections onto these planes. -/
def thomPlanesHomeomorph : ThomPlanes L ≃ₜ _root_.ThomSpace (normalMatrix L b) where
  toFun := Quot.map (Sum.map (discHomeomorph L b) id) <| by
    rintro _ _ ⟨q, rfl, rfl, hq⟩
    exact ⟨_, rfl, rfl, (norm_rescaleFun _ _).trans hq⟩
  invFun := Quot.map (Sum.map (discHomeomorph L b).symm id) <| by
    rintro _ _ ⟨q, rfl, rfl, hq⟩
    exact ⟨_, rfl, rfl, (norm_rescaleFun _ _).trans hq⟩
  left_inv := Quot.ind <| by
    rintro (q | _)
    · exact congrArg (fun x => Quot.mk _ (Sum.inl x)) ((discHomeomorph L b).symm_apply_apply q)
    · rfl
  right_inv := Quot.ind <| by
    rintro (q | _)
    · exact congrArg (fun x => Quot.mk _ (Sum.inl x)) ((discHomeomorph L b).apply_symm_apply q)
    · rfl
  continuous_toFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    (discHomeomorph L b).continuous.sumMap continuous_id
  continuous_invFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    (discHomeomorph L b).symm.continuous.sumMap continuous_id

/-- The homeomorphism keeps the base point. -/
theorem thomPlanesHomeomorph_base :
    thomPlanesHomeomorph L b (thomBase L) = Quot.mk _ (.inr ()) := rfl

/-- The homeomorphism keeps the planes and rescales the coordinates of the vectors. -/
theorem thomPlanesHomeomorph_mk (q : NormalDisc L) :
    thomPlanesHomeomorph L b (thomMk L q) = Quot.mk _ (.inl (discHomeomorph L b q)) := rfl

end Published2.Links.ThomSpace
