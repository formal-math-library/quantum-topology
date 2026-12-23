/-
The matrix of a map between framed manifolds at a point.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Matrices of maps between framed manifolds

A map between framed manifolds which is a diffeomorphism near a point has a matrix there.

## Main definitions

* `FurtherProofs.PropertyP.HasFrameMatrixAt e e' F P x`: the map `F` is a diffeomorphism near `x`
  with the matrix `P` at `x`.

## Main results

* `FurtherProofs.PropertyP.HasFrameMatrixAt.comp`,
  `FurtherProofs.PropertyP.HasFrameMatrixAt.of_comp`: the matrices of products.
* `FurtherProofs.PropertyP.hasFrameMatrixAt_time`: changes of the time of a cylinder.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Matrix

variable {ι E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  {e₁ : ι → (x : M₁) → TangentSpace I₁ x} {e₂ : ι → (x : M₂) → TangentSpace I₂ x}
  {e₃ : ι → (x : M₃) → TangentSpace I₃ x}

/-- Near the point `x` the map `F` is a diffeomorphism, and its matrix at `x` is `P`. -/
structure HasFrameMatrixAt (e₁ : ι → (x : M₁) → TangentSpace I₁ x)
    (e₂ : ι → (x : M₂) → TangentSpace I₂ x) (F : M₁ → M₂) (P : Matrix ι ι ℝ) (x : M₁) : Prop where
  isLocalDiffeomorphAt : IsLocalDiffeomorphAt I₁ I₂ ∞ F x
  mfderiv_eq (i : ι) : mfderiv I₁ I₂ F x (e₁ i x) = ∑ j, P i j • e₂ j (F x)

namespace HasFrameMatrixAt

variable {F F' : M₁ → M₂} {G : M₂ → M₃} {P Q : Matrix ι ι ℝ} {x : M₁}

omit [DecidableEq ι] in
theorem comp (hG : HasFrameMatrixAt e₂ e₃ G Q (F x)) (hF : HasFrameMatrixAt e₁ e₂ F P x) :
    HasFrameMatrixAt e₁ e₃ (G ∘ F) (P * Q) x where
  isLocalDiffeomorphAt := hF.isLocalDiffeomorphAt.comp _ _ hG.isLocalDiffeomorphAt
  mfderiv_eq i := by
    refine (mfderiv_comp_apply x (hG.isLocalDiffeomorphAt.mdifferentiableAt (by simp))
      (hF.isLocalDiffeomorphAt.mdifferentiableAt (by simp)) _).trans ?_
    rw [hF.mfderiv_eq, map_sum]
    simp only [map_smul, hG.mfderiv_eq]
    exact sum_smul_sum_smul P Q (fun k => e₃ k (G (F x))) i

/-- Cancellation on the right. -/
theorem of_comp (hF : HasFrameMatrixAt e₁ e₂ F P x) (hP : IsUnit P.det)
    (h : HasFrameMatrixAt e₁ e₃ (G ∘ F) Q x) : HasFrameMatrixAt e₂ e₃ G (P⁻¹ * Q) (F x) where
  isLocalDiffeomorphAt :=
    isLocalDiffeomorphAt_of_comp_right hF.isLocalDiffeomorphAt h.isLocalDiffeomorphAt
  mfderiv_eq i := by
    have h1 := isLocalDiffeomorphAt_of_comp_right hF.isLocalDiffeomorphAt h.isLocalDiffeomorphAt
    have h2 : ∀ k, ∑ j, P k j • (mfderiv I₂ I₃ G (F x) (e₂ j (F x)) : E₃) =
        ∑ j, Q k j • (e₃ j (G (F x)) : E₃) := fun k => by
      refine Eq.trans ?_ (((mfderiv_comp_apply x (h1.mdifferentiableAt (by simp))
        (hF.isLocalDiffeomorphAt.mdifferentiableAt (by simp)) _).symm.trans (h.mfderiv_eq k)))
      rw [hF.mfderiv_eq, map_sum]
      simp only [map_smul]
    have h3 := sum_smul_sum_smul P⁻¹ P
      (fun j => (mfderiv I₂ I₃ G (F x) (e₂ j (F x)) : E₃)) i
    rw [Matrix.nonsing_inv_mul P hP] at h3
    simp only [h2, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h3
    exact h3.symm.trans (sum_smul_sum_smul P⁻¹ Q (fun j => (e₃ j (G (F x)) : E₃)) i)

omit [DecidableEq ι] in
theorem congr (hF : HasFrameMatrixAt e₁ e₂ F P x) (h : F' =ᶠ[𝓝 x] F) :
    HasFrameMatrixAt e₁ e₂ F' P x where
  isLocalDiffeomorphAt := isLocalDiffeomorphAt_congr_of_eventuallyEq hF.isLocalDiffeomorphAt h.symm
  mfderiv_eq i := by
    have h1 : (mfderiv I₁ I₂ F' x (e₁ i x) : E₂) = mfderiv I₁ I₂ F x (e₁ i x) :=
      DFunLike.congr_fun h.mfderiv_eq _
    refine h1.trans ((hF.mfderiv_eq i).trans ?_)
    rw [h.eq_of_nhds]

/-- The matrix of a map which is given in the coordinates `j`. -/
theorem of_eventuallyEq {j : M₁ → M₂} {F₁ : M₁ → M₃} (hj : HasFrameMatrixAt e₁ e₂ j 1 x)
    (hF : HasFrameMatrixAt e₁ e₃ F₁ P x) (h : G ∘ j =ᶠ[𝓝 x] F₁) :
    HasFrameMatrixAt e₂ e₃ G P (j x) := by
  simpa using hj.of_comp (by simp) (hF.congr h)

end HasFrameMatrixAt

end Matrix

section Cylinder

variable {E H M E' H' N N' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
  [ChartedSpace H' N] [TopologicalSpace N'] [ChartedSpace H' N']
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {f' : Fin 3 → (y : N') → TangentSpace J y}

/-- The coordinates of a product. -/
theorem IsProductPart.hasFrameMatrixAt {G : Type*} [Group G] [MulAction G N] [MulAction G M]
    {S : Set ℝ} {τ : M → ℝ} {A : N → Matrix (Fin 4) (Fin 4) ℝ}
    {j : OpenPartialHomeomorph (ℝ × N) M} (h : IsProductPart G f e S τ A j) {p : ℝ × N}
    (hp : p.1 ∈ S) : HasFrameMatrixAt (cylinderFrame f) e j (A p.2) p where
  isLocalDiffeomorphAt := isLocalDiffeomorphAt_of_symm_contMDiffOn j h.contMDiffOn
    h.contMDiffOn_symm (h.mem_source hp)
  mfderiv_eq i := h.mfderiv_eq p i hp

/-- **The time of a cylinder is changed**, and the slices are mapped to other ones. -/
theorem hasFrameMatrixAt_time {θ : ℝ → ℝ} {π : N' → N} {p : ℝ × N'}
    (hθ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ θ p.1) (hπ : IsLocalDiffeomorphAt J J ∞ π p.2)
    (hπf : ∀ i, mfderiv J J π p.2 (f' i p.2) = f i (π p.2)) :
    HasFrameMatrixAt (cylinderFrame f') (cylinderFrame f) (fun q : ℝ × N' => (θ q.1, π q.2))
      (Matrix.diagonal (Fin.cons (deriv θ p.1) fun _ => 1)) p := by
  refine ⟨IsLocalDiffeomorphAt.prodMap hθ hπ, fun i => ?_⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ p.1
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv θ p.1)) :=
    (mdifferentiableAt_iff_differentiableAt.1
      (hθ.mdifferentiableAt (by simp))).hasDerivAt.hasFDerivAt.hasMFDerivAt
  have h2 := h1.prodMap (hπ.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h1.mfderiv] at h2
  refine (DFunLike.congr_fun h2.mfderiv _).trans ?_
  have h3 : ∑ j, Matrix.diagonal (Fin.cons (deriv θ p.1) fun _ => 1 : Fin 4 → ℝ) i j •
      (cylinderFrame f j (θ p.1, π p.2) : ℝ × E') =
        (Fin.cons (deriv θ p.1) fun _ => 1 : Fin 4 → ℝ) i • cylinderFrame f i (θ p.1, π p.2) := by
    simp [Matrix.diagonal_apply]
  refine Eq.trans ?_ h3.symm
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Prod.ext (mul_comm _ _) ((map_zero (mfderiv J J π p.2)).trans (smul_zero _).symm)
  · exact Prod.ext ((zero_mul _).trans (mul_zero _).symm) ((hπf i).trans (one_smul ℝ _).symm)

/-- A positive change of the time has a positive definite matrix in each frame. -/
theorem posDef_turn {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {d : ℝ} (hd : 0 < d) :
    (A⁻¹ * (Matrix.diagonal (Fin.cons d fun _ => 1) * A)).PosDef := by
  have h1 : Aᵀ * A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1
  rw [Matrix.inv_eq_left_inv h1, ← mul_assoc, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.PosDef.conjTranspose_mul_mul_same (Matrix.PosDef.diagonal fun i => ?_)
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 ?_))
  · exact Fin.cases hd (fun _ => one_pos) i
  · rw [(Matrix.mem_specialOrthogonalGroup_iff.1 hA).2]
    exact isUnit_one

end Cylinder

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {L X : Piece G q}

theorem hasFrameMatrixAt_of_identification {j : OpenPartialHomeomorph L X}
    (hj : IsFrameIdentification L.frame X.frame j) {x : L} (hx : x ∈ j.source) :
    HasFrameMatrixAt L.frame X.frame j 1 x where
  isLocalDiffeomorphAt :=
    isLocalDiffeomorphAt_of_symm_contMDiffOn j hj.contMDiffOn hj.contMDiffOn_symm hx
  mfderiv_eq i := (hj.mfderiv_eq x hx i).trans (by simp [Matrix.one_apply])

theorem IsEmbedding.hasFrameMatrixAt {j : L → X} (hj : IsEmbedding j) (x : L) :
    HasFrameMatrixAt L.frame X.frame j 1 x :=
  ⟨hj.isLocalDiffeomorph x, fun i => (hj.mfderiv_frame i x).trans (by simp [Matrix.one_apply])⟩

end Piece

end FurtherProofs.PropertyP
