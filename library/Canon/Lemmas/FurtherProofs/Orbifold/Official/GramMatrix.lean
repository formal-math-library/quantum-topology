/-
Frames which are orthonormal for given Gram matrices in coordinates.
-/
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Piece

/-!
# Gram matrices of frames in coordinates

A metric on a manifold is known from its Gram matrices in coordinates.  Maps which keep the Gram
matrices and the orientation in coordinates are isometries.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.HasGram T θ r G`: the Gram matrix at the point with the
  coordinates `r`.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.HasGram.exists_matrix`: maps.
* `FurtherProofs.InstantonKnot.MetricFrame.HasGram.exists_turn`: isometries.
* `FurtherProofs.InstantonKnot.MetricFrame.HasGram.cylinder`: cylinders.
* `FurtherProofs.Orbifold.Official.hasGram`: bifolds.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold InstantonWeb
open InstantonWeb.CylinderModel (blockOne_mul blockOne_transpose det_blockOne)
open FurtherProofs.InstantonKnot.Official (exists_frame_eq_sum exists_root root)

noncomputable section

namespace FurtherProofs

namespace InstantonKnot.MetricFrame

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M n}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T' : MetricFrame I' N n}

/-- In the coordinates `θ` the metric has the Gram matrix `G` at `r`: the rows of the matrix `Q` are
the coordinates of the frame, and they are an oriented orthonormal basis for `G`. -/
def HasGram (T : MetricFrame I M n) (θ : Coord n → M) (r : Coord n)
    (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q * G * Qᵀ = 1 ∧ 0 < Q.det ∧
    ∀ a, (T.frame a (θ r) : E) = mfderiv 𝓘(ℝ, Coord n) I θ r (WithLp.toLp 2 (Q a))

/-- The Gram matrix does not change with rotations of the frame. -/
theorem HasGram.of_turn {T₁ : MetricFrame I M n} {θ : Coord n → M} {r : Coord n}
    {G R : Matrix (Fin n) (Fin n) ℝ} (h : T.HasGram θ r G)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (he : ∀ a, (T₁.frame a (θ r) : E) = ∑ b, R a b • (T.frame b (θ r) : E)) :
    T₁.HasGram θ r G := by
  obtain ⟨Q, hQ, hQd, h1⟩ := h
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hR
  refine ⟨R * Q, ?_, ?_, fun a => ?_⟩
  · have h2 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hR.1
    calc R * Q * G * (R * Q)ᵀ = R * (Q * G * Qᵀ) * Rᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ, mul_one]; exact h2
  · rw [Matrix.det_mul, hR.2, one_mul]
    exact hQd
  · let D : Coord n →L[ℝ] E := mfderiv 𝓘(ℝ, Coord n) I θ r
    have h2 : (WithLp.toLp 2 ((R * Q) a) : Coord n) =
        ∑ b, R a b • (WithLp.toLp 2 (Q b) : Coord n) := by
      ext μ
      simp [Matrix.mul_apply]
    refine (he a).trans (Eq.trans ?_ (congrArg D h2).symm)
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ =>
      (congrArg (R a b • ·) (h1 b)).trans (map_smul D (R a b) _).symm

/-- **The matrix between the frames** of a map which is `ψ` in coordinates.  If `ψ` keeps the
orientation, its determinant is positive, and if `ψ` keeps the Gram matrices, it is orthogonal. -/
theorem HasGram.exists_matrix {θ : Coord n → M} {θ' : Coord n → N} {r : Coord n}
    {ψ : Coord n → Coord n} {G G' : Matrix (Fin n) (Fin n) ℝ} (h' : T'.HasGram θ' r G')
    (h : T.HasGram θ (ψ r) G) {f : N → M} (hf : MDifferentiableAt I' I f (θ' r))
    (hθ' : MDifferentiableAt 𝓘(ℝ, Coord n) I' θ' r) (hψ : DifferentiableAt ℝ ψ r)
    (hθ : MDifferentiableAt 𝓘(ℝ, Coord n) I θ (ψ r)) (he : f ∘ θ' =ᶠ[𝓝 r] θ ∘ ψ) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, (0 < (jacobian ψ r).det → 0 < R.det) ∧
      ((jacobian ψ r)ᵀ * G * jacobian ψ r = G' → R * Rᵀ = 1) ∧ ∀ a,
        mfderiv I' I f (θ' r) (T'.frame a (θ' r)) = ∑ b, R a b • T.frame b (f (θ' r)) := by
  obtain ⟨Q, hQ, hQd, h1⟩ := h
  obtain ⟨Q', hQ', hQd', h2⟩ := h'
  set J := jacobian ψ r
  have hQu : IsUnit Q.det := hQd.ne'.isUnit
  have hQG : Q⁻¹ * Q⁻¹ᵀ = G := by
    have h3 : Q⁻¹ = G * Qᵀ := Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc, hQ])
    conv_lhs => rw [h3, Matrix.mul_assoc, ← h3, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ hQu]
    simp
  obtain ⟨R, hRJ⟩ : ∃ R, R = Q' * Jᵀ * Q⁻¹ := ⟨_, rfl⟩
  have hRQ : Q' * Jᵀ = R * Q := by rw [hRJ, Matrix.nonsing_inv_mul_cancel_right _ _ hQu]
  have hRd (hd : 0 < J.det) : 0 < R.det := by
    rw [hRJ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv]
    exact mul_pos (mul_pos hQd' hd) (Ring.inverse_eq_inv Q.det ▸ inv_pos.2 hQd)
  refine ⟨R, hRd, fun hG => ?_, fun a => ?_⟩
  · calc R * Rᵀ = Q' * (Jᵀ * (Q⁻¹ * Q⁻¹ᵀ) * J) * Q'ᵀ := by
          simp only [hRJ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hQG, hG, hQ']
  let D : Coord n →L[ℝ] E := mfderiv 𝓘(ℝ, Coord n) I θ (ψ r)
  have h3 : fderiv ℝ ψ r (WithLp.toLp 2 (Q' a)) =
      ∑ b, R a b • (WithLp.toLp 2 (Q b) : Coord n) := by
    have h4 : fderiv ℝ ψ r (WithLp.toLp 2 (Q' a)) = WithLp.toLp 2 ((Q' * Jᵀ) a) := by
      ext μ
      rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (WithLp.toLp 2 (Q' a))]
      simp [map_sum, J, jacobian, Matrix.mul_apply]
    rw [h4, hRQ]
    ext μ
    simp [Matrix.mul_apply]
  have h4 (b : Fin n) : (T.frame b (f (θ' r)) : E) = D (WithLp.toLp 2 (Q b)) :=
    (congrArg (fun y => (T.frame b y : E)) he.self_of_nhds).trans (h1 b)
  have h5 := mfderiv_comp r hf hθ'
  rw [he.mfderiv_eq, mfderiv_comp r hθ hψ.mdifferentiableAt, mfderiv_eq_fderiv] at h5
  have h6 : (mfderiv I' I f (θ' r) (T'.frame a (θ' r)) : E) =
      D (fderiv ℝ ψ r (WithLp.toLp 2 (Q' a))) :=
    (congrArg (mfderiv I' I f (θ' r)) (h2 a)).trans
      (congrArg (fun L : Coord n →L[ℝ] E => L (WithLp.toLp 2 (Q' a))) h5).symm
  refine h6.trans ?_
  rw [h3, map_sum]
  exact Finset.sum_congr rfl fun b _ => (map_smul _ _ _).trans (congrArg (R a b • ·) (h4 b).symm)

/-- **A map which keeps the Gram matrices** and the orientation carries the frames to each other up
to rotations. -/
theorem HasGram.exists_turn {θ : Coord n → M} {θ' : Coord n → N} {r : Coord n}
    {ψ : Coord n → Coord n} {G G' : Matrix (Fin n) (Fin n) ℝ} (h' : T'.HasGram θ' r G')
    (h : T.HasGram θ (ψ r) G) (hG : (jacobian ψ r)ᵀ * G * jacobian ψ r = G')
    (hd : 0 < (jacobian ψ r).det) {f : N → M} (hf : MDifferentiableAt I' I f (θ' r))
    (hθ' : MDifferentiableAt 𝓘(ℝ, Coord n) I' θ' r) (hψ : DifferentiableAt ℝ ψ r)
    (hθ : MDifferentiableAt 𝓘(ℝ, Coord n) I θ (ψ r)) (he : f ∘ θ' =ᶠ[𝓝 r] θ ∘ ψ) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ a,
      mfderiv I' I f (θ' r) (T'.frame a (θ' r)) = ∑ b, R a b • T.frame b (f (θ' r)) := by
  obtain ⟨R, hRd, hR, hf⟩ := h'.exists_matrix h hf hθ' hψ hθ he
  have h1 := congrArg Matrix.det (hR hG)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  exact ⟨R, Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 (hR hG), by nlinarith [hRd hd]⟩, hf⟩

/-- **The Gram matrices of a cylinder.** -/
theorem HasGram.cylinder {T : MetricFrame I M 3} {θ : Coord 3 → M} {x : Coord 3}
    {G : Matrix (Fin 3) (Fin 3) ℝ} (h : T.HasGram θ x G) (t : ℝ)
    (hθ : MDifferentiableAt 𝓘(ℝ, Coord 3) I θ x) :
    T.cylinder.HasGram (fun z => (z 0, θ (spacePart z))) (timeCons t x) (productGram G) := by
  obtain ⟨Q, hQ, hQd, h1⟩ := h
  let τ : Coord 4 →L[ℝ] ℝ × Coord 3 := Orbifold.Official.timeEquiv.symm
  let D : Coord 3 →L[ℝ] E := mfderiv 𝓘(ℝ, Coord 3) I θ x
  have h2 : HasMFDerivAt 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I) (fun z => (z 0, θ (spacePart z)))
      (timeCons t x) (((ContinuousLinearMap.fst ℝ ℝ (Coord 3)).comp τ).prod
        (D.comp ((ContinuousLinearMap.snd ℝ ℝ (Coord 3)).comp τ))) :=
    ((ContinuousLinearMap.fst ℝ ℝ (Coord 3)).comp τ).hasFDerivAt.hasMFDerivAt.prodMk
      (HasMFDerivAt.comp (timeCons t x) (I' := 𝓘(ℝ, Coord 3)) hθ.hasMFDerivAt
        ((ContinuousLinearMap.snd ℝ ℝ (Coord 3)).comp τ).hasFDerivAt.hasMFDerivAt)
  refine ⟨productGram Q, ?_, (det_blockOne Q).symm ▸ hQd, fun a => ?_⟩
  · have h3 : productGram Q * productGram G * (productGram Q)ᵀ = productGram (Q * G * Qᵀ) :=
      (congrArg₂ (· * ·) (blockOne_mul Q G) (blockOne_transpose Q)).trans (blockOne_mul _ _)
    rw [h3, hQ]
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [productGram, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  · refine Eq.trans ?_ (congrArg (fun L : Coord 4 →L[ℝ] ℝ × E =>
      L (WithLp.toLp 2 (productGram Q a))) h2.mfderiv).symm
    refine Fin.cases ?_ (fun a => ?_) a
    · exact Prod.ext rfl (map_zero D).symm
    · exact Prod.ext rfl (h1 a)

end InstantonKnot.MetricFrame

namespace Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- **The Gram matrices of a bifold** are those of its metric. -/
theorem hasGram {i : charts A} {x : Coord n} (hx : x ∈ A.domain i) :
    (metricFrame g ho hA).cover.HasGram (Over.mk i) x (g.gram i x) := by
  have h1 : (overFrame g hA).HasGram (Over.mk i) x (g.gram i x) := by
    obtain ⟨R, hR, h2⟩ := exists_frame_eq_sum (I := 𝓘(ℝ, Coord n)) (overMetric g)
      (isOriented_overAtlas A) (fun i => hA i.1) (i := i) hx
    obtain ⟨P, hP', hP, hPG⟩ : ∃ P, P = root (overMetric g) i x ∧ P.PosDef ∧
        P * P = (g.gram i x)⁻¹ := ⟨_, rfl, (exists_root (overMetric g) i).choose_spec.2 x hx⟩
    have hPu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit
    have hGu : IsUnit (g.gram i x).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (g.posDef_gram i x hx).isUnit
    have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
    have h3 : P * g.gram i x * P = 1 := by
      have h4 : P * (P * g.gram i x) = 1 := by
        rw [← Matrix.mul_assoc, hPG]
        exact Matrix.nonsing_inv_mul _ hGu
      rw [← Matrix.inv_eq_right_inv h4, Matrix.nonsing_inv_mul _ hPu]
    rw [Matrix.mem_specialOrthogonalGroup_iff] at hR
    refine ⟨R * P, ?_, ?_, fun a => ?_⟩
    · calc R * P * g.gram i x * (R * P)ᵀ = R * (P * g.gram i x * P) * Rᵀ := by
            simp only [Matrix.transpose_mul, hPt, Matrix.mul_assoc]
        _ = 1 := by rw [h3, mul_one]; exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hR.1
    · rw [Matrix.det_mul, hR.2, one_mul]
      exact hP.det_pos
    · let D : Coord n →L[ℝ] Coord n := mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (Over.mk i) x
      have h4 : (WithLp.toLp 2 ((R * P) a) : Coord n) =
          ∑ b, R a b • InstantonKnot.Official.column (overMetric g) i b x := by
        ext μ
        simp only [Matrix.mul_apply, InstantonKnot.Official.column, ← hP',
          WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun b _ => congrArg (R a b * ·) (congrFun (congrFun hPt μ) b)
      refine (h2 a).trans (Eq.trans ?_ (congrArg D h4).symm)
      rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => (map_smul D (R a b) _).symm
  exact h1.of_turn (InvariantMetric.spin_mem (isIsometry_move g ho hA) _ _) fun a => rfl

end Orbifold.Official

end FurtherProofs
