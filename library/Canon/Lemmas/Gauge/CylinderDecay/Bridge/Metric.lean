/-
The matrix of a Riemannian metric in a coordinate system of a three-manifold.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Frame
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The metric in coordinates

In a coordinate system with frame `e i` a Riemannian metric has the Gram matrix
`G i j = g (e i, e j)`, and the pairing of one-forms has the coefficients `N = √(det G) G⁻¹`.

## Main definitions

* `Gauge.CylinderDecay.coordGram`: the Gram matrix of the coordinate frame.
* `Gauge.CylinderDecay.coordWeight`: the matrix `√(det G) G⁻¹`.

## Main results

* `Gauge.CylinderDecay.coordWeight_symm`, `Gauge.CylinderDecay.coordWeight_pos`,
  `Gauge.CylinderDecay.contDiffOn_coordWeight`, `Gauge.CylinderDecay.coordWeight_change`: the
  properties of the weights of a coordinate model.
-/

open Module Set Filter Bundle Matrix
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.CylinderDecay

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))

/-- The Gram matrix of a coordinate frame. -/
def coordGram (ψ : OpenPartialHomeomorph M Coord) (x : Coord) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => g.inner (ψ.symm x) (coordFrame ψ x i) (coordFrame ψ x j)

/-- The matrix `√(det G) G⁻¹` of the Gram matrix `G` of a coordinate frame. -/
def coordWeight (ψ : OpenPartialHomeomorph M Coord) (x : Coord) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.sqrt (coordGram g ψ x).det • (coordGram g ψ x)⁻¹

variable {ψ ψ' : OpenPartialHomeomorph M Coord} {x : Coord}

/-- The Gram matrix is symmetric. -/
theorem transpose_coordGram (ψ : OpenPartialHomeomorph M Coord) (x : Coord) :
    (coordGram g ψ x)ᵀ = coordGram g ψ x :=
  Matrix.ext fun _ _ => g.symm _ _ _

/-- The weight is symmetric. -/
theorem coordWeight_symm (ψ : OpenPartialHomeomorph M Coord) (x : Coord) (i j : Fin 3) :
    coordWeight g ψ x i j = coordWeight g ψ x j i := by
  refine congrFun (congrFun (?_ : (coordWeight g ψ x) = (coordWeight g ψ x)ᵀ) i) j
  rw [coordWeight, transpose_smul, transpose_nonsing_inv, transpose_coordGram]

/-- The Gram matrix is positive definite on the image of the coordinates. -/
theorem posDef_coordGram (h : IsSmoothSystem ψ) (hx : x ∈ ψ.target) :
    (coordGram g ψ x).PosDef := by
  obtain ⟨B, hB⟩ := h.exists_basis hx
  refine .of_dotProduct_mulVec_pos ?_ fun ξ hξ => ?_
  · exact Matrix.ext fun i j => g.symm _ _ _
  · have hv : ∑ i, ξ i • B i ≠ 0 := fun h0 => hξ <| funext fun i =>
      Fintype.linearIndependent_iff.1 B.linearIndependent ξ h0 i
    have he : star ξ ⬝ᵥ coordGram g ψ x *ᵥ ξ =
        g.inner (ψ.symm x) (∑ i, ξ i • B i) (∑ i, ξ i • B i) := by
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul, hB, dotProduct, mulVec, coordGram, Matrix.of_apply, Pi.star_apply,
        star_trivial, Finset.mul_sum]
      refine Finset.sum_comm.trans ?_
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [he]
    exact g.pos _ _ hv

/-- The weight is positive definite on the image of the coordinates. -/
theorem coordWeight_pos (h : IsSmoothSystem ψ) (hx : x ∈ ψ.target) (ξ : Fin 3 → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, coordWeight g ψ x i j * ξ i * ξ j := by
  have hG := posDef_coordGram g h hx
  have hN : (coordWeight g ψ x).PosDef := hG.inv.smul (Real.sqrt_pos.2 hG.det_pos)
  refine lt_of_lt_of_eq (hN.dotProduct_mulVec_pos hξ) ?_
  simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The entries of the Gram matrix are smooth on the image of the coordinates. -/
theorem contDiffOn_coordGram (h : IsSmoothSystem ψ) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => coordGram g ψ y i j) ψ.target := by
  let : RiemannianBundle (fun p : M => TangentSpace (𝓡 3) p) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun p : M => TangentSpace (𝓡 3) p) := ⟨⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩⟩
  have hf : ∀ k : Fin 3, ContMDiffOn 𝓘(ℝ, Coord) (𝓡 3).tangent ∞
      (fun y => (⟨ψ.symm y, coordFrame ψ y k⟩ : TangentBundle (𝓡 3) M)) ψ.target := fun k => by
    have hT := h.contMDiffOn_symm.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      ψ.open_target.uniqueMDiffOn
    have hs : ContMDiffOn 𝓘(ℝ, Coord) 𝓘(ℝ, Coord).tangent ∞
        (fun y : Coord => (⟨y, (Pi.single k 1 : Coord)⟩ : TangentBundle 𝓘(ℝ, Coord) Coord))
        ψ.target :=
      contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const
    refine (hT.comp hs fun y hy => hy).congr fun y hy => ?_
    simp only [Function.comp_apply, tangentMapWithin, coordFrame]
    rw [mfderivWithin_of_isOpen ψ.open_target hy]
  exact contMDiffOn_iff_contDiffOn.1 ((hf i).inner_bundle (hf j))

/-- The determinant of a matrix with smooth entries is smooth. -/
theorem contDiffOn_det {A : Coord → Matrix (Fin 3) (Fin 3) ℝ} {s : Set Coord}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) s) :
    ContDiffOn ℝ ∞ (fun y => (A y).det) s := by
  simp only [Matrix.det_fin_three]
  fun_prop

/-- The entries of the weight are smooth on the image of the coordinates. -/
theorem contDiffOn_coordWeight (h : IsSmoothSystem ψ) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => coordWeight g ψ y i j) ψ.target := by
  have hG := contDiffOn_coordGram g h
  have hpos : ∀ y ∈ ψ.target, 0 < (coordGram g ψ y).det := fun y hy =>
    (posDef_coordGram g h hy).det_pos
  have hd := contDiffOn_det hG
  have ha : ContDiffOn ℝ ∞ (fun y => (coordGram g ψ y).adjugate i j) ψ.target := by
    simp only [Matrix.adjugate_apply]
    refine contDiffOn_det fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact hG a b
  refine ((hd.sqrt fun y hy => (hpos y hy).ne').mul
    ((hd.inv fun y hy => (hpos y hy).ne').mul ha)).congr fun y _ => ?_
  simp [coordWeight, Matrix.inv_def]

/-- The Gram matrices of two systems are related by the Jacobian matrix. -/
theorem coordGram_change (h : IsSmoothSystem ψ) (h' : IsSmoothSystem ψ') (hx : x ∈ ψ.target)
    (hx' : ψ.symm x ∈ ψ'.source) :
    coordGram g ψ x = jac (ψ' ∘ ψ.symm) x * coordGram g ψ' (ψ' (ψ.symm x)) *
      (jac (ψ' ∘ ψ.symm) x)ᵀ := by
  have key : ∀ p q : M, p = q → ∀ (u : Fin 3 → TangentSpace (𝓡 3) p)
      (v : Fin 3 → TangentSpace (𝓡 3) q) (J : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i, (u i : EuclideanSpace ℝ (Fin 3)) = ∑ j, J i j • (v j : EuclideanSpace ℝ (Fin 3))) →
      Matrix.of (fun i k => g.inner p (u i) (u k)) =
        J * Matrix.of (fun i k => g.inner q (v i) (v k)) * Jᵀ := by
    rintro p _ rfl u v J hu
    ext i k
    rw [Matrix.of_apply, show u i = ∑ j, J i j • v j from hu i,
      show u k = ∑ j, J k j • v j from hu k]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  exact key (ψ.symm x) (ψ'.symm (ψ' (ψ.symm x))) (ψ'.left_inv hx').symm _ _ _
    (h.coordFrame_change h' hx hx')

/-- The weights change as densities of the dual metric. -/
theorem coordWeight_change (h : IsSmoothSystem ψ) (h' : IsSmoothSystem ψ') (hx : x ∈ ψ.target)
    (hx' : ψ.symm x ∈ ψ'.source) (hdet : 0 < (jac (ψ' ∘ ψ.symm) x).det) :
    (jac (ψ' ∘ ψ.symm) x).det • coordWeight g ψ' (ψ' (ψ.symm x)) =
      (jac (ψ' ∘ ψ.symm) x)ᵀ * coordWeight g ψ x * jac (ψ' ∘ ψ.symm) x := by
  rw [coordWeight, coordWeight, coordGram_change g h h' hx hx']
  set J := jac (ψ' ∘ ψ.symm) x with hJ
  set G := coordGram g ψ' (ψ' (ψ.symm x)) with hG
  have hJu : IsUnit J.det := hdet.ne'.isUnit
  rw [det_mul, det_mul, det_transpose, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    show J.det * G.det * J.det = J.det ^ 2 * G.det by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hdet.le, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (by simpa using hJu), one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hJu,
    mul_one]

end Gauge.CylinderDecay

end
