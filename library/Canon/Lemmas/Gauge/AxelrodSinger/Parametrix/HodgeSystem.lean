/-
The system of the derivative plus the codifferential has the hypotheses of the parametrix.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Symbol.Basic
import Canon.Lemmas.Manifold.HodgeDecomposition.FrameConnection
import Canon.Lemmas.Manifold.HodgeDecomposition.Operator

/-!
# The Hodge system in a chart of a three-manifold

Read in a positive orthonormal frame `L` over a chart, `d + δ` has Clifford symbol for the inverse
of the metric `(L L†)⁻¹` of the chart, its symbol changes to first order by the commutator with
the connection of the frame less the contraction with a symmetric `Γ`, its term of order zero is
minus the symbol composed with the connection, and the volume of the chart is `|det L|⁻¹`.

## Main definitions

* `Gauge.AxelrodSinger.Parametrix.hodgeMetric`, `hodgeInverseMetric`.

## Main results

* `isFrozenMetric_hodgeMetric`, `operatorSymbol_mul_add`, `exists_hodge_connection`,
  `sqrt_det_hodgeMetric`.
-/

open Set Module Matrix
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M) (c : M)

/-- The coefficients of the metric of the chart, from the inverse of the frame. -/
def hodgeMetric (z : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  ∑ k, (Manifold.positiveFrameInChart g o c z).inverse (EuclideanSpace.single i 1) k *
    (Manifold.positiveFrameInChart g o c z).inverse (EuclideanSpace.single j 1) k

/-- The coefficients of the inverse metric of the chart, from the frame. -/
def hodgeInverseMetric (z : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  ∑ k, Manifold.positiveFrameInChart g o c z (EuclideanSpace.single k 1) i *
    Manifold.positiveFrameInChart g o c z (EuclideanSpace.single k 1) j

variable {g o c}

/-- The standard basis of three-space. -/
theorem stdBasis_three (k : Fin 3) :
    FormCoeff.stdBasis 3 k = EuclideanSpace.single k (1 : ℝ) := by
  simp [FormCoeff.stdBasis]

/-- The matrices of a frame and of its inverse are inverse to each other. -/
theorem sum_inverse_mul_frame
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hL : L.IsInvertible)
    (i j : Fin 3) :
    ∑ k, L.inverse (EuclideanSpace.single k 1) i * L (EuclideanSpace.single j 1) k =
      if i = j then 1 else 0 := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i)
    (hL.inverse_apply_self (EuclideanSpace.single j (1 : ℝ)))
  simp only at h
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr (L (EuclideanSpace.single j 1)),
    map_sum] at h
  simp only [map_smul, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
  simpa [Finset.sum_apply, Pi.single_apply, mul_comm] using h

/-- **The coefficients form a frozen metric.** -/
theorem isFrozenMetric_hodgeMetric :
    Gauge.Symbol.IsFrozenMetric (extChartAt (𝓡 3) c).target (hodgeMetric g o c)
      (hodgeInverseMetric g o c) where
  isOpen := isOpen_extChartAt_target c
  smooth i j := by
    have h : ∀ a, ContDiffOn ℝ ∞ (fun z => (Manifold.positiveFrameInChart g o c z).inverse
        (EuclideanSpace.single a (1 : ℝ))) (extChartAt (𝓡 3) c).target := fun a =>
      ContDiffOn.clm_apply (fun z hz =>
        (Manifold.isInvertible_positiveFrameInChart hz).contDiffAt_map_inverse
          |>.comp_contDiffWithinAt z (Manifold.contDiffOn_positiveFrameInChart c z hz))
        contDiffOn_const
    exact ContDiffOn.sum fun k _ =>
      (contDiffOn_euclidean.1 (h i) k).mul (contDiffOn_euclidean.1 (h j) k)
  smooth_inv i j := by
    have h : ∀ a, ContDiffOn ℝ ∞ (fun z => Manifold.positiveFrameInChart g o c z
        (EuclideanSpace.single a (1 : ℝ))) (extChartAt (𝓡 3) c).target := fun a =>
      (Manifold.contDiffOn_positiveFrameInChart c).clm_apply contDiffOn_const
    exact ContDiffOn.sum fun k _ =>
      (contDiffOn_euclidean.1 (h k) i).mul (contDiffOn_euclidean.1 (h k) j)
  symm z _ i j := Finset.sum_congr rfl fun k _ => mul_comm _ _
  symm_inv z _ i j := Finset.sum_congr rfl fun k _ => mul_comm _ _
  pos z hz v hv := by
    set J := (Manifold.positiveFrameInChart g o c z).inverse
    have hJv : J v ≠ 0 := fun h0 => hv <| by
      rw [← (Manifold.isInvertible_positiveFrameInChart (g := g) (o := o) hz).self_apply_inverse v,
        h0, map_zero]
    have hcoord : ∀ k, ∑ i, v i * J (EuclideanSpace.single i 1) k = J v k := fun k => by
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr v, map_sum]
      simp
    have e : ∑ i, ∑ j, hodgeMetric g o c z i j * v i * v j = ‖J v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← hcoord]
      simp only [hodgeMetric, Finset.sum_mul, sq, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    positivity
  inv z hz i j := by
    have hi := Manifold.isInvertible_positiveFrameInChart (g := g) (o := o) hz
    set L := Manifold.positiveFrameInChart g o c z
    set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => L (EuclideanSpace.single b 1) a
    set B : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun a b => L.inverse (EuclideanSpace.single b 1) a
    have hBA : B * A = 1 := Matrix.ext fun a b => by
      simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using sum_inverse_mul_frame hi a b
    have h : A * Aᵀ * (Bᵀ * B) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, ← Matrix.transpose_mul, hBA,
        Matrix.transpose_one, Matrix.one_mul, mul_eq_one_comm.1 hBA]
    have h' := congrFun (congrFun h i) j
    rw [Matrix.one_apply] at h'
    rw [← h']
    simp [hodgeMetric, hodgeInverseMetric, Matrix.mul_apply, A, B, L]

/-- The Clifford relation, applied to a vector. -/
theorem clifford_apply_add_swap (a b : Fin 3) (v : FormCoeff.Coeff 3) :
    FormCoeff.clifford a (FormCoeff.clifford b v) + FormCoeff.clifford b (FormCoeff.clifford a v) =
      (if a = b then (-2 : ℝ) else 0) • v := by
  refine ext_inner_left ℝ fun u => ?_
  have h := FormCoeff.inner_clifford_add_inner a b u v
  rw [FormCoeff.inner_clifford_left, FormCoeff.inner_clifford_left] at h
  rw [inner_add_right, real_inner_smul_right]
  by_cases hab : a = b
  · simp only [hab, if_true] at h ⊢
    linarith
  · simp only [if_neg hab] at h ⊢
    linarith

/-- **The symbol is Clifford multiplication for the inverse metric.** -/
theorem operatorSymbol_mul_add (z : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    Manifold.operatorSymbol g o c i z * Manifold.operatorSymbol g o c j z +
        Manifold.operatorSymbol g o c j z * Manifold.operatorSymbol g o c i z =
      (-2 * hodgeInverseMetric g o c z i j) • 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [Manifold.operatorSymbol, stdBasis_three, _root_.add_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, one_apply_eq_self]
  set l : Fin 3 → Fin 3 → ℝ := fun p k =>
    Manifold.positiveFrameInChart g o c z (EuclideanSpace.single k 1) p with hl
  calc _ = ∑ k, ∑ m, (l i k * l j m) •
        (FormCoeff.clifford k (FormCoeff.clifford m v) +
          FormCoeff.clifford m (FormCoeff.clifford k v)) := by
        simp only [smul_add, Finset.sum_add_distrib, hl]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
    _ = _ := by
        simp only [clifford_apply_add_swap, smul_smul, ← Finset.sum_smul, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, hodgeInverseMetric, Finset.mul_sum, hl]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring

/-- **The connection of the frame**: the symbol changes to first order by the commutator with the
action of a skew `Ω'` less the contraction with a symmetric `Γ`, and the term of order zero is
minus the symbol composed with that action. -/
theorem exists_hodge_connection {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    ∃ (Ω : EuclideanSpace ℝ (Fin 3) →L[ℝ] (FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3))
      (Ω' Γ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)),
      (∀ v w, Γ v w = Γ w v) ∧
      (∀ i u, fderiv ℝ (Manifold.operatorSymbol g o c i) z u =
        Ω u * Manifold.operatorSymbol g o c i z - Manifold.operatorSymbol g o c i z * Ω u -
          ∑ m, Γ u (EuclideanSpace.single m 1) i • Manifold.operatorSymbol g o c m z) ∧
      Manifold.operatorZero g o c z =
        -∑ i, Manifold.operatorSymbol g o c i z * Ω (EuclideanSpace.single i 1) ∧
      (∀ u, Ω u = FormCoeff.derivation (Ω' u)) ∧
      (∀ u i j, Ω' u (EuclideanSpace.single i 1) j = -Ω' u (EuclideanSpace.single j 1) i) ∧
      ∀ v x, fderiv ℝ (Manifold.positiveFrameInChart g o c) z v x +
          Γ v (Manifold.positiveFrameInChart g o c z x) =
        Manifold.positiveFrameInChart g o c z (Ω' v x) := by
  have hL : DifferentiableAt ℝ (Manifold.positiveFrameInChart g o c) z :=
    (((Manifold.contDiffOn_positiveFrameInChart c).contDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hz))).differentiableAt (by simp)
  have hi := Manifold.isInvertible_positiveFrameInChart (g := g) (o := o) hz
  obtain ⟨Ω', Γ, hskew, hΓ, hrel, hsym⟩ := FormCoeff.exists_connection hL hi
  let Ω : EuclideanSpace ℝ (Fin 3) →L[ℝ] (FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3) :=
    ∑ k, ∑ l, ((EuclideanSpace.proj (𝕜 := ℝ) l).comp
      (Ω'.flip (FormCoeff.stdBasis 3 k))).smulRight
        ((FormCoeff.wedge k).comp (FormCoeff.contraction l))
  have hΩ : ∀ u, Ω u = FormCoeff.derivation (Ω' u) := fun u => by
    simp [Ω, FormCoeff.derivation]
  refine ⟨Ω, Ω', Γ, hΓ, fun i u => ?_, ?_, hΩ, fun u i j => ?_, hrel⟩
  · rw [hΩ]
    refine (FormCoeff.fderiv_symbol hL hskew hrel i u).trans ?_
    simp only [← stdBasis_three]
    rfl
  · simp only [hΩ, ← stdBasis_three]
    exact FormCoeff.zeroTerm_eq hL hi hskew hsym
  · simpa [stdBasis_three] using hskew u i j

/-- **The volume of the chart.** -/
theorem sqrt_det_hodgeMetric {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    Real.sqrt (Matrix.det (Matrix.of (hodgeMetric g o c z))) =
      |(Manifold.positiveFrameInChart g o c z).det|⁻¹ := by
  have hi := Manifold.isInvertible_positiveFrameInChart (g := g) (o := o) hz
  set L := Manifold.positiveFrameInChart g o c z
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => L (EuclideanSpace.single b 1) a
  set B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun a b => L.inverse (EuclideanSpace.single b 1) a
  have hA : A.det = L.det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (FormCoeff.stdBasis 3)]
    congr 1
  have hBA : B * A = 1 := Matrix.ext fun a b => by
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using sum_inverse_mul_frame hi a b
  have hdet : B.det = L.det⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← hA, ← Matrix.det_mul, hBA, Matrix.det_one])
  have hg : Matrix.of (hodgeMetric g o c z) = Bᵀ * B := Matrix.ext fun a b => by
    simp [hodgeMetric, Matrix.mul_apply, B, L]
  rw [hg, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs, hdet, abs_inv]

end Gauge.AxelrodSinger.Parametrix

end
