import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.NormalCoordinates
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Family
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterSphere

/-!
# The form of the potential of matrices with a projection

A projection of rank one, which varies, splits `2 × 2` matrices into blocks, and gives them a
Hermitian metric in which the blocks are orthogonal.  Where both mixed blocks have the same norm,
the one-form of the square of the norm is that of three holomorphic functions: the two diagonal
blocks and the product of the mixed ones.

## Main results

* `SymplecticKhovanov.potentialForm_splitMetric`
-/

open EmbeddedKahler Matrix FurtherProofs.SeidelSmith SeidelSmith
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Frobenius

namespace SymplecticKhovanov

section Algebra

variable {P m D : Matrix (Fin 2) (Fin 2) ℂ} {ζ : Circle}

/-- The adjoint is additive. -/
theorem blockAdjoint_add (P b c : Matrix (Fin 2) (Fin 2) ℂ) :
    blockAdjoint P (b + c) = blockAdjoint P b + blockAdjoint P c := by
  simp only [blockAdjoint_eq, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]

/-- The adjoint of a difference. -/
theorem blockAdjoint_sub (P b c : Matrix (Fin 2) (Fin 2) ℂ) :
    blockAdjoint P (b - c) = blockAdjoint P b - blockAdjoint P c := by
  simp only [blockAdjoint_eq, Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- The adjoint of a complex multiple. -/
theorem blockAdjoint_complex_smul (P b : Matrix (Fin 2) (Fin 2) ℂ) (x : ℂ) :
    blockAdjoint P (x • b) = conj x • blockAdjoint P b := by
  rw [blockAdjoint, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, blockAdjoint]
  rfl

/-- The adjoint of the adjoint. -/
theorem blockAdjoint_blockAdjoint (P b : Matrix (Fin 2) (Fin 2) ℂ) :
    blockAdjoint P (blockAdjoint P b) = b := by
  have h1 := (posDef_splitMetric one_pos P).isHermitian
  have h2 : (splitMetric 1 P)⁻¹ * splitMetric 1 P = 1 := mul_eq_one_comm.1 (splitMetric_mul_inv P)
  simp only [blockAdjoint_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h1.eq,
    h1.inv.eq, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- The trace of the adjoint. -/
theorem trace_blockAdjoint (P b : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockAdjoint P b).trace = conj b.trace := by
  rw [blockAdjoint_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, splitMetric_mul_inv,
    Matrix.one_mul, Matrix.trace_conjTranspose, starRingEnd_apply]

/-- The adjoint of a matrix whose mixed blocks have the same norm. -/
theorem blockAdjoint_of_mixed (htr : P.trace = 1) (hdet : P.det = 0)
    (hm : (1 - P) * m * P = (ζ : ℂ) • blockAdjoint P (P * m * (1 - P))) :
    blockAdjoint P m = conj ((1 - P) * m).trace • (1 - P) + conj (P * m).trace • P +
      conj (ζ : ℂ) • (P * m * (1 - P) + (1 - P) * m * P) := by
  have h1 := eq_blocks htr hdet m
  have h2 := blockAdjoint_projection (mul_self_of_trace_eq_one htr hdet)
  have hζ : conj (ζ : ℂ) * ζ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  set β := P * m * (1 - P)
  set γ := (1 - P) * m * P
  have h3 : blockAdjoint P β = conj (ζ : ℂ) • γ := by rw [hm, smul_smul, hζ, one_smul]
  have h4 : blockAdjoint P γ = conj (ζ : ℂ) • β := by
    rw [hm, blockAdjoint_complex_smul, blockAdjoint_blockAdjoint]
  have h5 := congrArg (blockAdjoint P) h1
  rwa [blockAdjoint_add, blockAdjoint_add, blockAdjoint_complex_smul, blockAdjoint_complex_smul,
    blockAdjoint_add, h2.1, h2.2, h3, h4, ← smul_add, add_comm γ] at h5

/-- The projections have trace one for the inverse of the metric. -/
theorem trace_inv_splitMetric_mul (htr : P.trace = 1) (hdet : P.det = 0) :
    ((splitMetric 1 P)⁻¹ * P).trace = 1 ∧ ((splitMetric 1 P)⁻¹ * (1 - P)).trace = 1 := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have hi : (splitMetric 1 P)⁻¹ * splitMetric 1 P = 1 := mul_eq_one_comm.1 (splitMetric_mul_inv P)
  have key : ∀ R, blockAdjoint P R = R → R * R = R → splitMetric 1 P * R = Rᴴ * R →
      ((splitMetric 1 P)⁻¹ * R).trace = R.trace := fun R h1 h2 h3 => by
    have h4 : (splitMetric 1 P)⁻¹ * Rᴴ = R * (splitMetric 1 P)⁻¹ := by
      nth_rewrite 2 [← h1]
      rw [blockAdjoint_eq, Matrix.mul_assoc _ (splitMetric 1 P), splitMetric_mul_inv,
        Matrix.mul_one]
    have h5 := congrArg (fun x => ((splitMetric 1 P)⁻¹ * x).trace) h3
    simp only [← Matrix.mul_assoc, hi, Matrix.one_mul, h4] at h5
    rw [h5, Matrix.trace_mul_comm (R * _), ← Matrix.mul_assoc, h2, Matrix.trace_mul_comm]
  have h1 := blockAdjoint_projection hP
  have h2 := one_sub_mul_one_sub hP
  constructor
  · rw [key P h1.1 hP, htr]
    rw [splitMetric, one_smul, add_mul, Matrix.mul_assoc, one_sub_mul_self hP, Matrix.mul_zero,
      zero_add, Matrix.mul_assoc, hP]
  · rw [key _ h1.2 h2, Matrix.trace_sub, htr, Matrix.trace_one]
    · norm_num
    · rw [splitMetric, one_smul, add_mul, Matrix.mul_assoc, h2, Matrix.mul_assoc,
        mul_one_sub_self hP, Matrix.mul_zero, add_zero]

/-- The derivative of a projection exchanges its blocks. -/
theorem mul_projection (hD : D * P + P * D = D) : D * (1 - P) = P * D ∧ D * P = (1 - P) * D := by
  constructor
  · rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_iff_eq_add', hD]
  · rw [Matrix.sub_mul, Matrix.one_mul, eq_sub_iff_add_eq, hD]

/-- The contribution of the metric to the derivative of the square of the norm. -/
theorem trace_deriv_splitMetric (htr : P.trace = 1) (hdet : P.det = 0)
    (hm : (1 - P) * m * P = (ζ : ℂ) • blockAdjoint P (P * m * (1 - P))) (hD : D * P + P * D = D) :
    ((-Dᴴ * (1 - P) - (1 - P)ᴴ * D + (Dᴴ * P + Pᴴ * D)) *
      (m * blockAdjoint P m - blockAdjoint P m * m) * (splitMetric 1 P)⁻¹).trace.re =
    2 * ((conj ((P * m).trace - ((1 - P) * m).trace) -
      conj (ζ : ℂ) * ((P * m).trace - ((1 - P) * m).trace)) * (D * m).trace).re := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have hh := (posDef_splitMetric one_pos P).isHermitian.inv
  set κ := conj ((P * m).trace - ((1 - P) * m).trace) -
    conj (ζ : ℂ) * ((P * m).trace - ((1 - P) * m).trace)
  set K := m * blockAdjoint P m - blockAdjoint P m * m
  -- the commutator
  have h1 : K = κ • (m * P - P * m) := by
    have h1 : P * m * (1 - P) + (1 - P) * m * P =
        m - ((1 - P) * m).trace • (1 - P) - (P * m).trace • P := by
      nth_rewrite 3 [eq_blocks htr hdet m]
      abel
    simp only [K, κ, blockAdjoint_of_mixed htr hdet hm, h1]
    generalize ((1 - P) * m).trace = a, (P * m).trace = e
    simp only [map_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    module
  have h2 : K * (P - (1 - P)) = κ • ((1 - P) * m * P + P * m * (1 - P)) := by
    rw [h1, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, hP]
    abel
  -- self-adjoint matrices and the inverse of the metric
  have h3 : ∀ X, blockAdjoint P X = X → (splitMetric 1 P)⁻¹ * Xᴴ = X * (splitMetric 1 P)⁻¹ :=
    fun X hX => by
      nth_rewrite 2 [← hX]
      rw [blockAdjoint_eq, Matrix.mul_assoc _ (splitMetric 1 P), splitMetric_mul_inv,
        Matrix.mul_one]
  have h4 : blockAdjoint P K = K := by
    simp only [K, blockAdjoint_sub, blockAdjoint_mul, blockAdjoint_blockAdjoint]
  have h5 : blockAdjoint P (P - (1 - P)) = P - (1 - P) := by
    rw [blockAdjoint_sub, (blockAdjoint_projection hP).1, (blockAdjoint_projection hP).2]
  -- the derivative of the projection exchanges the blocks
  have h6 : D * ((1 - P) * m * P + P * m * (1 - P)) =
      (P * (D * m)).trace • P + ((1 - P) * (D * m)).trace • (1 - P) := by
    rw [← mul_mul_of_det_eq_zero hdet, ← mul_mul_of_det_eq_zero (det_one_sub htr hdet),
      Matrix.mul_add]
    simp only [← Matrix.mul_assoc, (mul_projection hD).1, (mul_projection hD).2]
  have h7 : ((splitMetric 1 P)⁻¹ * D * (K * (P - (1 - P)))).trace = κ * (D * m).trace := by
    obtain ⟨h8, h9⟩ := trace_inv_splitMetric_mul htr hdet
    rw [h2, Matrix.mul_smul, Matrix.mul_assoc, h6, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h8, h9,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Matrix.trace_add,
      ← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have h8 : ((P - (1 - P))ᴴ * D * K * (splitMetric 1 P)⁻¹).trace = κ * (D * m).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3 _ h5, ← h7,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h9 : (Dᴴ * (P - (1 - P)) * K * (splitMetric 1 P)⁻¹).trace = conj (κ * (D * m).trace) := by
    rw [← h8, starRingEnd_apply, ← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hh.eq]
    rw [← Matrix.mul_assoc, h3 _ h4, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h10 : -Dᴴ * (1 - P) - (1 - P)ᴴ * D + (Dᴴ * P + Pᴴ * D) =
      Dᴴ * (P - (1 - P)) + (P - (1 - P))ᴴ * D := by
    generalize 1 - P = R
    rw [Matrix.mul_sub, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.neg_mul]
    abel
  rw [h10, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, h8, h9, Complex.add_re,
    Complex.conj_re, two_mul]

/-- The product of the mixed blocks. -/
theorem exists_trace_mixed (htr : P.trace = 1) (hdet : P.det = 0)
    (hm : (1 - P) * m * P = (ζ : ℂ) • blockAdjoint P (P * m * (1 - P))) :
    ∃ t : ℝ, 0 ≤ t ∧ (P * m * (1 - P) * m).trace = ζ * t ∧
      (t = 0 → P * m * (1 - P) = 0 ∧ (1 - P) * m * P = 0) := by
  have h3 := trace_upper_mul_lower htr hdet m m
  set β := P * m * (1 - P)
  rw [hm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h3
  have h4 : conj (β * blockAdjoint P β).trace = (β * blockAdjoint P β).trace := by
    rw [← trace_blockAdjoint, blockAdjoint_mul, blockAdjoint_blockAdjoint]
  refine ⟨(β * blockAdjoint P β).trace.re, ?_, ?_, ?_⟩
  · rcases eq_or_ne β 0 with h | h
    · simp [h]
    · rw [blockAdjoint_eq]
      exact (trace_mul_adjoint_pos (posDef_splitMetric one_pos P) h).le
  · rw [← h3, Complex.conj_eq_iff_re.1 h4]
  · intro h5
    have h6 : β = 0 := by
      by_contra h
      rw [blockAdjoint_eq] at h5
      exact (trace_mul_adjoint_pos (posDef_splitMetric one_pos P) h).ne' h5
    rw [hm, h6]
    simp [blockAdjoint]

/-- The derivative of a projection sees the mixed blocks only. -/
theorem trace_mul_eq_mixed (hD : D * P + P * D = D) (hP : P * P = P)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (D * X).trace = (D * (P * X * (1 - P) + (1 - P) * X * P)).trace := by
  obtain ⟨h1, h2⟩ := mul_projection hD
  have h3 : (D * (P * X * (1 - P))).trace = ((1 - P) * (D * X)).trace := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← Matrix.mul_assoc D,
      Matrix.trace_mul_comm, Matrix.mul_assoc, one_sub_mul_one_sub hP, Matrix.trace_mul_comm]
  have h4 : (D * ((1 - P) * X * P)).trace = (P * (D * X)).trace := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← Matrix.mul_assoc D,
      Matrix.trace_mul_comm, Matrix.mul_assoc, hP, Matrix.trace_mul_comm]
  rw [Matrix.mul_add, Matrix.trace_add, h3, h4, ← Matrix.trace_add, ← Matrix.add_mul,
    sub_add_cancel, Matrix.one_mul]

/-- The derivative of the product of the mixed blocks. -/
theorem trace_deriv_mixed (htr : P.trace = 1) (hdet : P.det = 0) (hD : D * P + P * D = D)
    (u : Matrix (Fin 2) (Fin 2) ℂ) :
    (P * m * (1 - P) * u + ((P * u + D * m) * (1 - P) - P * m * D) * m).trace =
      (u * (P * m * (1 - P) + (1 - P) * m * P)).trace +
        (((1 - P) * m).trace - (P * m).trace) *
          (D * (P * m * (1 - P) + (1 - P) * m * P)).trace := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h0 := det_one_sub htr hdet
  have h1 : (D * (m * (1 - P) * m)).trace =
      ((1 - P) * m).trace * (D * (P * m * (1 - P) + (1 - P) * m * P)).trace := by
    have h1 : P * (m * (1 - P) * m) * (1 - P) = P * m * ((1 - P) * m * (1 - P)) := by
      simp only [Matrix.mul_assoc]
    have h2 : (1 - P) * (m * (1 - P) * m) * P = (1 - P) * m * (1 - P) * (m * P) := by
      simp only [Matrix.mul_assoc]
    rw [trace_mul_eq_mixed hD hP, h1, h2, mul_mul_of_det_eq_zero h0, Matrix.mul_smul,
      Matrix.smul_mul, ← smul_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc (1 - P) m P]
  have h2 : (D * (m * P * m)).trace =
      (P * m).trace * (D * (P * m * (1 - P) + (1 - P) * m * P)).trace := by
    have h1 : P * (m * P * m) * (1 - P) = P * m * P * (m * (1 - P)) := by
      simp only [Matrix.mul_assoc]
    have h2 : (1 - P) * (m * P * m) * P = (1 - P) * m * (P * m * P) := by
      simp only [Matrix.mul_assoc]
    rw [trace_mul_eq_mixed hD hP, h1, h2, mul_mul_of_det_eq_zero hdet, Matrix.mul_smul,
      Matrix.smul_mul, ← smul_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc P m (1 - P)]
  have h3 : (P * m * D * m).trace = (D * (m * P * m)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h4 : (P * m * (1 - P) * u).trace = (u * (P * m * (1 - P))).trace :=
    Matrix.trace_mul_comm _ _
  have h5 : (P * u * (1 - P) * m).trace = (u * ((1 - P) * m * P)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [Matrix.trace_add, h4, Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul, Matrix.trace_sub,
    Matrix.trace_add, h5, h3, h2, Matrix.mul_assoc (D * m), Matrix.mul_assoc D,
    ← Matrix.mul_assoc m, h1, Matrix.mul_add u, Matrix.trace_add]
  ring

end Algebra

section Form

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {F₀ : Set V}
  {P : V → Matrix (Fin 2) (Fin 2) ℂ} {Q : V}

/-- Along a set of projections the derivative of the projection exchanges its blocks. -/
theorem fderiv_mul_add_mul_fderiv (hP : DifferentiableAt ℂ P Q) (hF : ∀ Q ∈ F₀, P Q * P Q = P Q)
    (hQ : Q ∈ F₀) {v : V} (hv : v ∈ tangent F₀ Q) :
    fderiv ℂ P Q v * P Q + P Q * fderiv ℂ P Q v = fderiv ℂ P Q v := by
  have h1 := hP.hasFDerivAt.restrictScalars ℝ
  have h2 := (h1.mul' h1).sub h1
  have h3 : HasFDerivWithinAt (fun q => P q * P q - P q) (0 : V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
      F₀ Q := (hasFDerivWithinAt_const (0 : Matrix (Fin 2) (Fin 2) ℂ) Q F₀).congr
    (fun q hq => by rw [hF q hq, sub_self]) (by rw [hF Q hQ, sub_self])
  have h4 := LinearMap.eqOn_span' (f := (ContinuousLinearMap.toLinearMap _))
    (g := (0 : V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) (h2.hasFDerivWithinAt.unique_on h3) hv
  have h5 : P Q * fderiv ℂ P Q v + fderiv ℂ P Q v * P Q - fderiv ℂ P Q v = 0 := h4
  rw [add_comm, ← sub_eq_zero, h5]

/-- The derivative of the metric. -/
theorem fderiv_splitMetric (hP : DifferentiableAt ℂ P Q) (m : Matrix (Fin 2) (Fin 2) ℂ)
    (w : V × Matrix (Fin 2) (Fin 2) ℂ) :
    DifferentiableAt ℝ (fun z : V × Matrix (Fin 2) (Fin 2) ℂ => splitMetric 1 (P z.1)) (Q, m) ∧
      fderiv ℝ (fun z : V × Matrix (Fin 2) (Fin 2) ℂ => splitMetric 1 (P z.1)) (Q, m) w =
        -(fderiv ℂ P Q w.1)ᴴ * (1 - P Q) - (1 - P Q)ᴴ * fderiv ℂ P Q w.1 +
          ((fderiv ℂ P Q w.1)ᴴ * P Q + (P Q)ᴴ * fderiv ℂ P Q w.1) := by
  have h1 : HasFDerivAt (fun z : V × Matrix (Fin 2) (Fin 2) ℂ => P z.1)
      (((fderiv ℂ P Q).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ V _)) (Q, m) :=
    (hP.hasFDerivAt.restrictScalars ℝ : HasFDerivAt P _ (Q, m).1).comp (Q, m) hasFDerivAt_fst
  have h2 := h1.const_sub 1
  have h3 := (h2.star.mul' h2).add (h1.star.mul' h1)
  have h4 : (fun z : V × Matrix (Fin 2) (Fin 2) ℂ => splitMetric 1 (P z.1)) =
      fun z => star (1 - P z.1) * (1 - P z.1) + star (P z.1) * P z.1 :=
    funext fun z => by rw [splitMetric, one_smul, star_eq_conjTranspose, star_eq_conjTranspose]
  rw [h4]
  refine ⟨h3.differentiableAt, ?_⟩
  refine (DFunLike.congr_fun h3.fderiv w).trans ?_
  change star (1 - P Q) * (-fderiv ℂ P Q w.1) + star (-fderiv ℂ P Q w.1) * (1 - P Q) +
    (star (P Q) * fderiv ℂ P Q w.1 + star (fderiv ℂ P Q w.1) * P Q) = _
  rw [star_neg, mul_neg]
  simp only [star_eq_conjTranspose]
  abel

/-- The derivatives of the diagonal blocks and of the product of the mixed ones. -/
theorem fderiv_trace_blocks (hP : DifferentiableAt ℂ P Q) (m : Matrix (Fin 2) (Fin 2) ℂ)
    (w : V × Matrix (Fin 2) (Fin 2) ℂ) :
    fderiv ℂ (fun x : V × Matrix (Fin 2) (Fin 2) ℂ => ((1 - P x.1) * x.2).trace) (Q, m) w =
        ((1 - P Q) * w.2 - fderiv ℂ P Q w.1 * m).trace ∧
      fderiv ℂ (fun x : V × Matrix (Fin 2) (Fin 2) ℂ => (P x.1 * x.2).trace) (Q, m) w =
        (P Q * w.2 + fderiv ℂ P Q w.1 * m).trace ∧
      fderiv ℂ (fun x : V × Matrix (Fin 2) (Fin 2) ℂ => (P x.1 * x.2 * (1 - P x.1) * x.2).trace)
        (Q, m) w = (P Q * m * (1 - P Q) * w.2 + ((P Q * w.2 + fderiv ℂ P Q w.1 * m) * (1 - P Q) -
          P Q * m * fderiv ℂ P Q w.1) * m).trace := by
  have h1 : HasFDerivAt (fun z : V × Matrix (Fin 2) (Fin 2) ℂ => P z.1)
      ((fderiv ℂ P Q).comp (ContinuousLinearMap.fst ℂ V _)) (Q, m) :=
    (hP.hasFDerivAt : HasFDerivAt P _ (Q, m).1).comp (Q, m) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : V × Matrix (Fin 2) (Fin 2) ℂ => z.2)
      (ContinuousLinearMap.snd ℂ V _) (Q, m) := hasFDerivAt_snd
  have h3 := h1.const_sub 1
  have ht : ∀ {f : V × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ} {f'},
      HasFDerivAt f f' (Q, m) → fderiv ℂ (fun x => (f x).trace) (Q, m) w = (f' w).trace :=
    fun {f f'} hf => DFunLike.congr_fun (((Matrix.traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap
      |>.hasFDerivAt).comp (Q, m) hf).fderiv w
  refine ⟨(ht (h3.mul' h2)).trans ?_, (ht (h1.mul' h2)).trans rfl,
    (ht (((h1.mul' h2).mul' h3).mul' h2)).trans ?_⟩
  · change ((1 - P Q) * w.2 + -fderiv ℂ P Q w.1 * m).trace = _
    rw [neg_mul, ← sub_eq_add_neg]
  · change (P Q * m * (1 - P Q) * w.2 + (P Q * m * -fderiv ℂ P Q w.1 +
      (P Q * w.2 + fderiv ℂ P Q w.1 * m) * (1 - P Q)) * m).trace = _
    rw [mul_neg, neg_add_eq_sub]

/-- **The form of the potential where the mixed blocks have the same norm.** -/
theorem potentialForm_splitMetric (hP : ContDiff ℂ ω P)
    (hF : ∀ Q ∈ F₀, (P Q).trace = 1 ∧ (P Q).det = 0) (hQ : Q ∈ F₀)
    {m : Matrix (Fin 2) (Fin 2) ℂ} {ζ : Circle}
    (hm : (1 - P Q) * m * P Q = (ζ : ℂ) • blockAdjoint (P Q) (P Q * m * (1 - P Q)))
    {w : V × Matrix (Fin 2) (Fin 2) ℂ} (hw : w.1 ∈ tangent F₀ Q)
    {a e b : V × Matrix (Fin 2) (Fin 2) ℂ → ℂ} (ha : a = fun x => ((1 - P x.1) * x.2).trace)
    (he : e = fun x => (P x.1 * x.2).trace)
    (hb : b = fun x => (P x.1 * x.2 * (1 - P x.1) * x.2).trace) :
    potentialForm (matrixPotential fun z => splitMetric 1 (P z.1)) (Q, m) w =
      liouvilleForm Q w.1 + 2 * (conj (a (Q, m)) * fderiv ℂ a (Q, m) w).im +
        2 * (conj (e (Q, m)) * fderiv ℂ e (Q, m) w).im +
          2 * (conj (b (Q, m)) * fderiv ℂ b (Q, m) w).im / ‖b (Q, m)‖ := by
  have hP' := hP.differentiable (by simp) Q
  obtain ⟨htr, hdet⟩ := hF Q hQ
  have hP₂ := mul_self_of_trace_eq_one htr hdet
  have h1 := fderiv_mul_add_mul_fderiv hP'
    (fun Q hQ => mul_self_of_trace_eq_one (hF Q hQ).1 (hF Q hQ).2) hQ hw
  obtain ⟨h2, h3⟩ := fderiv_splitMetric hP' m (Complex.I • w)
  obtain ⟨h4, h5, h6⟩ := fderiv_trace_blocks hP' m w
  obtain ⟨t, ht0, ht, ht'⟩ := exists_trace_mixed htr hdet hm
  have h7 := trace_deriv_splitMetric (D := fderiv ℂ P Q (Complex.I • w).1) htr hdet hm (by
    rw [Prod.smul_fst, map_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h1])
  have h9 := fderiv_matrixPotential h2 (posDef_splitMetric one_pos _) (Complex.I • w)
  rw [h3, ← blockAdjoint_eq, h7] at h9
  refine (congrArg Neg.neg h9).trans ?_
  rw [ha, he, hb, h4, h5, h6, trace_deriv_mixed htr hdet h1, blockAdjoint_of_mixed htr hdet hm]
  have h10 := trace_mul_eq_mixed h1 hP₂ m
  dsimp only [Prod.smul_fst, Prod.smul_snd]
  rw [map_smul]
  generalize fderiv ℂ P Q w.1 = D at h10 ⊢
  rw [ht, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.mul_add w.2, Matrix.mul_add w.2, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_add, h10, Matrix.trace_mul_comm w.2 (1 - P Q),
    Matrix.trace_mul_comm w.2 (P Q)]
  -- the quotient by the norm
  have h11 : ∀ X : ℂ, (t = 0 → X = 0) →
      (conj (ζ * t : ℂ) * X).im / ‖(ζ * t : ℂ)‖ = (conj (ζ : ℂ) * X).im := fun X hX => by
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0, map_mul,
      Complex.conj_ofReal, mul_right_comm, Complex.im_mul_ofReal]
    rcases eq_or_ne t 0 with h | h
    · rw [hX h, mul_zero, Complex.zero_im, zero_mul, zero_div]
    · exact mul_div_cancel_right₀ _ h
  rw [mul_div_assoc, h11]
  · rw [inner_smul_right, Complex.I_mul_re, liouvilleForm, symplecticForm]
    generalize (D * _).trace = x, (w.2 * _).trace = y, (P Q * m).trace = c,
      ((1 - P Q) * m).trace = d, (P Q * w.2).trace = p, ((1 - P Q) * w.2).trace = r
    simp only [smul_eq_mul, map_sub, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_im]
    ring
  · intro h
    rw [(ht' h).1, (ht' h).2]
    simp

end Form

end SymplecticKhovanov
