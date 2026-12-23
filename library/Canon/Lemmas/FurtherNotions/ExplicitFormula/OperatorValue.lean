/-
Hitchin's operator for a sum of squares of vector fields and for Hamiltonian fields.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Hitchin
import Canon.Lemmas.FurtherNotions.ExplicitFormula.Squares
import Canon.Lemmas.FurtherNotions.HitchinFormula.Decomposition

/-!
# Two forms of Hitchin's operator

Hitchin's operator may be written with a sum of squares `∑ X_r ⊗ X_r` of vector fields and their
divergence, or with Hamiltonian fields, which have no divergence, and coefficients.  In a
Hamiltonian frame the two forms are one, and the second one does not depend on the fields.

## Main definitions and results

* `FurtherNotions.ExplicitFormula.frameCoeff`: the coefficients of a vector field of type `(1, 0)`.
* `FurtherNotions.ExplicitFormula.isHamiltonianDecomposition_squareCoeff`: Hitchin's tensor.
* `FurtherNotions.ExplicitFormula.hitchinOperatorValue_eq_of_frame`: the operator.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.ExplicitFormula

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The constants in the two forms of Hitchin's formula. -/
theorem combination_eq {a k l : ℂ} (ha : a ≠ 0) (hk : k + l ≠ 0) (Δ D f s : ℂ) :
    1 / (2 * (k * a + a * l)) *
        (Δ - 2 * -D + Complex.I * (k * a) * (2 * Complex.I * f) * s) =
      -(1 / (8 * Real.pi * (k + l))) * (-(4 * Real.pi / a * Δ) + 2 * -(4 * Real.pi / a * D) +
        8 * Real.pi * k * f * s) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : k * a + a * l = a * (k + l) := by ring
  rw [h]
  field_simp
  linear_combination (16 * k * a * f * s) * Complex.I_sq

section Field

variable {ι : Type*} [Fintype ι]
  {H : ι → irreducibleModuli g n d → ℝ}
  {V Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  {J : irreducibleModuli g n d →
    EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {X : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {k : ℕ+} {s : IrrTotal Q → ℂ}

variable (Q J X) in
/-- The coefficient of the part of type `(1, 0)` of the vector field `X` with the Hamiltonian field
of a frame to which the dual field `Y` belongs. -/
def frameCoeff (Y : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
    (m : irreducibleModuli g n d) : ℂ :=
  partOneZero (J m) (fun v => (curvatureMap Q m v (Y m) : ℂ)) (X m)

variable (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W)

include hF

/-- The covariant derivative along a horizontal field is the derivative. -/
theorem cov_frame (i : ι) (p : IrrTotal Q) : Q.cov k s p (W i p) = fieldDeriv (W i) s p := by
  let := Q.charted
  let := Q.isManifold
  have h1 : Q.cov k s p (W i p) = fieldDeriv (W i) s p +
    ((k : ℕ) * Q.θ p (W i p) : ℝ) * Complex.I * s p := rfl
  rw [h1, hF.form_lift, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, add_zero]

/-- A covector on the part of type `(1, 0)` of a vector field, in a Hamiltonian frame. -/
theorem partOneZero_eq_sum (L : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ)
    (m : irreducibleModuli g n d) :
    partOneZero (J m) L (X m) = ∑ i, frameCoeff Q J X (Y i) m * L (V i m) := by
  let := Q.charted
  let := Q.isManifold
  have h1 : ∀ v, L v = ∑ i, (curvatureMap Q m v (Y i m) : ℂ) * L (V i m) := fun v => by
    conv_lhs => rw [← hF.sum_form_smul (eq_zero_of_curvatureMap Q m) v]
    simp only [map_sum, map_smul, Complex.real_smul]
  rw [partOneZero, h1 (X m), h1 (J m (X m)), Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [frameCoeff, partOneZero]; ring

/-- The derivative of a section along the part of type `(1, 0)` of a vector field. -/
theorem partOneZero_covAlong (hs : s ∈ Q.smoothSections k) (p : IrrTotal Q) :
    partOneZero (J (Q.projIrr p)) (Q.covAlong k s p) (X (Q.projIrr p)) =
      ∑ i, frameCoeff Q J X (Y i) (Q.projIrr p) * fieldDeriv (W i) s p := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨α, hα⟩ := HitchinFormula.exists_covector (isCircleConnection Q.toPrequantumModuli) rfl
    hs.1 (k := k) (fun t p => by
      rw [← hs.2 (Circle.exp t) p (rotation Q.toPrequantumModuli t p) rfl, Circle.coe_exp,
        ← Complex.exp_nat_mul, mul_assoc]) p
  have h1 : Q.covAlong k s p = α := funext fun v => (hα _).trans
    (congrArg α (Function.surjInv_eq (Q.surjective_mfderiv_proj p) v))
  have h2 : ∀ i, α (V i (Q.projIrr p)) = fieldDeriv (W i) s p := fun i =>
    (congrArg α (hF.proj_lift i p)).symm.trans ((hα _).symm.trans (cov_frame hF i p))
  simp only [← h2]
  rw [h1]
  exact partOneZero_eq_sum hF α.toLinearMap _

variable (hX : letI := Q.charted; letI := Q.isManifold;
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, X m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)))
  (hJX : letI := Q.charted; letI := Q.isManifold;
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, J m (X m)⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)))

include hX hJX

omit hF in
/-- The coefficients are smooth. -/
theorem isSmoothFunction_frameCoeff
    {Y : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hY : letI := Q.charted; letI := Q.isManifold;
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, Y m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) :
    Q.IsSmoothFunction (fun m => (frameCoeff Q J X Y m).re) ∧
      Q.IsSmoothFunction fun m => (frameCoeff Q J X Y m).im := by
  let := Q.charted
  have h3 : ∀ m, frameCoeff Q J X Y m = ⟨curvatureMap Q m (X m) (Y m) / 2,
      -(curvatureMap Q m (J m (X m)) (Y m) / 2)⟩ := fun m => by
    apply Complex.ext <;> simp [frameCoeff, partOneZero, neg_div]
  simp only [h3]
  exact ⟨(contMDiff_curvatureMap Q hX hY).div_const 2,
    ((contMDiff_curvatureMap Q hJX hY).div_const 2).neg⟩

/-- The divergence of the part of type `(1, 0)` of a vector field, for a divergence of which the
Hamiltonian fields have none. -/
theorem partOneZero_divergence {div : (irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n))) → irreducibleModuli g n d → ℝ}
    (hdiv : ∀ b : ι → irreducibleModuli g n d → ℝ, (∀ i, Q.IsSmoothFunction (b i)) →
      ∀ m, div (fun m => ∑ i, b i m • V i m) m = ∑ i, Q.dFunction (b i) m (V i m))
    (p : IrrTotal Q) :
    partOneZero (fun Z m => J m (Z m)) (fun Z => (div Z (Q.projIrr p) : ℂ)) X =
      ∑ i, fieldDeriv (W i) (fun q => frameCoeff Q J X (Y i) (Q.projIrr q)) p := by
  let := Q.charted
  let := Q.isManifold
  have h1 : ∀ Z : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)),
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        (fun m => (⟨m, Z m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) →
      (div Z (Q.projIrr p) : ℂ) = ∑ i, fieldDeriv (W i) (fun q =>
        ((curvatureMap Q (Q.projIrr q) (Z (Q.projIrr q)) (Y i (Q.projIrr q)) : ℝ) : ℂ)) p ∧
      ∀ i, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q : IrrTotal Q =>
        ((curvatureMap Q (Q.projIrr q) (Z (Q.projIrr q)) (Y i (Q.projIrr q)) : ℝ) : ℂ)) p :=
    fun Z hZ => by
    have hb := fun i => contMDiff_curvatureMap Q hZ (hF.contMDiff_dual i)
    have h2 := hdiv (fun i m => curvatureMap Q m (Z m) (Y i m)) hb (Q.projIrr p)
    rw [show (fun m => ∑ i, curvatureMap Q m (Z m) (Y i m) • V i m) = Z from
      funext fun m => hF.sum_form_smul (eq_zero_of_curvatureMap Q m) (Z m)] at h2
    refine ⟨?_, fun i => (Complex.ofRealCLM.contMDiff.comp
      ((hb i).comp Q.contMDiff_proj)).mdifferentiableAt (by simp)⟩
    rw [h2, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (hF.fieldDeriv_comp Q.contMDiff_proj (hb i) i p).symm
  obtain ⟨e1, d1⟩ := h1 X hX
  obtain ⟨e2, d2⟩ := h1 _ hJX
  rw [partOneZero, e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∀ {f h : IrrTotal Q → ℂ}, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f p →
      MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) h p →
        fieldDeriv (W i) (fun q => (f q - Complex.I * h q) / 2) p =
          (fieldDeriv (W i) f p - Complex.I * fieldDeriv (W i) h p) / 2 := fun {f h} hf hh => by
    rw [show (fun q => (f q - Complex.I * h q) / 2) = fun q =>
        2⁻¹ * f q + -Complex.I / 2 * h q from funext fun q => by ring,
      fieldDeriv_add (f := fun q => 2⁻¹ * f q) (f' := fun q => -Complex.I / 2 * h q) _
        (mdifferentiableAt_const.mul hf) (mdifferentiableAt_const.mul hh),
      fieldDeriv_mul _ mdifferentiableAt_const hf, fieldDeriv_mul _ mdifferentiableAt_const hh,
      fieldDeriv_const, fieldDeriv_const]
    ring
  exact (h2 (d1 i) (d2 i)).symm

/-- The derivative of a section along the part of type `(1, 0)` of a smooth field is a section. -/
theorem partOneZero_covAlong_mem (hs : s ∈ Q.smoothSections k) :
    (fun p => partOneZero (J (Q.projIrr p)) (Q.covAlong k s p) (X (Q.projIrr p))) ∈
      Q.smoothSections k := by
  let := Q.charted
  let := Q.isManifold
  simp only [partOneZero_covAlong hF hs]
  have h1 : ∀ i, ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞
      fun p : IrrTotal Q => frameCoeff Q J X (Y i) (Q.projIrr p) := fun i =>
    (HitchinFormula.contMDiff_of_re_im (isSmoothFunction_frameCoeff hX hJX
      (hF.contMDiff_dual i))).comp Q.contMDiff_proj
  refine ⟨contMDiff_finsetSum fun i _ => contMDiff_complex_mul (h1 i)
    (contMDiff_fieldDeriv hs.1 (hF.contMDiff_lift i)), fun c p q hpq => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective c
  obtain rfl : rotation Q.toPrequantumModuli t p = q := Subtype.ext hpq
  have h0 : ((Circle.exp t : Circle) : ℂ) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
  have h2 : Q.projIrr (rotation Q.toPrequantumModuli t p) = Q.projIrr p :=
    Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨_, rfl⟩).symm
  have h3 := hF.fieldDeriv_rotation (isCircleConnection Q.toPrequantumModuli) rfl
    (eq_zero_of_curvatureMap Q) hs.1 (t := t) (a := (((Circle.exp t : Circle) : ℂ) ^ (k : ℕ))⁻¹)
    fun p => by
      rw [← hs.2 (Circle.exp t) p (rotation Q.toPrequantumModuli t p) rfl, mul_comm (s _),
        inv_mul_cancel_left₀ h0]
  simp only [h2, h3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- The second derivative of a section for the square of the part of type `(1, 0)` of a smooth
field, in a Hamiltonian frame. -/
theorem partOneZero_partOneZero {div : (irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n))) → irreducibleModuli g n d → ℝ}
    (hdiv : ∀ b : ι → irreducibleModuli g n d → ℝ, (∀ i, Q.IsSmoothFunction (b i)) →
      ∀ m, div (fun m => ∑ i, b i m • V i m) m = ∑ i, Q.dFunction (b i) m (V i m))
    (hs : s ∈ Q.smoothSections k) (p : IrrTotal Q) :
    partOneZero (J (Q.projIrr p)) (Q.covAlong k (fun p => partOneZero (J (Q.projIrr p))
        (Q.covAlong k s p) (X (Q.projIrr p))) p) (X (Q.projIrr p)) +
      partOneZero (fun Z m => J m (Z m)) (fun Z => (div Z (Q.projIrr p) : ℂ)) X *
        partOneZero (J (Q.projIrr p)) (Q.covAlong k s p) (X (Q.projIrr p)) =
    ∑ i, ∑ j, fieldDeriv (W i) (fun q => frameCoeff Q J X (Y i) (Q.projIrr q) *
      frameCoeff Q J X (Y j) (Q.projIrr q) * fieldDeriv (W j) s q) p := by
  let := Q.charted
  let := Q.isManifold
  have h1 : ∀ i, ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞
      fun p : IrrTotal Q => frameCoeff Q J X (Y i) (Q.projIrr p) := fun i =>
    (HitchinFormula.contMDiff_of_re_im (isSmoothFunction_frameCoeff hX hJX
      (hF.contMDiff_dual i))).comp Q.contMDiff_proj
  have h2 := partOneZero_covAlong_mem hF hX hJX hs
  rw [partOneZero_covAlong hF h2, partOneZero_divergence hF hX hJX hdiv, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← fieldDeriv_mul (W i) ((h1 i).mdifferentiableAt (by simp))
    (h2.1.mdifferentiableAt (by simp))]
  simp only [partOneZero_covAlong hF hs, Finset.mul_sum, ← mul_assoc]
  exact fieldDeriv_sum (W i) _ fun j => (contMDiff_complex_mul (contMDiff_complex_mul (h1 i) (h1 j))
    (contMDiff_fieldDeriv hs.1 (hF.contMDiff_lift j))).mdifferentiableAt (by simp)

end Field

section Squares

variable {q R : ℕ} {H : Fin q → irreducibleModuli g n d → ℝ}
  {V Y : Fin q → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin q → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H V Y W)
  {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {hc : IsSmoothMarkingCurve c} {t : ℝ}
  {X : Fin R → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hX : letI := Q.charted; letI := Q.isManifold;
    ∀ r, ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, X r m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)))
  (hJ' : ∀ m, IsContractionOfSquares (Q.hitchinForm m) (Q.complexStructure (c t) (hc.1 t) m)
    (Q.complexStructureVariation c hc t m) fun r => X r m)
  {G : irreducibleModuli g n d →
    LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
  (hG : Q.IsHitchinTensor c hc t G)

variable (Q Y X hc t) in
/-- The coefficients of `∑ X_r ⊗ X_r` in a Hamiltonian frame. -/
def squareCoeff (i j : Fin q) (m : irreducibleModuli g n d) : ℂ :=
  ∑ r, frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (X r) (Y i) m *
    frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (X r) (Y j) m

include hF hX hJ' hG

/-- **Hitchin's tensor in a Hamiltonian frame.** -/
theorem isHamiltonianDecomposition_squareCoeff (p : IrrTotal Q) :
    HitchinFormula.IsHamiltonianDecomposition Q G p
      (fun i j m => -(4 * Real.pi / ampleMultiple n d) * squareCoeff Q Y hc t X i j m)
      (fun i m => (2 * Real.pi)⁻¹ * H i m) W where
  isSmoothFunction_coefficient i j := by
    let := Q.charted
    let := Q.isManifold
    have h1 : ∀ r i, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞
        (frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (X r) (Y i)) := fun r i =>
      HitchinFormula.contMDiff_of_re_im (isSmoothFunction_frameCoeff (hX r)
        (contMDiff_complexStructure hF (hX r) (hc.1 t)) (hF.contMDiff_dual i))
    have h2 : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ fun m =>
        -(4 * Real.pi / ampleMultiple n d : ℂ) * squareCoeff Q Y hc t X i j m :=
      contMDiff_complex_mul contMDiff_const
        (contMDiff_finsetSum fun r _ => contMDiff_complex_mul (h1 r i) (h1 r j))
    exact ⟨Complex.reCLM.contMDiff.comp h2, Complex.imCLM.contMDiff.comp h2⟩
  isSmoothFunction i := by
    let := Q.charted
    let := Q.isManifold
    exact contMDiff_const.mul (hF.contMDiff_function i)
  form_eq := .of_forall fun q i v => by
    let := Q.charted
    let := Q.isManifold
    have h1 : Q.dproj q (W i q) = V i (Q.projIrr q) := hF.proj_lift i q
    have h2 : 2 * Real.pi * Q.form (Q.projIrr q) (V i (Q.projIrr q)) v =
      Q.dFunction (H i) (Q.projIrr q) v := hF.form_hamiltonian i (Q.projIrr q) v
    have h3 := ((ContinuousLinearMap.mul ℝ ℝ (2 * Real.pi)⁻¹).hasMFDerivAt.comp (Q.projIrr q)
      ((hF.contMDiff_function i).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h4 : Q.dFunction (fun m => (2 * Real.pi)⁻¹ * H i m) (Q.projIrr q) v =
      (2 * Real.pi)⁻¹ * Q.dFunction (H i) (Q.projIrr q) v :=
      congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L v) h3
    rw [h1, h4, ← h2, inv_mul_cancel_left₀ (by positivity)]
  isBivectorDecomposition := .of_forall fun q α Z => by
    let := Q.charted
    let := Q.isManifold
    obtain ⟨m, hm⟩ : ∃ m, Q.projIrr q = m := ⟨_, rfl⟩
    have h1 : ∀ i, Q.dproj q (W i q) = V i m := fun i => hm ▸ hF.proj_lift i q
    obtain ⟨J, hJ⟩ := exists_linearMap_complexStructure (Q := Q) (hc.1 t) m
    have hJJ : ∀ v, J (J v) = -v := fun v => by
      rw [hJ, hJ]
      exact (Q.complexStructureData (c t) (hc.1 t) m).2.1 v
    obtain ⟨η, hη⟩ : ∃ η : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] ℂ,
        ∀ v, η v = (Q.hitchinForm m v Z : ℂ) ∧
          η v = -(2 * Real.pi / ampleMultiple n d) * Q.form m v Z := by
      refine ⟨(Complex.ofRealCLM.comp (-(ampleMultiple n d : ℝ)⁻¹ •
        (curvatureMap Q m).flip Z)).toLinearMap, fun v => ?_⟩
      have h2 : (Complex.ofRealCLM.comp (-(ampleMultiple n d : ℝ)⁻¹ •
        (curvatureMap Q m).flip Z)).toLinearMap v =
          ((-(ampleMultiple n d : ℝ)⁻¹ * (2 * Real.pi * Q.form m v Z) : ℝ) : ℂ) := rfl
      rw [h2, hitchinForm_eq]
      push_cast
      constructor <;> ring
    have h2 : ∀ r, partOneZero J α (X r m) = ∑ i, frameCoeff Q
        (Q.complexStructure (c t) (hc.1 t)) (X r) (Y i) m * α (V i m) := fun r => by
      rw [funext hJ]
      exact partOneZero_eq_sum hF α.toLinearMap m
    have h3 : ∀ r, partOneZero J η (X r m) = ∑ i, frameCoeff Q
        (Q.complexStructure (c t) (hc.1 t)) (X r) (Y i) m * η (V i m) := fun r => by
      rw [funext hJ]
      exact partOneZero_eq_sum hF η m
    have h4 : Q.complexStructureVariation c hc t m Z = ∑ r, (Q.hitchinForm m (X r m) Z • X r m -
        Q.hitchinForm m (J (X r m)) Z • J (X r m)) := by
      simp only [hJ]
      exact isContractionOfSquares_iff.1 (hJ' m) Z
    have h5 : G m α (Q.formCovector m Z) =
        ∑ r, 2 * partOneZero J α (X r m) * partOneZero J η (X r m) := by
      refine ((hG m).contract α Z).trans ?_
      rw [← hJ, h4]
      simp only [map_sum, map_sub, map_smul, hJJ, Complex.real_smul, ← (hη _).1, partOneZero,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [map_neg]
      linear_combination (-1 / 2 * η (J (X r m)) * α (J (X r m))) * Complex.I_sq
    rw [hm, h5]
    simp only [h1, h2, h3, (hη _).2, squareCoeff, Finset.mul_sum, Finset.sum_mul]
    refine ((Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring))

/-- **Hitchin's operator** for a sum of squares and for a decomposition of his tensor with
Hamiltonian fields. -/
theorem hitchinOperatorValue_eq_of_frame {div : (irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n))) → irreducibleModuli g n d → ℝ}
    (hdiv : ∀ b : Fin q → irreducibleModuli g n d → ℝ, (∀ i, Q.IsSmoothFunction (b i)) →
      ∀ m, div (fun m => ∑ i, b i m • V i m) m = ∑ i, Q.dFunction (b i) m (V i m))
    {k : ℕ+} {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) {p : IrrTotal Q} {N : ℕ}
    {a : Fin N → Fin N → irreducibleModuli g n d → ℂ} {H' : Fin N → irreducibleModuli g n d → ℝ}
    {W' : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (h : HitchinFormula.IsHamiltonianDecomposition Q G p a H' W')
    {F F' : irreducibleModuli g n d → ℝ} (hFF : ∀ m, F' m = -F m)
    {f f' : irreducibleModuli g n d → ℂ} (hff : ∀ m, f' m = 2 * Complex.I * f m) :
    hitchinOperatorValue (Q.complexStructure (c t) (hc.1 t)) div Q.projIrr (Q.covAlong k)
        (k * ampleMultiple n d) n X (Q.dFunction F') f' s p =
      hitchinFormulaValue (Q.cov k) k (ricciConstant n d) (fun i j q => a i j (Q.projIrr q)) W'
        (fun j => (Q.dFunction F (Q.projIrr p) (Q.dproj p (W' j p)) : ℂ)) (f (Q.projIrr p)) s
          p := by
  let := Q.charted
  let := Q.isManifold
  rw [HitchinFormula.hitchinFormulaValue_eq h
    (isHamiltonianDecomposition_squareCoeff hF hX hJ' hG p) hs]
  have ha : (ampleMultiple n d : ℂ) ≠ 0 := by
    exact_mod_cast (pos_of_mul_pos_right (ampleMultiple_pos Q) zero_le_two).ne'
  have hJX := fun r => contMDiff_complexStructure hF (hX r) (hc.1 t)
  have hcs : ∀ r i, ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ fun p : IrrTotal Q =>
      frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (X r) (Y i) (Q.projIrr p) := fun r i =>
    (HitchinFormula.contMDiff_of_re_im (isSmoothFunction_frameCoeff (hX r) (hJX r)
      (hF.contMDiff_dual i))).comp Q.contMDiff_proj
  -- the second order terms
  have h1 : ∀ i j, fieldDeriv (W i) (fun q => -(4 * Real.pi / ampleMultiple n d) *
      squareCoeff Q Y hc t X i j (Q.projIrr q) * fieldDeriv (W j) s q) p =
        -(4 * Real.pi / ampleMultiple n d) * ∑ r, fieldDeriv (W i) (fun q =>
          frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (X r) (Y i) (Q.projIrr q) *
          frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (X r) (Y j) (Q.projIrr q) *
            fieldDeriv (W j) s q) p := fun i j => by
    have h2 : ∀ r, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q =>
        frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (X r) (Y i) (Q.projIrr q) *
          frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (X r) (Y j) (Q.projIrr q) *
            fieldDeriv (W j) s q) p := fun r =>
      (contMDiff_complex_mul (contMDiff_complex_mul (hcs r i) (hcs r j))
        (contMDiff_fieldDeriv hs.1 (hF.contMDiff_lift j))).mdifferentiableAt (by simp)
    rw [← fieldDeriv_sum (W i) _ h2]
    have h3 := fieldDeriv_mul (W i) (x := p) (f := fun _ => -(4 * Real.pi / ampleMultiple n d : ℂ))
      mdifferentiableAt_const ((contMDiff_finsetSum fun r (_ : r ∈ Finset.univ (α := Fin R)) =>
        contMDiff_complex_mul (contMDiff_complex_mul (hcs r i) (hcs r j))
          (contMDiff_fieldDeriv hs.1 (hF.contMDiff_lift j))).mdifferentiableAt (by simp))
    rw [fieldDeriv_const, zero_mul, add_zero] at h3
    refine Eq.trans ?_ h3
    simp only [squareCoeff, Finset.sum_mul, mul_assoc]
  -- the first order terms
  have h2 : ∀ r, partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (fun Z => (Q.dFunction F' (Q.projIrr p) Z : ℂ)) (X r (Q.projIrr p)) =
        -∑ i, frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (X r) (Y i) (Q.projIrr p) *
          Q.dFunction F (Q.projIrr p) (V i (Q.projIrr p)) := fun r => by
    obtain rfl : F' = -F := funext hFF
    have h3 : ∀ v, Q.dFunction (-F) (Q.projIrr p) v =
      -rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) F (Q.projIrr p) v := fun v =>
      congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L v)
        mfderiv_neg
    have h4 := partOneZero_eq_sum hF (J := Q.complexStructure (c t) (hc.1 t)) (X := X r)
      (Complex.ofRealCLM.comp (-rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) F (Q.projIrr p))).toLinearMap
      (Q.projIrr p)
    simp only [h3, ← Finset.sum_neg_distrib, ← mul_neg, ← Complex.ofReal_neg]
    exact h4
  have h3 : ∀ j, Q.dproj p (W j p) = V j (Q.projIrr p) := fun j => hF.proj_lift j p
  simp only [hitchinOperatorValue, hitchinFormulaValue, hitchinCombination,
    partOneZero_partOneZero hF (hX _) (hJX _) hdiv hs]
  simp only [h2, h3, cov_frame hF, h1, partOneZero_covAlong hF hs]
  have e1 : ∀ D : Fin R → Fin q → Fin q → ℂ, ∑ i, ∑ j, -(4 * Real.pi / ampleMultiple n d : ℂ) *
      ∑ r, D r i j = -(4 * Real.pi / ampleMultiple n d) * ∑ r, ∑ i, ∑ j, D r i j := fun D => by
    simp only [← Finset.mul_sum]
    exact congrArg _ ((Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm)
  have e2 : ∑ i, ∑ j, -(4 * Real.pi / ampleMultiple n d : ℂ) *
      squareCoeff Q Y hc t X i j (Q.projIrr p) *
        (Q.dFunction F (Q.projIrr p) (V j (Q.projIrr p)) : ℂ) * fieldDeriv (W i) s p =
      -(4 * Real.pi / ampleMultiple n d) * ∑ r,
        (∑ i, frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (X r) (Y i) (Q.projIrr p) *
          Q.dFunction F (Q.projIrr p) (V i (Q.projIrr p))) *
        ∑ i, frameCoeff Q (Q.complexStructure (c t) (hc.1 t)) (X r) (Y i) (Q.projIrr p) *
          fieldDeriv (W i) s p := by
    simp only [squareCoeff, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring))
  have hk : (k : ℂ) + ricciConstant n d ≠ 0 := by
    exact_mod_cast (Nat.add_pos_left k.pos _).ne'
  have hn : (n : ℂ) = ampleMultiple n d * ricciConstant n d := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left n d.val)).symm
  rw [e1, e2, hff, Nat.cast_mul, hn]
  simp only [neg_mul _ (Finset.sum _ _), Finset.sum_neg_distrib]
  exact combination_eq ha hk _ _ _ _

end Squares

end FurtherNotions.ExplicitFormula

end
