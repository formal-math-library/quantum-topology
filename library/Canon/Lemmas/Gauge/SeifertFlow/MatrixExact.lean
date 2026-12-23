/-
The complex of matrices at an irreducible flat connection.
-/
import Canon.Lemmas.Gauge.Irreducible
import Canon.Lemmas.Gauge.SeifertFlow.MatrixDouble
import Canon.Lemmas.Gauge.TwistedSignature.MetricIndependence

/-!
# Matrices at an irreducible flat connection

The complex of the matrices twisted by a connection on both sides consists of two copies of that
of the quaternions, and each of these of the trivial real complex and that of the connection. So
closed one-forms are exact if neither the connection nor the trivial one has first cohomology,
and parallel functions are constant scalars if the connection is irreducible.

## Main results

* `Gauge.SeifertFlow.exists_eq_twistedExtDeriv_matrixPair`: exactness in degree one.
* `Gauge.SeifertFlow.exists_scalar_of_twistedExtDeriv_matrixPair`: the parallel functions.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W W₁ W₂ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W₁]
  [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  {Φ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
  {Φ₁ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W₁ →L[ℝ] W₁)}
  {Φ₂ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W₂ →L[ℝ] W₂)}

/-- A constant linear map that intertwines the coefficients commutes with the derivatives. -/
theorem twistedExtDeriv_compForm_const (L : W →L[ℝ] W₁)
    (h : ∀ (x : M) (v : TangentSpace I x) (w : W), Φ₁ x ![v] (L w) = L (Φ x ![v] w))
    {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] W} (hη : Manifold.IsSmoothForm I η) :
    twistedExtDeriv Φ₁ (compForm (fun _ : M => L) k η) =
      compForm (fun _ : M => L) (k + 1) (twistedExtDeriv Φ η) :=
  twistedExtDeriv_compForm contMDiff_const (fun x v w => by
    rw [mfderiv_const]
    exact (add_zero _).trans (h x v w)) hη

/-- A complex that splits into exact ones is exact in degree one. -/
theorem exists_eq_twistedExtDeriv_of_parts (L₁ : W →L[ℝ] W₁) (L₂ : W →L[ℝ] W₂)
    (P₁ : W₁ →L[ℝ] W) (P₂ : W₂ →L[ℝ] W) (hsum : ∀ w, P₁ (L₁ w) + P₂ (L₂ w) = w)
    (hL₁ : ∀ (x : M) (v : TangentSpace I x) (w : W), Φ₁ x ![v] (L₁ w) = L₁ (Φ x ![v] w))
    (hL₂ : ∀ (x : M) (v : TangentSpace I x) (w : W), Φ₂ x ![v] (L₂ w) = L₂ (Φ x ![v] w))
    (hP₁ : ∀ (x : M) (v : TangentSpace I x) (w : W₁), Φ x ![v] (P₁ w) = P₁ (Φ₁ x ![v] w))
    (hP₂ : ∀ (x : M) (v : TangentSpace I x) (w : W₂), Φ x ![v] (P₂ w) = P₂ (Φ₂ x ![v] w))
    (h₁ : ∀ a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W₁, Manifold.IsSmoothForm I a →
      twistedExtDeriv Φ₁ a = 0 → ∃ f, Manifold.IsSmoothForm I f ∧ a = twistedExtDeriv Φ₁ f)
    (h₂ : ∀ a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W₂, Manifold.IsSmoothForm I a →
      twistedExtDeriv Φ₂ a = 0 → ∃ f, Manifold.IsSmoothForm I f ∧ a = twistedExtDeriv Φ₂ f)
    {a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W} (ha : Manifold.IsSmoothForm I a)
    (hda : twistedExtDeriv Φ a = 0) :
    ∃ f, Manifold.IsSmoothForm I f ∧ a = twistedExtDeriv Φ f := by
  obtain ⟨f₁, hf₁, he₁⟩ := h₁ (compForm (fun _ : M => L₁) 1 a)
    (Manifold.IsSmoothForm.clm_comp contMDiff_const ha)
    (by rw [twistedExtDeriv_compForm_const L₁ hL₁ ha, hda, map_zero])
  obtain ⟨f₂, hf₂, he₂⟩ := h₂ (compForm (fun _ : M => L₂) 1 a)
    (Manifold.IsSmoothForm.clm_comp contMDiff_const ha)
    (by rw [twistedExtDeriv_compForm_const L₂ hL₂ ha, hda, map_zero])
  have hs₁ : Manifold.IsSmoothForm I (compForm (fun _ : M => P₁) 0 f₁) :=
    Manifold.IsSmoothForm.clm_comp contMDiff_const hf₁
  have hs₂ : Manifold.IsSmoothForm I (compForm (fun _ : M => P₂) 0 f₂) :=
    Manifold.IsSmoothForm.clm_comp contMDiff_const hf₂
  have hadd : twistedExtDeriv Φ (compForm (fun _ : M => P₁) 0 f₁ + compForm (fun _ : M => P₂) 0 f₂)
      = twistedExtDeriv Φ (compForm (fun _ : M => P₁) 0 f₁) +
        twistedExtDeriv Φ (compForm (fun _ : M => P₂) 0 f₂) :=
    (twistedExtDerivLinear Φ 0).map_add ⟨_, hs₁⟩ ⟨_, hs₂⟩
  refine ⟨_, hs₁.add hs₂, ?_⟩
  rw [hadd, twistedExtDeriv_compForm_const P₁ hP₁ hf₁, twistedExtDeriv_compForm_const P₂ hP₂ hf₂,
    ← he₁, ← he₂]
  funext x
  ext v
  exact (hsum _).symm

end Gauge

namespace Gauge.SeifertFlow

open Quaternion (imaginaryPart imaginaryProjection realPartCLM)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}

/-- The parts of values turn the coefficient of a connection into that on quaternions. -/
theorem valuePart_matrixPair_connection (L : MatrixValues →L[ℝ] ℍ[ℝ])
    (hL : Turns (fun _ : M => L)
      (matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A)).1
      (pairForm (quaternionForm A) (quaternionForm A))) (x : M) (v : TangentSpace (𝓡 3) x)
    (w : MatrixValues) :
    pairForm (quaternionForm A) (quaternionForm A) x ![v] (L w) =
      L ((matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A)).1 x ![v] w) := by
  have h := hL x v w
  rw [mfderiv_const] at h
  exact (add_zero _).symm.trans h

/-- The real values intertwine the coefficient of a connection with that on quaternions. -/
theorem matrixPair_connection_realValue (x : M) (v : TangentSpace (𝓡 3) x) (q : ℍ[ℝ]) :
    (matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A)).1 x ![v] (realValue q) =
      realValue (pairForm (quaternionForm A) (quaternionForm A) x ![v] q) :=
  valueMatrix.injective <| by
    rw [valueMatrix_realValue, coe_matrixPair, valueMatrix_matrixPairForm, valueMatrix_realValue,
      pairForm_apply, map_sub, map_mul, map_mul, toMatrix_quaternionForm]
    rfl

/-- The imaginary values intertwine the coefficient of a connection with that on quaternions. -/
theorem matrixPair_connection_imValue (x : M) (v : TangentSpace (𝓡 3) x) (q : ℍ[ℝ]) :
    (matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A)).1 x ![v] (imValue q) =
      imValue (pairForm (quaternionForm A) (quaternionForm A) x ![v] q) := by
  rw [imValue, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← matrixPair_connection_realValue x v q, coe_matrixPair]
  exact matrixPairForm_mulLeft (connectionMatrixForm A) (connectionMatrixForm A)
    (fun x v => by simp) x ![v] _

/-- The coefficient of a connection on quaternions kills the real part and keeps the imaginary. -/
theorem pairForm_connection_parts (x : M) (v : TangentSpace (𝓡 3) x) :
    (∀ q : ℍ[ℝ], (0 : ℝ →L[ℝ] ℝ) (realPartCLM q) =
      realPartCLM (pairForm (quaternionForm A) (quaternionForm A) x ![v] q)) ∧
    (∀ q, adjointForm A x ![v] (imaginaryProjection q) =
      imaginaryProjection (pairForm (quaternionForm A) (quaternionForm A) x ![v] q)) ∧
    (∀ r : ℝ, pairForm (quaternionForm A) (quaternionForm A) x ![v] (r : ℍ[ℝ]) = 0) ∧
    ∀ w : imaginaryPart, pairForm (quaternionForm A) (quaternionForm A) x ![v] (w : ℍ[ℝ]) =
      (adjointForm A x ![v] w : ℍ[ℝ]) := by
  have hre : ∀ q, (pairForm (quaternionForm A) (quaternionForm A) x ![v] q).re = 0 := fun q => by
    change (quaternionForm A x ![v] * q - q * quaternionForm A x ![v]).re = 0
    simp only [Quaternion.re_sub, Quaternion.re_mul]
    ring
  refine ⟨fun q => (hre q).symm, fun q => Subtype.ext ?_, fun r => ?_,
    fun w => (coe_adjointForm_apply x ![v] w).symm⟩
  · rw [coe_adjointForm_apply, Quaternion.imaginaryProjection_apply _ (hre q), pairForm_apply,
      pairForm_apply]
    change quaternionForm A x ![v] * (q - q.re • (1 : ℍ[ℝ])) -
      (q - q.re • (1 : ℍ[ℝ])) * quaternionForm A x ![v] = _
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    abel
  · rw [pairForm_apply, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, sub_self]

/-- **Exactness.** The closed one-forms of matrices twisted by an irreducible flat connection on
both sides are exact, if neither it nor the trivial connection has first cohomology. -/
theorem exists_eq_twistedExtDeriv_matrixPair (hA : A.IsFlat)
    (h1 : Subsingleton (A.twistedCohomology 1))
    (h0 : Subsingleton (((0 : ℝ) • A).twistedCohomology 1))
    {a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] MatrixValues}
    (ha : Manifold.IsSmoothForm (𝓡 3) a)
    (hda : twistedExtDeriv
      (matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A)).1 a = 0) :
    ∃ f, Manifold.IsSmoothForm (𝓡 3) f ∧ a = twistedExtDeriv
      (matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A)).1 f := by
  have hz := isExactAtOne_adjointForm (isFlat_zero_smul A) h0
  have e0 : adjointForm ((0 : ℝ) • A) = 0 := by
    have hp : pairForm (quaternionForm ((0 : ℝ) • A)) (quaternionForm ((0 : ℝ) • A)) = 0 := by
      rw [← segment_quaternionForm, zero_add, sub_zero]
      funext x
      ext v q : 2
      exact zero_smul ℝ _
    rw [adjointForm, hp, map_zero]
  rw [e0] at hz
  -- a point of the imaginary quaternions spans a copy of the real complex
  let i₀ : imaginaryPart := ⟨⟨0, 1, 0, 0⟩, rfl⟩
  let j : ℝ →L[ℝ] imaginaryPart := (ContinuousLinearMap.id ℝ ℝ).smulRight i₀
  let p : imaginaryPart →L[ℝ] ℝ := (innerSL ℝ i₀)
  have hp : ∀ r, p (j r) = r := fun r => by
    change inner ℝ i₀ (r • i₀) = r
    rw [inner_smul_right, real_inner_self_eq_norm_mul_norm, Submodule.coe_norm]
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    norm_num [i₀]
  have hreal : ∀ b : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 3) b →
      twistedExtDeriv (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (ℝ →L[ℝ] ℝ)) b = 0 →
      ∃ f, Manifold.IsSmoothForm (𝓡 3) f ∧ b = twistedExtDeriv 0 f := fun b hb hdb =>
    exists_eq_twistedExtDeriv_of_parts (Φ₁ := 0) (Φ₂ := 0) j (0 : ℝ →L[ℝ] imaginaryPart) p 0
      (fun r => by rw [hp, zero_apply, add_zero])
      (fun _ _ _ => (map_zero j).symm) (fun _ _ _ => rfl) (fun _ _ _ => (map_zero p).symm)
      (fun _ _ _ => rfl) hz.2 hz.2 hb hdb
  have hquat : ∀ b : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℍ[ℝ],
      Manifold.IsSmoothForm (𝓡 3) b →
      twistedExtDeriv (pairForm (quaternionForm A) (quaternionForm A)) b = 0 →
      ∃ f, Manifold.IsSmoothForm (𝓡 3) f ∧
        b = twistedExtDeriv (pairForm (quaternionForm A) (quaternionForm A)) f := fun b hb hdb =>
    exists_eq_twistedExtDeriv_of_parts (Φ₁ := 0) (Φ₂ := adjointForm A) realPartCLM
      imaginaryProjection ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ]))
      imaginaryPart.subtypeL
      (fun q => by
        change q.re • (1 : ℍ[ℝ]) + (q - q.re • (1 : ℍ[ℝ])) = q
        abel)
      (fun x v q => (pairForm_connection_parts x v).1 q)
      (fun x v q => (pairForm_connection_parts x v).2.1 q)
      (fun x v r => by
        refine Eq.trans ?_ (map_zero ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ]))).symm
        have h := (pairForm_connection_parts (A := A) x v).2.2.1 r
        rwa [← mul_one ((r : ℍ[ℝ])), Quaternion.coe_mul_eq_smul] at h)
      (fun x v w => (pairForm_connection_parts x v).2.2.2 w) hreal
      (isExactAtOne_adjointForm hA h1).2 hb hdb
  exact exists_eq_twistedExtDeriv_of_parts valueRePart valueImPart realValue imValue
    realValue_add_imValue
    (valuePart_matrixPair_connection _ (turns_valueRePart_valueImPart A).1)
    (valuePart_matrixPair_connection _ (turns_valueRePart_valueImPart A).2)
    matrixPair_connection_realValue matrixPair_connection_imValue hquat hquat ha hda

/-- The parallel functions of quaternions twisted by an irreducible connection are real
constants. -/
theorem exists_coe_of_twistedExtDeriv_pairForm [PreconnectedSpace M] (hA : A.IsIrreducible)
    {f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] ℍ[ℝ]}
    (hf : Manifold.IsSmoothForm (𝓡 3) f)
    (hdf : twistedExtDeriv (pairForm (quaternionForm A) (quaternionForm A)) f = 0) :
    ∃ r : ℝ, ∀ x, f x ![] = (r : ℍ[ℝ]) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => hM.elim x⟩
  have hr : Manifold.IsSmoothForm (𝓡 3) (compForm (fun _ : M => realPartCLM) 0 f) :=
    Manifold.IsSmoothForm.clm_comp contMDiff_const hf
  have hdr : Manifold.extDeriv (𝓡 3) (compForm (fun _ : M => realPartCLM) 0 f) = 0 := by
    have h := twistedExtDeriv_compForm_const
      (Φ₁ := (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (ℝ →L[ℝ] ℝ))) realPartCLM
      (fun x v q => (pairForm_connection_parts (A := A) x v).1 q) hf
    rw [hdf, map_zero, twistedExtDeriv] at h
    funext x
    ext u
    have h' := congrArg (fun F => F x u) h
    simpa [Manifold.wedgeOne_apply] using h'
  have him : compForm (fun _ : M => imaginaryProjection) 0 f = 0 := by
    have := (Connection.isIrreducible_su2_iff_subsingleton A).1 hA
    set g := compForm (fun _ : M => imaginaryProjection) 0 f with hg
    have hgs : Manifold.IsSmoothForm (𝓡 3) g :=
      Manifold.IsSmoothForm.clm_comp contMDiff_const hf
    have hgd : twistedExtDeriv (adjointForm A) g = 0 := by
      rw [hg, twistedExtDeriv_compForm_const imaginaryProjection
        (fun x v q => (pairForm_connection_parts x v).2.1 q) hf, hdf, map_zero]
    have hmem : compForm (fun _ : M => Quaternion.imaginaryToMatrix) 0 g ∈
        lieAlgebraForms (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0 :=
      ⟨Manifold.IsSmoothForm.clm_comp contMDiff_const hgs,
        fun x v => Quaternion.range_imaginaryToMatrix.le ⟨g x v, rfl⟩⟩
    have hker : (⟨_, hmem⟩ : lieAlgebraForms (𝓡 3) M _ 0) ∈
        LinearMap.ker (A.covariantExtDerivLinear 0) := by
      change A.covariantExtDeriv (compForm (fun _ : M => Quaternion.imaginaryToMatrix) 0 g) = 0
      rw [covariantExtDeriv_compForm imaginaryToMatrix_adjointForm hgs, hgd, map_zero]
    have h := (Submodule.Quotient.mk_eq_zero _).mp
      (Subsingleton.elim (α := A.twistedCohomology 0) (Submodule.Quotient.mk ⟨⟨_, hmem⟩, hker⟩) 0)
    have h0 : compForm (fun _ : M => Quaternion.imaginaryToMatrix) 0 g = 0 :=
      (Submodule.mem_bot ℝ).mp h
    rw [← compForm_compForm (P := fun _ : M => Quaternion.ofMatrixImaginary)
      (fun _ => Quaternion.ofMatrixImaginary_imaginaryToMatrix) g, h0, map_zero]
  refine ⟨(f x₀ ![]).re, fun x => ?_⟩
  have h1 : (f x ![]).re = (f x₀ ![]).re := Manifold.eq_of_extDeriv_eq_zero hr hdr x x₀
  have h2 : (f x ![] - (f x ![]).re • (1 : ℍ[ℝ]) : ℍ[ℝ]) = 0 :=
    congrArg Subtype.val (congrArg (fun F => F x ![]) him)
  rw [sub_eq_zero] at h2
  rw [h2, h1, ← Quaternion.coe_mul_eq_smul, mul_one]

/-- **The parallel functions.** Those of matrices twisted by an irreducible connection on both
sides are constant scalar matrices. -/
theorem exists_scalar_of_twistedExtDeriv_matrixPair [PreconnectedSpace M] (hA : A.IsIrreducible)
    {f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] MatrixValues}
    (hf : Manifold.IsSmoothForm (𝓡 3) f)
    (hdf : twistedExtDeriv
      (matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A)).1 f = 0) :
    ∃ c : MatrixValues, (∃ z : ℂ, valueMatrix c = z • 1) ∧ ∀ x, f x ![] = c := by
  have hpart : ∀ L : MatrixValues →L[ℝ] ℍ[ℝ],
      (∀ x v w, pairForm (quaternionForm A) (quaternionForm A) x ![v] (L w) =
        L ((matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A)).1 x ![v] w)) →
      ∃ r : ℝ, ∀ x, L (f x ![]) = (r : ℍ[ℝ]) := fun L hL =>
    exists_coe_of_twistedExtDeriv_pairForm hA
      (f := compForm (fun _ : M => L) 0 f) (Manifold.IsSmoothForm.clm_comp contMDiff_const hf)
      (by rw [twistedExtDeriv_compForm_const L hL hf, hdf, map_zero])
  obtain ⟨r, hr⟩ := hpart valueRePart
    (valuePart_matrixPair_connection _ (turns_valueRePart_valueImPart A).1)
  obtain ⟨s, hs⟩ := hpart valueImPart
    (valuePart_matrixPair_connection _ (turns_valueRePart_valueImPart A).2)
  have hcoe : ∀ t : ℝ, Quaternion.toMatrix (t : ℍ[ℝ]) = (t : ℂ) • 1 := fun t => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Quaternion.toMatrix_apply]
  refine ⟨realValue (r : ℍ[ℝ]) + imValue (s : ℍ[ℝ]), ⟨r + Complex.I * s, ?_⟩, fun x => ?_⟩
  · rw [map_add, imValue, ContinuousLinearMap.comp_apply, valueMatrix_mulLeft,
      valueMatrix_realValue, valueMatrix_realValue, hcoe, hcoe, smul_mul_assoc, one_mul, smul_smul,
      ← add_smul]
  · rw [← hr x, ← hs x]
    exact (realValue_add_imValue _).symm

end Gauge.SeifertFlow

end
