/-
The variation of the connection form of a Hamiltonian frame.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.FrameChart
import Canon.Lemmas.FurtherTheory.Faithful.Operator.ParameterDerivative
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Variation

/-!
# The variation of the connection form of a Hamiltonian frame

Along a family of Kähler structures with one symplectic form the curvature of the connection form of
a Hamiltonian frame changes by the derivative of a one-form, made of the matrix of the projections
on the vectors of type `(1, 0)`.  So the variation of the connection form and this one-form give a
closed one-form.

## Main definitions

* `FurtherTheory.Faithful.IsHamiltonianFamily`: families of complex structures and densities on a
  manifold with a Hamiltonian frame.

## Main results

* `FurtherTheory.Faithful.IsHamiltonianFamily.sum_deriv_variation`: the closed one-form.
-/

open Filter Matrix QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

section Matrix

variable {ι : Type*} [Fintype ι] {A B : ℝ → Matrix ι ι ℂ} {A' B' : Matrix ι ι ℂ} {t : ℝ}

/-- The derivative of a product of matrices. -/
theorem hasDerivAt_matrix_mul (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) t) (i j : ι) :
    HasDerivAt (fun t => (A t * B t) i j) ((A' * B t + A t * B') i j) t := by
  simp only [mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hA i k).mul (hB k j)

/-- The derivative of the trace of a matrix. -/
theorem hasDerivAt_matrix_trace (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t) :
    HasDerivAt (fun t => (A t).trace) A'.trace t :=
  HasDerivAt.fun_sum fun i _ => hA i i

/-- The product of matrices of smooth functions. -/
theorem contMDiff_matrix_mul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {F G : X → Matrix ι ι ℂ} (hF : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => F x i j)
    (hG : ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => G x i j) (i j : ι) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (F x * G x) i j := by
  simp only [mul_apply]
  exact contMDiff_finsetSum fun k _ => contMDiff_complex_mul (hF i k) (hG k j)

end Matrix

/-- The part of type `(1, 0)` of a form depends smoothly on its values. -/
theorem contDiff_half_sub :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (2⁻¹ * ((p.1 : ℂ) + -Complex.I * (p.2 : ℂ)) : ℂ) :=
  contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))

variable {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] {ι : Type*}

section Defs

variable (Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (H : ι → M → ℝ)
  (Y : ι → M → EuclideanSpace ℝ (Fin m))
  (J : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (x : M)

/-- The matrix of the projection on the vectors of type `(1, 0)`, in a Hamiltonian frame. -/
def projMatrix : Matrix ι ι ℂ :=
  of fun i j => complexPart (J x) (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x) (Y j x)

/-- The matrix of an endomorphism of the tangent space, in a Hamiltonian frame. -/
def endMatrix : Matrix ι ι ℂ := of fun i j => (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (J x (Y j x)) : ℂ)

/-- The contractions of the projections of the dual fields with the two-form `Ω`. -/
def projForm (i j : ι) : ℂ := complexPart (J x) (fun v => Ω x v (Y j x)) (Y i x)

/-- The contractions of the images of the dual fields with the two-form `Ω`. -/
def endForm (i j : ι) : ℂ := (Ω x (J x (Y i x)) (Y j x) : ℂ)

end Defs

variable [Fintype ι] [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ P] {T : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]

section Forms

variable (Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (H : ι → M → ℝ)
  (X Y : ι → M → EuclideanSpace ℝ (Fin m))
  (J J' : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (φ φ' : M → ℝ)

/-- The coefficients of the connection form of a Hamiltonian frame. -/
def connForm (i : ι) (x : M) : ℂ := frameDiv X φ (fun j x => projForm Ω Y J x i j) x

/-- The derivatives of the coefficients of the connection form along a family of complex
structures and functions with the derivatives `J'` and `φ'`. -/
def connVariation (i : ι) (x : M) : ℂ :=
  -(Complex.I / 2) * frameDiv X φ (fun j x => endForm Ω Y J' x i j) x +
    ∑ j, (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) φ' x (X j x) : ℂ) * projForm Ω Y J x i j

/-- The commutator of the matrix of the projection with its derivative. -/
def projVariation (x : M) : Matrix ι ι ℂ :=
  projMatrix H Y J x * (-(Complex.I / 2)) • endMatrix H Y J' x -
    (-(Complex.I / 2)) • endMatrix H Y J' x * projMatrix H Y J x

end Forms

/-- A family of almost complex structures `J y` and of functions `φ y` on a manifold with a
Hamiltonian frame, with the derivatives `J'` and `φ'` in the direction `e` of the parameter. -/
structure IsHamiltonianFamily (π : P → M) (θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ)
    (Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (H : ι → M → ℝ)
    (X Y : ι → M → EuclideanSpace ℝ (Fin m)) (W : ι → Π p : P, TangentSpace (𝓡 n) p)
    (J J' : T → M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (φ φ' : T → M → ℝ)
    (e : T) : Prop where
  frame : IsHamiltonianFrame π θ Ω H X Y W
  contMDiff_form : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun x => Ω x (Y i x) (Y j x)
  contMDiff_complexStructure : ∀ i j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞
    fun q : T × M => rawDeriv (𝓡 m) 𝓘(ℝ) (H j) q.2 (J q.1 q.2 (Y i q.2))
  contMDiff_variation : ∀ i j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞
    fun q : T × M => rawDeriv (𝓡 m) 𝓘(ℝ) (H j) q.2 (J' q.1 q.2 (Y i q.2))
  contMDiff_density : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞ fun q : T × M => φ q.1 q.2
  contMDiff_deriv_density : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞ fun q : T × M => φ' q.1 q.2
  isLinearMap : ∀ y x, IsLinearMap ℝ (J y x)
  sq : ∀ y x v, J y x (J y x v) = -v
  hasDerivAt_complexStructure : ∀ y x v,
    HasDerivAt (fun τ : ℝ => J (y + τ • e) x v) (J' y x v) 0
  hasDerivAt_density : ∀ y x, HasDerivAt (fun τ : ℝ => φ (y + τ • e) x) (φ' y x) 0

namespace IsHamiltonianFamily

variable {r : ℝ → P → P} {π : P → M} {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}
  {J J' : T → M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {φ φ' : T → M → ℝ} {e : T}
  (h : IsHamiltonianFamily π θ Ω H X Y W J J' φ φ' e)

include h

/-- The contractions with the two-form are smooth. -/
theorem contMDiff_form_family {K : T → M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hK : ∀ i j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞
      fun q : T × M => rawDeriv (𝓡 m) 𝓘(ℝ) (H j) q.2 (K q.1 q.2 (Y i q.2))) (i j : ι) :
    ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞
      fun q : T × M => Ω q.2 (K q.1 q.2 (Y i q.2)) (Y j q.2) := by
  refine (contMDiff_finsetSum (t := Finset.univ) fun a _ =>
    (hK i a).mul ((h.contMDiff_form a j).comp contMDiff_snd)).congr fun q => ?_
  conv_lhs => rw [← h.frame.sum_smul_dual q.2 (K q.1 q.2 (Y i q.2))]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rfl

/-- The matrices of the projections are smooth. -/
theorem contMDiff_projMatrix (i j : ι) : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
    fun q : T × M => projMatrix H Y (J q.1) q.2 i j :=
  contDiff_half_sub.comp_contMDiff (((contMDiff_mfderiv_apply (h.frame.contMDiff_function i)
    (h.frame.contMDiff_dual j)).comp contMDiff_snd).prodMk_space (h.contMDiff_complexStructure j i))

/-- The contractions of the projections are smooth. -/
theorem contMDiff_projForm (i j : ι) : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
    fun q : T × M => projForm Ω Y (J q.1) q.2 i j :=
  contDiff_half_sub.comp_contMDiff (((h.contMDiff_form i j).comp contMDiff_snd).prodMk_space
    (h.contMDiff_form_family h.contMDiff_complexStructure i j))

/-- The matrices of the variations are smooth. -/
theorem contMDiff_endMatrix (i j : ι) : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
    fun q : T × M => endMatrix H Y (J' q.1) q.2 i j :=
  Complex.ofRealCLM.contDiff.comp_contMDiff (h.contMDiff_variation j i)

/-- The contractions of the variations are smooth. -/
theorem contMDiff_endForm (i j : ι) : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
    fun q : T × M => endForm Ω Y (J' q.1) q.2 i j :=
  Complex.ofRealCLM.contDiff.comp_contMDiff (h.contMDiff_form_family h.contMDiff_variation i j)

omit [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ P] [Fintype ι] h in
/-- The derivative of the part of type `(1, 0)` of a form. -/
theorem hasDerivAt_complexPart {J : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {J' v : EuclideanSpace ℝ (Fin m)} (hJ : HasDerivAt (fun τ => J τ v) J' 0)
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    HasDerivAt (fun τ => complexPart (J τ) L v) (-(Complex.I / 2) * (L J' : ℂ)) 0 := by
  have h1 := ((L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hJ).ofReal_comp.const_mul
    (-Complex.I)).const_add (L v : ℂ) |>.const_mul (2⁻¹ : ℂ)
  refine h1.congr_deriv ?_
  ring

/-- The derivative of the matrix of the projections. -/
theorem hasDerivAt_projMatrix (y : T) (x : M) (i j : ι) :
    HasDerivAt (fun τ : ℝ => projMatrix H Y (J (y + τ • e)) x i j)
      (-(Complex.I / 2) * endMatrix H Y (J' y) x i j) 0 :=
  hasDerivAt_complexPart (J := fun τ => J (y + τ • e) x) (h.hasDerivAt_complexStructure y x _)
    (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x)

/-- The derivative of the contractions of the projections. -/
theorem hasDerivAt_projForm (y : T) (x : M) (i j : ι) :
    HasDerivAt (fun τ : ℝ => projForm Ω Y (J (y + τ • e)) x i j)
      (-(Complex.I / 2) * endForm Ω Y (J' y) x i j) 0 :=
  hasDerivAt_complexPart (J := fun τ => J (y + τ • e) x) (h.hasDerivAt_complexStructure y x _)
    ((Ω x).flip (Y j x))

/-- The divergences of a smooth family of fields are smooth. -/
theorem contMDiff_frameDiv {z : ι → T → M → ℂ}
    (hz : ∀ j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞ fun q : T × M => z j q.1 q.2) :
    ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
      fun q : T × M => frameDiv X (φ q.1) (fun j => z j q.1) q.2 :=
  contMDiff_finsetSum fun j _ =>
    (contMDiff_mfderiv_family (P := T) (I := 𝓡 m) (hz j) (h.frame.contMDiff_hamiltonian j)).add
      (contMDiff_complex_mul (Complex.ofRealCLM.contDiff.comp_contMDiff (contMDiff_mfderiv_family
        (P := T) (I := 𝓡 m) h.contMDiff_density (h.frame.contMDiff_hamiltonian j))) (hz j))

/-- The derivative in the parameter of the divergences of a smooth family of fields. -/
theorem hasDerivAt_frameDiv {z : ι → T → M → ℂ}
    (hz : ∀ j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞ fun q : T × M => z j q.1 q.2) {y : T}
    {z' : ι → M → ℂ} (hz's : ∀ j, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ (z' j))
    (hz' : ∀ j x, HasDerivAt (fun τ : ℝ => z j (y + τ • e) x) (z' j x) 0) (x : M) :
    HasDerivAt (fun τ : ℝ => frameDiv X (φ (y + τ • e)) (fun j => z j (y + τ • e)) x)
      (frameDiv X (φ y) z' x +
        ∑ j, (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (φ' y) x (X j x) : ℂ) * z j y x) 0 := by
  have hφ' : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (φ' y) :=
    h.contMDiff_deriv_density.comp (contMDiff_const.prodMk contMDiff_id)
  rw [frameDiv, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1 := hasDerivAt_rawDeriv_family (hz j) y e (hz' j) ((hz's j).mdifferentiableAt (by simp))
    (x := x) (X j x)
  have h2 := hasDerivAt_rawDeriv_family h.contMDiff_density y e (h.hasDerivAt_density y)
    (hφ'.mdifferentiableAt (by simp)) (x := x) (X j x)
  refine (h1.add (h2.ofReal_comp.mul (hz' j x))).congr_deriv ?_
  simp only [zero_smul, add_zero]
  ring

/-- The matrices of the projections are idempotent. -/
theorem projMatrix_mul_self (y : T) (x : M) :
    projMatrix H Y (J y) x * projMatrix H Y (J y) x = projMatrix H Y (J y) x := by
  obtain ⟨K, hK⟩ : ∃ K : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ v, K v = J y x v := ⟨(h.isLinearMap y x).mk' _, fun _ => rfl⟩
  have h1 : ∀ (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) i u,
      ∑ j, (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (L (Y j x)) : ℂ) *
        (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H j) x u : ℂ) = (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (L u) : ℂ) :=
    fun L i u => by
      conv_rhs => rw [← h.frame.sum_smul_dual x u]
      simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  ext i k
  have e1 := h1 .id i (Y k x)
  have e2 := h1 .id i (K (Y k x))
  have e3 := h1 K i (Y k x)
  have e4 := h1 K i (K (Y k x))
  have e5 : K (K (Y k x)) = -Y k x := by rw [hK, hK, h.sq]
  rw [e5, map_neg, Complex.ofReal_neg] at e4
  simp only [LinearMap.id_apply, hK] at e1 e2 e3 e4
  have h2 : (projMatrix H Y (J y) x * projMatrix H Y (J y) x) i k = 4⁻¹ *
      (∑ j, (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (Y j x) : ℂ) *
        (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H j) x (Y k x) : ℂ) - Complex.I *
      ∑ j, (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (Y j x) : ℂ) *
        (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H j) x (J y x (Y k x)) : ℂ) - Complex.I *
      ∑ j, (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (J y x (Y j x)) : ℂ) *
        (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H j) x (Y k x) : ℂ) -
      ∑ j, (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (J y x (Y j x)) : ℂ) *
        (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H j) x (J y x (Y k x)) : ℂ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [projMatrix, complexPart, of_apply]
    linear_combination (4⁻¹ * (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (J y x (Y j x)) : ℂ) *
      (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H j) x (J y x (Y k x)) : ℂ)) * Complex.I_mul_I
  rw [h2, e1, e2, e3, e4]
  simp only [projMatrix, complexPart, of_apply]
  ring

/-- The derivatives of the coefficients of the connection form are smooth. -/
theorem contMDiff_connVariation (i : ι) : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
    fun q : T × M => connVariation Ω X Y (J q.1) (J' q.1) (φ q.1) (φ' q.1) i q.2 :=
  (contMDiff_complex_mul contMDiff_const (h.contMDiff_frameDiv
    (z := fun j y x => endForm Ω Y (J' y) x i j) (h.contMDiff_endForm i))).add
      (contMDiff_finsetSum fun j _ => contMDiff_complex_mul
        (Complex.ofRealCLM.contDiff.comp_contMDiff (contMDiff_mfderiv_family (P := T) (I := 𝓡 m)
          h.contMDiff_deriv_density (h.frame.contMDiff_hamiltonian j))) (h.contMDiff_projForm i j))

/-- The derivative of the coefficients of the connection form. -/
theorem hasDerivAt_connForm (y : T) (i : ι) (x : M) :
    HasDerivAt (fun τ : ℝ => connForm Ω X Y (J (y + τ • e)) (φ (y + τ • e)) i x)
      (connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i x) 0 := by
  have hs : ∀ j, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ fun x => endForm Ω Y (J' y) x i j := fun j =>
    (h.contMDiff_endForm i j).comp (contMDiff_const.prodMk contMDiff_id)
  refine (h.hasDerivAt_frameDiv (z := fun j y x => projForm Ω Y (J y) x i j)
    (h.contMDiff_projForm i) (y := y) (z' := fun j x => -(Complex.I / 2) * endForm Ω Y (J' y) x i j)
    (fun j => contMDiff_complex_mul contMDiff_const (hs j))
    (fun j x => h.hasDerivAt_projForm y x i j) x).congr_deriv ?_
  rw [connVariation]
  refine congrArg (· + _) ?_
  simp only [frameDiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => -(Complex.I / 2) * endForm Ω Y (J' y) x i j) x
      (X j x) = -(Complex.I / 2) *
        rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => endForm Ω Y (J' y) x i j) x (X j x) := by
    have h2 := (((ContinuousLinearMap.mul ℝ ℂ (-(Complex.I / 2))).hasMFDerivAt).comp x
      ((hs j).mdifferentiableAt (by simp) (x := x)).hasMFDerivAt).mfderiv
    exact congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ => L (X j x)) h2
  rw [h1]
  ring

omit [Fintype ι] [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ P] [NormedAddCommGroup T]
  [NormedSpace ℝ T] h in
/-- The derivative of a matrix of smooth functions along a vector. -/
theorem hasDerivAt_chart_matrix {F : M → Matrix ι ι ℂ}
    (hF : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ fun x => F x i j) (x : M) (v : EuclideanSpace ℝ (Fin m))
    (i j : ι) : HasDerivAt (fun t : ℝ =>
      F ((extChartAt (𝓡 m) x).symm (extChartAt (𝓡 m) x x + t • v)) i j)
        (rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => F x i j) x v) 0 :=
  hasDerivAt_comp_extChartAt_symm ((hF i j).mdifferentiableAt (by simp)) v

/-- The derivatives of the matrices of the projections in the parameter. -/
theorem projMatrix_mul_deriv (y : T) (x : M) :
    projMatrix H Y (J y) x * (-(Complex.I / 2)) • endMatrix H Y (J' y) x +
      (-(Complex.I / 2)) • endMatrix H Y (J' y) x * projMatrix H Y (J y) x =
        (-(Complex.I / 2)) • endMatrix H Y (J' y) x := by
  ext i j
  have h1 := hasDerivAt_matrix_mul (A' := (-(Complex.I / 2)) • endMatrix H Y (J' y) x)
    (B' := (-(Complex.I / 2)) • endMatrix H Y (J' y) x) (h.hasDerivAt_projMatrix y x)
    (h.hasDerivAt_projMatrix y x) i j
  simp only [h.projMatrix_mul_self, zero_smul, add_zero] at h1
  rw [add_comm]
  exact h1.unique (h.hasDerivAt_projMatrix y x i j)

/-- The matrix of the projection is smooth. -/
theorem contMDiff_projMatrix_apply (y : T) (i j : ι) :
    ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ fun x => projMatrix H Y (J y) x i j := by
  have h1 := (h.contMDiff_projMatrix i j).comp (f := fun x : M => (y, x))
    (contMDiff_const.prodMk contMDiff_id)
  exact h1

/-- The derivative of the matrix of the projection is smooth. -/
theorem contMDiff_endMatrix_apply (y : T) (i j : ι) : ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞
    fun x => ((-(Complex.I / 2)) • endMatrix H Y (J' y) x) i j := by
  have h1 := (h.contMDiff_endMatrix i j).comp (f := fun x : M => (y, x))
    (contMDiff_const.prodMk contMDiff_id)
  exact contMDiff_complex_mul contMDiff_const h1

/-- The derivatives of the matrices of the projections along a vector. -/
theorem projMatrix_mul_rawDeriv (y : T) (x : M) (v : EuclideanSpace ℝ (Fin m)) :
    projMatrix H Y (J y) x *
        of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v) +
      of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v) *
        projMatrix H Y (J y) x =
      of fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v := by
  ext i j
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → M, γ = fun t =>
    (extChartAt (𝓡 m) x).symm (extChartAt (𝓡 m) x x + t • v) := ⟨_, rfl⟩
  have hγ0 : γ 0 = x := by simp [hγ]
  have h0 : ∀ i j, HasDerivAt (fun t => projMatrix H Y (J y) (γ t) i j)
      (rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v) 0 := fun i j => by
    rw [hγ]
    exact hasDerivAt_chart_matrix (h.contMDiff_projMatrix_apply y) x v i j
  have h1 := hasDerivAt_matrix_mul (A := fun t => projMatrix H Y (J y) (γ t))
    (B := fun t => projMatrix H Y (J y) (γ t))
    (A' := of fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v)
    (B' := of fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v)
    h0 h0 i j
  simp only [h.projMatrix_mul_self, hγ0] at h1
  rw [add_comm]
  exact h1.unique (h0 i j)

/-- The commutators of the matrices of the projections with their derivatives are smooth. -/
theorem contMDiff_projVariation (i j : ι) : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
    fun q : T × M => projVariation H Y (J q.1) (J' q.1) q.2 i j := by
  have h1 : ∀ i j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
      fun q : T × M => ((-(Complex.I / 2)) • endMatrix H Y (J' q.1) q.2) i j := fun i j =>
    contMDiff_complex_mul contMDiff_const (h.contMDiff_endMatrix i j)
  exact (contMDiff_matrix_mul h.contMDiff_projMatrix h1 i j).sub
    (contMDiff_matrix_mul h1 h.contMDiff_projMatrix i j)

/-- The derivative of the commutator of the matrix of the projection with its derivative. -/
theorem rawDeriv_projVariation (y : T) (x : M) (v : EuclideanSpace ℝ (Fin m)) :
    of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ)
      (fun x => projVariation H Y (J y) (J' y) x i j) x v) =
      of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v) *
          (-(Complex.I / 2)) • endMatrix H Y (J' y) x + projMatrix H Y (J y) x *
        of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ)
          (fun x => ((-(Complex.I / 2)) • endMatrix H Y (J' y) x) i j) x v) -
      (of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ)
          (fun x => ((-(Complex.I / 2)) • endMatrix H Y (J' y) x) i j) x v) *
        projMatrix H Y (J y) x + (-(Complex.I / 2)) • endMatrix H Y (J' y) x *
          of fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v) := by
  ext i j
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → M, γ = fun t =>
    (extChartAt (𝓡 m) x).symm (extChartAt (𝓡 m) x x + t • v) := ⟨_, rfl⟩
  have hγ0 : γ 0 = x := by simp [hγ]
  have h0 : ∀ {F : M → Matrix ι ι ℂ}, (∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ fun x => F x i j) →
      ∀ i j, HasDerivAt (fun t => F (γ t) i j)
        (of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => F x i j) x v) i j) 0 := fun hF i j => by
    rw [hγ]
    exact hasDerivAt_chart_matrix hF x v i j
  have hP := h0 (h.contMDiff_projMatrix_apply y)
  have hE := h0 (h.contMDiff_endMatrix_apply y)
  have hN := h0 (F := projVariation H Y (J y) (J' y)) (fun i j => by
    have h1 := (h.contMDiff_projVariation i j).comp (f := fun x : M => (y, x))
      (contMDiff_const.prodMk contMDiff_id)
    exact h1) i j
  refine hN.unique ?_
  have h1 := (hasDerivAt_matrix_mul (A := fun t => projMatrix H Y (J y) (γ t))
    (B := fun t => (-(Complex.I / 2)) • endMatrix H Y (J' y) (γ t)) hP hE i j).sub
      (hasDerivAt_matrix_mul (A := fun t => (-(Complex.I / 2)) • endMatrix H Y (J' y) (γ t))
        (B := fun t => projMatrix H Y (J y) (γ t)) hE hP i j)
  simp only [hγ0] at h1
  exact h1

variable [T2Space M] [T2Space P] {κ : Type*} [Fintype κ] [DecidableEq κ] {l : ℕ}
  (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hπ : Function.Surjective π)
  {Ω₀ : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
  (hΩ₀ : HasCurvatureForm (𝓡 n) θ fun p v w =>
    Ω₀ (π p) (rawDeriv (𝓡 n) (𝓡 m) π p v) (rawDeriv (𝓡 n) (𝓡 m) π p w))
  (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)
  (hchart : ∀ y x, ∃ c : OpenPartialHomeomorph M (κ → ℂ), x ∈ c.source ∧
    IsHitchinChart Ω (J y) 0 (φ y) 0 l c 0)

include hc hπ hΩ₀ hΩ hchart

/-- **The closed one-form** of the variation of the connection form. -/
theorem sum_deriv_variation (y : T) (x : M) (v w : EuclideanSpace ℝ (Fin m)) :
    ∑ i, rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i) x v *
        (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x w : ℂ) +
      (of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projVariation H Y (J y) (J' y) x i j) x v) *
        of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x w)).trace =
    ∑ i, rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i) x w *
        (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x v : ℂ) +
      (of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projVariation H Y (J y) (J' y) x i j) x w) *
        of fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v).trace := by
  -- the derivatives in the parameter
  have hφ : ∀ y, ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (φ y) := fun y =>
    h.contMDiff_density.comp (contMDiff_const.prodMk contMDiff_id)
  have ha : ∀ i v, HasDerivAt (fun τ : ℝ =>
      rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (connForm Ω X Y (J (y + τ • e)) (φ (y + τ • e)) i) x v)
      (rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i) x v) 0 :=
    fun i v => by
      have h1 : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞
          fun q : T × M => connForm Ω X Y (J q.1) (φ q.1) i q.2 :=
        h.contMDiff_frameDiv (z := fun j y x => projForm Ω Y (J y) x i j) (h.contMDiff_projForm i)
      have h2 : ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞
          (connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i) :=
        (h.contMDiff_connVariation i).comp (f := fun x : M => (y, x))
          (contMDiff_const.prodMk contMDiff_id)
      exact hasDerivAt_rawDeriv_family h1 y e (h.hasDerivAt_connForm y i)
        (h2.mdifferentiableAt (by simp)) v
  have hA : ∀ v i j, HasDerivAt (fun τ : ℝ => of (fun i j =>
      rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J (y + τ • e)) x i j) x v) i j)
      (of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ)
        (fun x => ((-(Complex.I / 2)) • endMatrix H Y (J' y) x) i j) x v) i j) 0 := fun v i j =>
    hasDerivAt_rawDeriv_family (h.contMDiff_projMatrix i j) y e
      (fun x => h.hasDerivAt_projMatrix y x i j)
      ((h.contMDiff_endMatrix_apply y i j).mdifferentiableAt (by simp)) v
  -- the curvature
  have hcurv : ∀ y, ∑ i, (rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (connForm Ω X Y (J y) (φ y) i) x v *
      (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x w : ℂ) -
        rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (connForm Ω X Y (J y) (φ y) i) x w *
          (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x v : ℂ)) =
      -(2 * Complex.I * l * Ω x v w) - (projMatrix H Y (J y) x *
        (of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v) *
            of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x w) -
          of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x w) *
            of fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ)
              (fun x => projMatrix H Y (J y) x i j) x v)).trace := fun y => by
    obtain ⟨c, hx, hcc⟩ := hchart y x
    exact hcc.curvature h.frame hc hπ hΩ₀ hΩ (hφ y) (A := fun i j x => projMatrix H Y (J y) x i j)
      (h.contMDiff_projMatrix_apply y) (fun _ _ _ => rfl)
      (z := fun i j x => projForm Ω Y (J y) x i j) (fun i j =>
        (h.contMDiff_projForm i j).comp (f := fun x : M => (y, x))
          (contMDiff_const.prodMk contMDiff_id)) (fun _ _ _ => rfl) hx v w
  have hL := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((ha i v).mul_const (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x w : ℂ)).sub
      ((ha i w).mul_const (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x v : ℂ))
  obtain ⟨D, hD⟩ : ∃ D : T → EuclideanSpace ℝ (Fin m) → Matrix ι ι ℂ, ∀ y v, D y v =
      of fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : EuclideanSpace ℝ (Fin m) → Matrix ι ι ℂ, ∀ v, D' v =
      of fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ)
        (fun x => ((-(Complex.I / 2)) • endMatrix H Y (J' y) x) i j) x v := ⟨_, fun _ => rfl⟩
  simp only [← hD, ← hD'] at hA hcurv
  have hC : ∀ i j, HasDerivAt (fun τ : ℝ => (D (y + τ • e) v * D (y + τ • e) w -
      D (y + τ • e) w * D (y + τ • e) v) i j) ((D' v * D (y + (0 : ℝ) • e) w +
        D (y + (0 : ℝ) • e) v * D' w - (D' w * D (y + (0 : ℝ) • e) v +
          D (y + (0 : ℝ) • e) w * D' v)) i j) 0 := fun i j =>
    (hasDerivAt_matrix_mul (A := fun τ => D (y + τ • e) v) (B := fun τ => D (y + τ • e) w)
      (hA v) (hA w) i j).sub (hasDerivAt_matrix_mul (A := fun τ => D (y + τ • e) w)
        (B := fun τ => D (y + τ • e) v) (hA w) (hA v) i j)
  have hR := (hasDerivAt_matrix_trace (hasDerivAt_matrix_mul
    (A := fun τ => projMatrix H Y (J (y + τ • e)) x)
    (A' := (-(Complex.I / 2)) • endMatrix H Y (J' y) x) (h.hasDerivAt_projMatrix y x)
    hC)).const_sub (-(2 * Complex.I * l * Ω x v w))
  have key := hL.unique (hR.congr_of_eventuallyEq (.of_forall fun τ => hcurv (y + τ • e)))
  simp only [zero_smul, add_zero] at key
  have h1 := h.projMatrix_mul_rawDeriv y x
  have h2 := h.rawDeriv_projVariation y x
  simp only [← hD, ← hD'] at h1 h2
  have h3 := trace_transgression (h.projMatrix_mul_self y x) (h.projMatrix_mul_deriv y x) (h1 v)
    (h1 w) (D' v) (D' w)
  rw [Finset.sum_sub_distrib] at key
  simp only [← hD]
  rw [h2, h2]
  linear_combination key + h3

end IsHamiltonianFamily

end FurtherTheory.Faithful
