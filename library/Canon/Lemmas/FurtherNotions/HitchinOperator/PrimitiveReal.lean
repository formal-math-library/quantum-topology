/-
The real part of the function of order zero of Hitchin's operator.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.FramePotential

/-!
# The real part of the function of order zero

Along a family of Kähler structures with one symplectic form and of densities on a manifold with a
Hamiltonian frame, the variation of the connection form of the frame gives a closed one-form.  Its
real part is half the differential of the variation of the logarithm of the density.

## Main results

* `FurtherNotions.HitchinOperator.re_sum_connVariation`
-/

open FurtherTheory.Faithful Matrix Disproofs
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions.HitchinOperator

section Matrix

variable {ι : Type*} [Fintype ι] {A N D : Matrix ι ι ℂ}

/-- A matrix that a projection fixes is orthogonal to the variations of the projection. -/
theorem trace_mul_eq_zero_of_projection (hA : A * A = A) (hN : A * N = N) (hN' : N * A = N)
    (hD : A * D + D * A = D) : (N * D).trace = 0 := by
  have h1 : A * D * A + A * D * A = A * D * A := by
    have h2 := congrArg (A * · * A) hD
    simp only [mul_add, add_mul, ← mul_assoc, hA] at h2
    rwa [mul_assoc (A * D) A A, hA] at h2
  have h3 : N * D = A * (N * A * D) := by rw [hN', ← mul_assoc, hN]
  rw [h3, trace_mul_comm, mul_assoc, mul_assoc, ← mul_assoc A, add_eq_left.1 h1, mul_zero,
    trace_zero]

end Matrix

variable {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] {ι : Type*} [Fintype ι]
  [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ P] {T : Type*} [NormedAddCommGroup T]
  [NormedSpace ℝ T] {π : P → M} {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}
  {J J' : T → M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {φ φ' : T → M → ℝ} {e : T}

/-- The composition of endomorphisms of a tangent space in a Hamiltonian frame. -/
theorem sum_dual_apply (hF : IsHamiltonianFrame π θ Ω H X Y W) (x : M)
    (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (i : ι)
    (u : EuclideanSpace ℝ (Fin m)) :
    ∑ j, (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (L (Y j x)) : ℂ) *
      (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H j) x u : ℂ) = (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (L u) : ℂ) := by
  conv_rhs => rw [← hF.sum_smul_dual x u]
  simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

variable (h : IsHamiltonianFamily π θ Ω H X Y W J J' φ φ' e)

include h

/-- The variation of a family of complex structures is linear. -/
theorem isLinearMap_variation (y : T) (x : M) : IsLinearMap ℝ (J' y x) where
  map_add v w := (h.hasDerivAt_complexStructure y x (v + w)).unique
    (((h.hasDerivAt_complexStructure y x v).add (h.hasDerivAt_complexStructure y x w)
      ).congr_of_eventuallyEq (.of_forall fun τ => (h.isLinearMap _ x).map_add v w))
  map_smul a v := by
    have h1 := (h.hasDerivAt_complexStructure y x v).const_smul a
    exact (h.hasDerivAt_complexStructure y x (a • v)).unique
      (h1.congr_of_eventuallyEq (.of_forall fun τ => (h.isLinearMap _ x).map_smul a v))

/-- The pairing of the two variations of the projection is imaginary. -/
theorem re_trace_projVariation (y : T) (x : M) (v : EuclideanSpace ℝ (Fin m)) :
    (projVariation H Y (J y) (J' y) x * of fun i j =>
      rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v).trace.re = 0 := by
  let K (x) := (h.isLinearMap y x).mk'
  let K' := (isLinearMap_variation h y x).mk'
  -- the projection on the tangent space and the complex structure, in the frame
  obtain ⟨A, hA⟩ : ∃ A : M → Matrix ι ι ℂ, ∀ x, A x = of fun i j =>
      (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (Y j x) : ℂ) := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι ι ℂ, B = of fun i j =>
      (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x (J y x (Y j x)) : ℂ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (-(Complex.I / 2)) • endMatrix H Y (J' y) x := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : M → Matrix ι ι ℂ, Q = projMatrix H Y (J y) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix ι ι ℂ, D = of fun i j =>
      rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v := ⟨_, rfl⟩
  have hAA : ∀ x, A x * A x = A x := fun x => by
    ext i k
    rw [hA]
    exact sum_dual_apply h.frame x .id i (Y k x)
  have hAB : A x * B = B := by
    ext i k
    rw [hA, hB]
    exact sum_dual_apply h.frame x .id i (J y x (Y k x))
  have hBA : B * A x = B := by
    ext i k
    rw [hA, hB]
    exact sum_dual_apply h.frame x (K x) i (Y k x)
  have hAE : A x * E = E := by
    rw [hE, Matrix.mul_smul]
    congr 1
    ext i k
    rw [hA]
    exact sum_dual_apply h.frame x .id i (J' y x (Y k x))
  have hEA : E * A x = E := by
    rw [hE, Matrix.smul_mul]
    congr 1
    ext i k
    rw [hA]
    exact sum_dual_apply h.frame x K' i (Y k x)
  have hQAB : Q x = (2⁻¹ : ℂ) • (A x - Complex.I • B) := by
    ext i j
    rw [hA, hB, hQ]
    simp only [projMatrix, complexPart, of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hAQ : A x * Q x = Q x := by
    rw [hQAB, Matrix.mul_smul, mul_sub, Matrix.mul_smul, hAA, hAB]
  have hQA : Q x * A x = Q x := by
    rw [hQAB, Matrix.smul_mul, sub_mul, Matrix.smul_mul, hAA, hBA]
  have hconj : ∀ x, (Q x).map (starRingEnd ℂ) = A x - Q x := fun x => by
    ext i j
    rw [hA, hQ]
    simp only [projMatrix, complexPart, of_apply, Matrix.map_apply, Matrix.sub_apply, map_mul,
      map_add, map_neg, Complex.conj_I, Complex.conj_ofReal, map_inv₀, map_ofNat]
    ring
  have hE' : E.map (starRingEnd ℂ) = -E := by
    ext i j
    rw [hE]
    simp only [endMatrix, Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, of_apply,
      smul_eq_mul, map_mul, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  -- the derivative of the projection
  have hDA : A x * (D + D.map (starRingEnd ℂ)) + (D + D.map (starRingEnd ℂ)) * A x =
      D + D.map (starRingEnd ℂ) := by
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → M, γ = fun t =>
      (extChartAt (𝓡 m) x).symm (extChartAt (𝓡 m) x x + t • v) := ⟨_, rfl⟩
    have hγ0 : γ 0 = x := by simp [hγ]
    have h0 : ∀ i j, HasDerivAt (fun t => A (γ t) i j) ((D + D.map (starRingEnd ℂ)) i j) 0 :=
      fun i j => by
        have h1 := IsHamiltonianFamily.hasDerivAt_chart_matrix (h.contMDiff_projMatrix_apply y) x v
          i j
        have h2 := h1.add h1.star
        rw [hD]
        refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
        have h3 := congrFun₂ (hconj (γ t)) i j
        rw [Matrix.map_apply, Matrix.sub_apply, eq_sub_iff_add_eq', hQ, hγ] at h3
        rw [hγ]
        exact h3.symm
    have h1 : ∀ i j, _ := fun i j => hasDerivAt_matrix_mul (A := fun t => A (γ t))
      (B := fun t => A (γ t)) h0 h0 i j
    ext i j
    have h2 := h1 i j
    simp only [hAA, hγ0] at h2
    rw [add_comm]
    exact h2.unique (h0 i j)
  -- the commutator
  obtain ⟨N, hN⟩ : ∃ N, N = projVariation H Y (J y) (J' y) x := ⟨_, rfl⟩
  have hNQ : N = Q x * E - E * Q x := by
    rw [hN, hQ, hE]
    rfl
  have hAN : A x * N = N := by rw [hNQ, mul_sub, ← mul_assoc, ← mul_assoc, hAQ, hAE]
  have hNA : N * A x = N := by rw [hNQ, sub_mul, mul_assoc, mul_assoc, hQA, hEA]
  have hN' : N.map (starRingEnd ℂ) = N := by
    rw [hNQ, Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, hE', hconj, sub_mul,
      mul_sub, Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, hAE, hEA]
    abel
  have key := trace_mul_eq_zero_of_projection (hAA x) hAN hNA hDA
  rw [mul_add, trace_add] at key
  have h1 : (N * D.map (starRingEnd ℂ)).trace = conj (N * D).trace := by
    conv_lhs => rw [← hN', ← Matrix.map_mul]
    simp only [Matrix.trace, diag_apply, Matrix.map_apply, map_sum]
  rw [← hN, ← hD]
  rw [h1, Complex.add_conj] at key
  exact_mod_cast (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 key)).resolve_left two_ne_zero

/-- The real part of the variation of the coefficients of the connection form. -/
theorem re_connVariation (y : T) (x : M) (i : ι) :
    (connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i x).re =
      2⁻¹ * ∑ j, rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (φ' y) x (X j x) * Ω x (Y i x) (Y j x) := by
  have h1 : (frameDiv X (φ y) (fun j x => endForm Ω Y (J' y) x i j) x).im = 0 := by
    rw [frameDiv, Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h2 : MDifferentiableAt (𝓡 m) 𝓘(ℝ) (fun x => Ω x (J' y x (Y i x)) (Y j x)) x :=
      ((h.contMDiff_form_family h.contMDiff_variation i j).comp (f := fun x : M => (y, x))
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have h3 := rawDeriv_ofReal_comp h2 (X j x)
    rw [Complex.add_im, Complex.im_ofReal_mul]
    exact (congrArg₂ (· + ·) (congrArg Complex.im h3) (congrArg _ (Complex.ofReal_im _))).trans
      (by simp)
  rw [connVariation, Complex.add_re, Complex.re_sum, Finset.mul_sum]
  refine (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)).trans (zero_add _)
  · rw [Complex.mul_re, h1]
    simp
  · rw [Complex.re_ofReal_mul, projForm, complexPart]
    simp
    ring

/-- **The real part** of the closed one-form of the variation of the connection form is half the
differential of the variation of the logarithm of the density. -/
theorem re_sum_connVariation (hΩ : ∀ x v, (∀ w, Ω x v w = 0) → v = 0) (y : T) (x : M)
    (v : EuclideanSpace ℝ (Fin m)) :
    (∑ i, connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i x *
        (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x v : ℂ) + (projVariation H Y (J y) (J' y) x * of fun i j =>
          rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v).trace).re =
      2⁻¹ * rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (φ' y) x v := by
  have h1 : ∀ j, ∑ i, rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x v * Ω x (Y i x) (Y j x) = Ω x v (Y j x) :=
    fun j => by
      conv_rhs => rw [← h.frame.sum_smul_dual x v]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have h2 : rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (φ' y) x v =
      ∑ j, Ω x v (Y j x) * rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (φ' y) x (X j x) := by
    conv_lhs => rw [← h.frame.sum_form_smul (hΩ x) v]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [Complex.add_re, re_trace_projVariation h, add_zero, Complex.re_sum, h2]
  simp only [Complex.re_mul_ofReal, re_connVariation h, ← h1, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end FurtherNotions.HitchinOperator

end
