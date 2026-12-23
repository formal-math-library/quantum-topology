/-
The volume of the Kähler metric in affine charts is at most the inverse of a polynomial.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.QuantumDensity
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumForm
import Canon.Lemmas.FurtherNotions.HitchinOperator.AffineTensor
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.Nondegenerate
import Canon.Lemmas.FurtherNotions.HitchinOperator.TensorNorm
import Canon.Lemmas.FurtherNotions.MongeAmpere.DetBound

/-!
# The volume of the Kähler metric in affine charts

Hitchin's tensors are bounded by the Kähler metric and given by polynomials in the affine charts of
the moduli space for `(2, 2, 0)`.  Since one of them is not degenerate, the volume of the metric in
an affine chart is at most a multiple of the inverse of the norm of a polynomial.

## Main result

* `FurtherNotions.HitchinOperator.exists_polynomial_mul_det_le`
-/

open Complex FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open scoped ComplexConjugate ComplexOrder Manifold Matrix MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- The covectors of type `(1, 0)` of the tangent vectors in holomorphic coordinates. -/
theorem curvatureForm_rawDeriv_symm {g n r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    {c : OpenPartialHomeomorph (irreducibleModuli g n d) (Fin r → ℂ)}
    (hc : letI := Q.charted; IsHolomorphicChart (𝓡 (moduliDim g n)) (Q.complexStructure h hh) c)
    {m : irreducibleModuli g n d} (hm : m ∈ c.source) (u w : Fin r → ℂ) :
    letI := Q.charted
    letI D := rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) c.symm (c m)
    ((Q.curvatureForm m (D (star u)) (D w) : ℂ) -
      I * Q.curvatureForm m (D (star u)) (Q.complexStructure h hh m (D w))) / 2 =
        -I * (w ⬝ᵥ kahlerMatrix (𝓡 (moduliDim g n)) Q.form c.symm (c m) *ᵥ u) := by
  let := Q.charted
  let := Q.isManifold
  have hw := c.map_source hm
  let D : (Fin r → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 (moduliDim g n)) c.symm (c m)
  have hI : ∀ w, D (I • w) = Q.complexStructure h hh m (D w) := fun w => by
    have h := hc.rawDeriv_symm_I_smul hw w
    rw [c.left_inv hm] at h
    exact h
  let B : (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) →L[ℝ] ℝ := (curvatureMap Q m).bilinearComp D D
  have hB : ∀ u w, B u w = 2 * Real.pi * Q.form m (D u) (D w) := fun u w => rfl
  have hBI : ∀ u w, B (I • u) (I • w) = B u w := fun u w => by
    rw [hB, hB, hI, hI, form_complexStructure]
  have hK : ∀ a b, (B (Pi.single b 1) (I • Pi.single a 1) - I * B (Pi.single b 1) (Pi.single a 1) :
      ℂ) = 2 * kahlerMatrix (𝓡 (moduliDim g n)) Q.form c.symm (c m) b a := fun a b => by
    have h1 : kahlerMatrix (𝓡 (moduliDim g n)) Q.form c.symm (c m) b a = Real.pi *
      (Q.form (c.symm (c m)) (D (Pi.single b 1)) (D (I • Pi.single a 1)) -
        I * Q.form (c.symm (c m)) (D (Pi.single b 1)) (D (Pi.single a 1))) := rfl
    rw [h1, c.left_inv hm, hB, hB]
    push_cast
    ring
  have hH := ((isKahlerForm_form Q hh).posDef (hc.isHolomorphicParam hw)).1
  have key := congrArg conj (bilin_smul_I_sub_eq_sum hBI (star u) w)
  have h1 : conj (∑ d, (∑ b, (star u) b * (B (Pi.single b 1) (I • Pi.single d 1) -
      I * B (Pi.single b 1) (Pi.single d 1) : ℂ)) * conj (w d)) =
        2 * (w ⬝ᵥ kahlerMatrix (𝓡 (moduliDim g n)) Q.form c.symm (c m) *ᵥ u) := by
    simp only [hK, map_sum, map_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hH.apply d b, Pi.star_apply, RCLike.star_def, conj_conj, conj_conj, map_ofNat]
    ring
  rw [h1, map_sub, map_mul, conj_I, conj_ofReal, conj_ofReal] at key
  change ((B (star u) w : ℂ) - I * curvatureMap Q m (D (star u))
    (Q.complexStructure h hh m (D w))) / 2 = _
  rw [← hI]
  change ((B (star u) w : ℂ) - I * B (star u) (I • w)) / 2 = _
  linear_combination (-I / 2) * key + (B (star u) w / 2 : ℂ) * I_mul_I

/-- Complex linear covectors with given values at the directions of holomorphic coordinates. -/
theorem exists_covector {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] {J : M → E → E} {r : ℕ} {c : OpenPartialHomeomorph M (Fin r → ℂ)}
    (hc : IsHolomorphicChart 𝓘(ℝ, E) J c) {m : M} (hm : m ∈ c.source) (b : Fin r → ℂ) :
    ∃ lam : E →L[ℝ] ℂ, (∀ v, lam (J m v) = I * lam v) ∧
      ∀ w, lam (rawDeriv 𝓘(ℝ, Fin r → ℂ) 𝓘(ℝ, E) c.symm (c m) w) = w ⬝ᵥ b := by
  let L : (Fin r → ℂ) →L[ℝ] ℂ := ∑ k, b k • ContinuousLinearMap.proj (R := ℝ) k
  have hL : ∀ w, L w = w ⬝ᵥ b := fun w => by simp [L, dotProduct, mul_comm]
  refine ⟨L.comp (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Fin r → ℂ) c m), fun v => ?_, fun w => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hc.rawDeriv_J hm, hL, smul_dotProduct, ← hL, smul_eq_mul]
    rfl
  · have h := hc.mdifferentiable.comp_symm_deriv (c.map_source hm)
    rw [c.left_inv hm] at h
    rw [ContinuousLinearMap.comp_apply, hL]
    exact congrArg (· ⬝ᵥ b) (congrArg (fun A : (Fin r → ℂ) →L[ℝ] Fin r → ℂ => A w) h)

variable {N : ℕ} {Q : QuantumModuli 2 2 0} {C : TeichmullerCoordinates 2 N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}

/-- **The volume of the Kähler metric in an affine chart** is at most a multiple of the inverse of
the norm of a polynomial. -/
theorem exists_polynomial_mul_det_le (hF : IsHitchinFrame Q C V Z q)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V) : ∃ j : Fin 4,
      ∀ c, IsAffineChart Q (C.lift y) (C.isTeichmullerPoint_lift y) (Z y) j c →
        ∃ (P : MvPolynomial (Fin 3) ℂ) (B : ℝ), P ≠ 0 ∧ (letI := Q.charted
          ∀ w ∈ c.target, ‖MvPolynomial.eval w P‖ *
            (kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm w).det.re ≤ B) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨m₀, v, hv⟩ := exists_variationPairing_nondegenerate Q C y
  obtain ⟨p₀, rfl⟩ := surjective_projIrr Q m₀
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hF.ne_zero y hy p₀.1)
  refine ⟨j, fun c hc => ?_⟩
  have hch := hc.isHolomorphicChart
  let T : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ) :=
    ∑ i, (v i : ℂ) • affineTensor j (q y i)
  have hTe : ∀ w k l, T.map (MvPolynomial.eval w) k l =
      ∑ i, (v i : ℂ) * MvPolynomial.eval w (affineTensor j (q y i) k l) := fun w k l => by
    simp only [T, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum,
      MvPolynomial.smul_eval]
  have hdet : ∀ w, MvPolynomial.eval w T.det = (T.map (MvPolynomial.eval w)).det := fun w =>
    (MvPolynomial.eval w).map_det T
  let b : IrrTotal Q → (EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ) → Fin 3 → ℂ :=
    fun p lam k => lam (rawDeriv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 (moduliDim 2 2)) c.symm (c (Q.projIrr p))
      (Pi.single k 1))
  have hT : ∀ p : IrrTotal Q, Z y p.1 j ≠ 0 →
      ∀ lam mu : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ,
        (∀ v, lam (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) v) =
          I * lam v) →
        (∀ v, mu (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) v) =
          I * mu v) →
        ∑ i, (v i : ℂ) * variationPairing Q C y i (Q.projIrr p) lam mu =
          b p lam ⬝ᵥ T.map (MvPolynomial.eval (c (Q.projIrr p))) *ᵥ b p mu :=
    fun p hp lam mu hlam hmu => by
      simp only [variationPairing_affineChart hF hy hc hp _ hlam hmu, dotProduct, Matrix.mulVec,
        hTe, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by simp only [b]; ring
  obtain ⟨B, hB⟩ := exists_norm_hitchinTensorValue_le Q C y
  refine ⟨T.det, (3 : ℕ).factorial * ((∑ i, |v i|) * B) ^ 3, fun h0 => ?_, fun w hw => ?_⟩
  · have hm := (hc.mem_source_iff p₀).2 hj
    have h1 := hdet (c (Q.projIrr p₀))
    rw [h0, map_zero] at h1
    obtain ⟨a, ha, haT⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h1.symm
    obtain ⟨lam, hlam, hlama⟩ := exists_covector hch hm a
    have h2 : b p₀ lam = a := funext fun k => (hlama _).trans (by simp)
    obtain ⟨mu, hmu, hne⟩ := hv lam hlam fun h => ha (by rw [← h2, h]; rfl)
    exact hne (by rw [hT p₀ hj lam mu hlam hmu, h2, Matrix.dotProduct_mulVec, haT, zero_dotProduct])
  · obtain ⟨p, hp⟩ := surjective_projIrr Q (c.symm w)
    obtain rfl : c (Q.projIrr p) = w := by rw [hp, c.right_inv hw]
    have hm : Q.projIrr p ∈ c.source := hp ▸ c.map_target hw
    have hpj := (hc.mem_source_iff p).1 hm
    set K := kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm (c (Q.projIrr p))
    have hK : K.PosDef := (isKahlerForm_form Q (C.isTeichmullerPoint_lift y)).posDef
      (hch.isHolomorphicParam hw)
    have hS : (T.map (MvPolynomial.eval (c (Q.projIrr p))))ᵀ =
        T.map (MvPolynomial.eval (c (Q.projIrr p))) := Matrix.ext fun k l => by
      rw [Matrix.transpose_apply, hTe, hTe]
      exact Finset.sum_congr rfl fun i _ => by
        rw [(isSymm_affineTensor j (hF.tensor_symm y hy i)).apply]
    have h4 := hT p hpj
    rw [hdet]
    set S := T.map (MvPolynomial.eval (c (Q.projIrr p)))
    have hM : ∀ u, ‖u ⬝ᵥ (Kᵀ * S * K) *ᵥ u‖ ≤ (∑ i, |v i|) * B * (star u ⬝ᵥ K *ᵥ u).re :=
      fun u => by
        obtain ⟨lam, hlam, hlamb⟩ := exists_covector hch hm (-I • K *ᵥ u)
        have hX := curvatureForm_rawDeriv_symm hch hm u
        set X := rawDeriv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 (moduliDim 2 2)) c.symm (c (Q.projIrr p)) (star u)
        have hlamX : ∀ v, lam v = (Q.curvatureForm (Q.projIrr p) X v - I *
            Q.curvatureForm (Q.projIrr p) X (Q.complexStructure (C.lift y)
              (C.isTeichmullerPoint_lift y) (Q.projIrr p) v)) / 2 := fun v => by
          obtain ⟨w, rfl⟩ : ∃ w, rawDeriv 𝓘(ℝ, Fin 3 → ℂ) (𝓡 (moduliDim 2 2)) c.symm
              (c (Q.projIrr p)) w = v :=
            ⟨_, congrArg (fun A : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ]
              EuclideanSpace ℝ (Fin (moduliDim 2 2)) => A v)
                (hch.mdifferentiable.symm_comp_deriv hm)⟩
          rw [hX, hlamb, dotProduct_smul, smul_eq_mul]
        have h0 : 0 ≤ (star u ⬝ᵥ K *ᵥ u).re := hK.posSemidef.re_dotProduct_nonneg u
        have h1 : Q.curvatureForm (Q.projIrr p) X (Q.complexStructure (C.lift y)
            (C.isTeichmullerPoint_lift y) (Q.projIrr p) X) = 2 * (star u ⬝ᵥ K *ᵥ u).re := by
          have h : ((Q.curvatureForm (Q.projIrr p) X X - I * Q.curvatureForm (Q.projIrr p) X
            (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) X) : ℂ) /
              2).im = (-I * (star u ⬝ᵥ K *ᵥ u)).im := congrArg im (hX (star u))
          simp only [div_ofNat_im, sub_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, neg_re,
            neg_im] at h
          linarith
        have h2 : b p lam = -I • K *ᵥ u := funext fun k => (hlamb _).trans (by simp)
        have h3 : u ⬝ᵥ (Kᵀ * S * K) *ᵥ u =
            -∑ i, (v i : ℂ) * variationPairing Q C y i (Q.projIrr p) lam lam := by
          rw [h4 lam lam hlam hlam, h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_smul, smul_dotProduct,
            dotProduct_smul, smul_smul, neg_mul_neg, I_mul_I, neg_one_smul, neg_neg]
        rw [h3, norm_neg, Finset.sum_mul, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        have h5 := hB i (Q.projIrr p) X
        rw [h1, abs_of_nonneg (mul_nonneg zero_le_two h0)] at h5
        rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc, variationPairing_self hlamX, norm_div,
          Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have key := MongeAmpere.norm_det_le_of_posDef hK (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS,
        Matrix.mul_assoc]) hM
    obtain ⟨hK0, hK1⟩ := Complex.pos_iff.1 hK.det_pos
    have h5 : ‖K.det‖ = K.det.re := by
      rw [← Complex.re_eq_norm.2 ⟨hK0.le, hK1⟩]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, norm_mul, norm_mul, h5] at key
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) key) hK0
    ring

end FurtherNotions.HitchinOperator

end
