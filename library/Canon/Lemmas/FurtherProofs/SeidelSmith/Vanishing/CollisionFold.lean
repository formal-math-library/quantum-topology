/-
The collisions of two eigenvalues as a family of folds.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Collision
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Fold
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# The collisions as folds

The fibres over the configurations in the collisions of two eigenvalues form a family of folds over
the data of the collisions, whose critical points are the loci of the double midpoint.

## Main results

* `FurtherProofs.SeidelSmith.isFold_collision`
* `FurtherProofs.SeidelSmith.foldFibre_collision`
-/

open Matrix Polynomial SymplecticKhovanov
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n : ℕ}

/-- Tuples with two more points in front are smooth. -/
theorem contDiff_consPair {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {m : ℕ∞ω} {a b : V → ℂ} {ν : V → Fin (2 * n) → ℂ}
    (ha : ContDiff 𝕜 m a) (hb : ContDiff 𝕜 m b) (hν : ContDiff 𝕜 m ν) :
    ContDiff 𝕜 m fun x => consPair (a x) (b x) (ν x) :=
  contDiff_pi.2 <| Fin.cases (n := 2 * n + 1) ha <| Fin.cases hb (contDiff_pi.1 hν)

/-- The values of polynomials that depend linearly on a point are smooth. -/
theorem contDiff_eval_linearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] ℂ[X]) :
    ContDiff ℂ ω fun q : ℂ × E => (T q.2).eval q.1 := by
  let b := Module.finBasis ℂ E
  have h : ∀ q : ℂ × E, (T q.2).eval q.1 = ∑ i, b.repr q.2 i * (T (b i)).eval q.1 := fun q => by
    conv_lhs => rw [← b.sum_repr q.2, map_sum, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, eval_smul, smul_eq_mul]
  rw [funext h]
  refine ContDiff.sum fun i _ => ContDiff.mul ?_ ?_
  · exact (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp contDiff_snd
  · exact ((T (b i)).contDiff_aeval ω).comp contDiff_fst

/-- The polarised determinant of smooth families of linear entries is smooth. -/
theorem contDiff_mixedForm {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {c : P → ℂ} {e : P → Fin 2 → Fin 2 → E →L[ℂ] ℂ}
    (hc : ContDiff ℝ ∞ c) (he : ∀ a b, ContDiff ℝ ∞ fun p => e p a b) :
    ContDiff ℝ ∞ fun p => (c p • e p 0 0).smulRight (e p 1 1) +
      (c p • e p 1 1).smulRight (e p 0 0) - (c p • e p 0 1).smulRight (e p 1 0) -
        (c p • e p 1 0).smulRight (e p 0 1) := by
  have h0 : ContDiff ℂ ∞ fun q : (E →L[ℂ] ℂ) × (E →L[ℂ] ℂ) => q.1.smulRight q.2 :=
    contDiff_fst.smulRight contDiff_snd
  have h : ∀ a b a' b', ContDiff ℝ ∞ fun p => (c p • e p a b).smulRight (e p a' b') :=
    fun a b a' b' => (h0.restrict_scalars ℝ).comp ((hc.smul (he a b)).prodMk (he a' b'))
  exact (((h _ _ _ _).add (h _ _ _ _)).sub (h _ _ _ _)).sub (h _ _ _ _)

/-- The values of polynomials of matrices are smooth. -/
theorem contDiff_eval_blockPolynomial (a b : Fin 2) :
    ContDiff ℂ ω fun q : ℂ × Slice n => (blockPolynomial q.2 a b).eval q.1 := by
  simp only [blockPolynomial, Matrix.sub_apply, eval_sub]
  exact (((Matrix.scalar (Fin 2) (X ^ n : ℂ[X]) a b).contDiff_aeval ω).comp contDiff_fst).sub
    (contDiff_eval_linearMap (Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ tail))

/-- The values of the derivatives of polynomials of matrices are smooth. -/
theorem contDiff_eval_derivative_blockPolynomial (a b : Fin 2) :
    ContDiff ℂ ω fun q : ℂ × Slice n => (blockPolynomial q.2 a b).derivative.eval q.1 := by
  simp only [blockPolynomial, Matrix.sub_apply, derivative_sub, eval_sub]
  exact (((Matrix.scalar (Fin 2) (X ^ n : ℂ[X]) a b).derivative.contDiff_aeval ω).comp
    contDiff_fst).sub (contDiff_eval_linearMap
      (derivative ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ tail))

/-- The entries of the values are smooth. -/
theorem contDiff_valueEntry (a b : Fin 2) : ContDiff ℂ ω fun z : ℂ => valueEntry (n := n) z a b :=
  contDiff_clm_apply_iff.2 fun v => by
    simp only [valueEntry_apply]
    exact ((tail v a b).contDiff_aeval ω).neg

/-- The coordinates are smooth. -/
theorem contDiff_collisionCoord : ContDiff ℂ ω
    fun q : (ℂ × ℂ) × Slice (n + 1) => collisionCoord q.1.1 q.1.2 q.2 := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  have h : ∀ a b c d, ContDiff ℂ ω fun q : (ℂ × ℂ) × Slice (n + 1) =>
      (blockPolynomial q.2 a b).derivative.eval q.1.2 * valueEntry q.1.2 c d v := fun a b c d =>
    ((contDiff_eval_derivative_blockPolynomial a b).comp
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).mul
      (((contDiff_valueEntry c d).comp (contDiff_snd.comp contDiff_fst)).clm_apply contDiff_const)
  refine contDiff_pi.2 fun i => ?_
  simp only [collisionCoord, _root_.smul_apply, ContinuousLinearMap.pi_apply, Pi.smul_apply,
    smul_eq_mul]
  refine ContDiff.mul ((contDiff_fst.comp contDiff_fst).div_const 2) ?_
  fin_cases i
  · exact (((h 1 1 0 0).sub (h 1 0 0 1)).add (h 0 1 1 0)).sub (h 0 0 1 1)
  · exact (((h 0 0 0 1).sub (h 0 1 0 0)).add (h 1 1 1 0)).sub (h 1 0 1 1)
  · exact contDiff_const.mul ((((h 0 0 0 1).sub (h 0 1 0 0)).sub (h 1 1 1 0)).add (h 1 0 1 1))

/-- The value of the outer polynomial at the midpoint is smooth. -/
theorem contDiff_outerValue : ContDiff ℂ ω fun p : ℂ × ℂ × (Fin (2 * n) → ℂ) => outerValue p :=
  contDiff_prod fun k _ => contDiff_fst.sub
    ((contDiff_apply ℂ ℂ k).comp (contDiff_snd.comp contDiff_snd))

/-- The centre is smooth. -/
theorem contDiff_collisionCentre :
    ContDiff ℂ ω fun p : ℂ × ℂ × (Fin (2 * n) → ℂ) => collisionCentre p :=
  (contDiff_fst.pow (n + 1)).smul contDiff_const

/-- The equations are smooth. -/
theorem contDiff_collisionEquation_uncurry : ContDiff ℂ ω
    fun z : (ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1) => collisionEquation z.1 z.2 := by
  have h1 : ∀ (z : (ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1)) k, collisionEquation z.1 z.2 k =
      outerValue z.1 * ((blockPolynomial z.2).det.coeff (k + 1) -
        ((X - C z.1.1) ^ 2 * outerPolynomial z.1).coeff (k + 1)) -
      (outerPolynomial z.1).coeff (k + 1) *
        ((blockPolynomial z.2 0 0).eval z.1.1 * (blockPolynomial z.2 1 1).eval z.1.1 -
        (blockPolynomial z.2 0 1).eval z.1.1 * (blockPolynomial z.2 1 0).eval z.1.1) := fun z k => by
    rw [collisionEquation, collisionFunctional_apply, Matrix.det_fin_two]
    simp only [sub_self, eval_sub, eval_mul, eval_pow, eval_X, eval_C, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, sub_zero, coeff_sub, coeff_C_mul]
    ring
  have he : ∀ a b, ContDiff ℂ ω fun z : (ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1) =>
      (blockPolynomial z.2 a b).eval z.1.1 := fun a b =>
    (contDiff_eval_blockPolynomial a b).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  refine contDiff_pi.2 fun k => ?_
  simp only [h1]
  refine ContDiff.sub (ContDiff.mul ?_ (ContDiff.sub ?_ ?_)) (ContDiff.mul ?_
    (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))))
  · exact contDiff_outerValue.comp contDiff_fst
  · exact (contDiff_apply_det (lcoeff ℂ (k + 1))).comp contDiff_snd
  · have h2 : ∀ z : (ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1), (X - C z.1.1) ^ 2 *
        outerPolynomial z.1 = ∏ j, (X - C (consPair z.1.1 z.1.1 z.1.2.2 j)) := fun z => by
      rw [prod_consPair fun x => X - C x, sq, outerPolynomial]
    simp only [h2]
    exact contDiff_coeff_prod (𝕜 := ℂ) Finset.univ (contDiff_pi.1 (contDiff_consPair
      (contDiff_fst.comp contDiff_fst) (contDiff_fst.comp contDiff_fst)
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))) _
  · exact contDiff_coeff_prod (𝕜 := ℂ) Finset.univ (fun j => (contDiff_apply ℂ ℂ j).comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))) _

/-- The function that retracts the slice to the points whose value at the midpoint vanishes. -/
def collisionRetract (z : (ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1)) : Slice (n + 1) :=
  z.2 - lastBlock n (Matrix.of fun a b => (tail (z.2 - collisionCentre z.1) a b).eval z.1.1)

/-- The retraction is smooth. -/
theorem contDiff_collisionRetract : ContDiff ℂ ω (collisionRetract (n := n)) := by
  have h1 : ContDiff ℂ ω fun q : ℂ × Slice (n + 1) =>
      lastBlock n (Matrix.of fun a b => (tail q.2 a b).eval q.1) := by
    have h2 : ∀ q : ℂ × Slice (n + 1), lastBlock n (Matrix.of fun a b => (tail q.2 a b).eval q.1) =
        ∑ a, ∑ b, (tail q.2 a b).eval q.1 • lastBlock n (Matrix.single a b 1) := fun q => by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.of _), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
      rfl
    rw [funext h2]
    exact ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.smul
      (contDiff_eval_linearMap (Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ tail)) contDiff_const
  exact contDiff_snd.sub (h1.comp ((contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_snd.sub (contDiff_collisionCentre.comp contDiff_fst))))

/-- The retraction meets the critical points of the form. -/
theorem valueForm_collisionRetract (c : ℂ) (z : (ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1)) :
    valueForm c z.1.1 (collisionRetract z - collisionCentre z.1) = 0 := by
  refine valueForm_eq_zero fun a b => ?_
  rw [collisionRetract, sub_right_comm, map_sub, Matrix.sub_apply, eval_sub, tail_lastBlock]
  · simp
  · rintro rfl
    have h : ∀ (v : Slice 1) a b, tail v a b = C (v.1 (0, a, b)) := fun v a b => by
      change ∑ i : Fin 1, monomial (1 - 1 - i) (v.1 (i, a, b)) = _
      simp
    rw [Matrix.of_apply, Matrix.of_apply, h, h, eval_C, eval_C]
    exact (z.2 - collisionCentre z.1).2 0 rfl

/-- The retraction fixes the points of the loci. -/
theorem collisionRetract_eq {z : (ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1)}
    (hz : 2 * z.1.1 + ∑ k, z.1.2.2 k = 0)
    (h : ∀ a b, (blockPolynomial z.2 a b).eval z.1.1 = 0) : collisionRetract z = z.2 := by
  have h1 : (Matrix.of fun a b => (tail (z.2 - collisionCentre z.1) a b).eval z.1.1) = 0 := by
    ext a b
    rw [Matrix.of_apply, eval_tail_sub_collisionCentre hz, h, neg_zero, Matrix.zero_apply]
  rw [collisionRetract, h1, map_zero, sub_zero]

/-- The factor that makes the quadratic function real on the fibres. -/
def collisionFactor (p : ℂ × ℂ × (Fin (2 * n) → ℂ)) : ℂ := conj (p.2.1 * outerValue p)

theorem collisionFactor_ne_zero {p : ℂ × ℂ × (Fin (2 * n) → ℂ)} (hw : p.2.1 ≠ 0)
    (h0 : outerValue p ≠ 0) : collisionFactor p ≠ 0 :=
  star_ne_zero.2 (mul_ne_zero hw h0)

/-- The quadratic form that is real on the fibres. -/
def collisionForm (p : ℂ × ℂ × (Fin (2 * n) → ℂ)) : Slice (n + 1) →L[ℂ] Slice (n + 1) →L[ℂ] ℂ :=
  valueForm (collisionFactor p ^ 2 * outerValue p / 2) p.1

/-- The square root of its values at the beginning of the collision. -/
def collisionRadius (p : ℂ × ℂ × (Fin (2 * n) → ℂ)) : ℝ := Complex.normSq (p.2.1 * outerValue p)

/-- **The fibres over the configurations of the collision.** -/
theorem foldFibre_collision {p : ℂ × ℂ × (Fin (2 * n) → ℂ)} (hp : 2 * p.1 + ∑ k, p.2.2 k = 0)
    (h0 : outerValue p ≠ 0) (hw : p.2.1 ≠ 0) (s : ℝ) :
    foldFibre (P := ℂ × ℂ × (Fin (2 * n) → ℂ)) (E := Slice (n + 1)) (W := Fin (2 * n) → ℂ)
      (fun z => collisionEquation z.1 z.2) collisionForm collisionCentre collisionRadius p s =
        fibre (n + 1) (collisionPoints p s) := by
  refine Set.ext fun y => ?_
  rw [mem_fibre_collisionPoints_iff hp h0 (collisionFactor_ne_zero hw h0), foldFibre, Set.mem_ofPred_eq, collisionForm,
    collisionFactor, ← Complex.normSq_eq_conj_mul_self, collisionRadius]
  push_cast
  rfl

/-- The constants are smooth. -/
theorem contDiff_mul_outerValue :
    ContDiff ℝ ∞ fun p : ℂ × ℂ × (Fin (2 * n) → ℂ) => p.2.1 * outerValue p :=
  (contDiff_fst.comp contDiff_snd).mul ((contDiff_outerValue.restrict_scalars ℝ).of_le le_top)

theorem contDiff_collisionFactor :
    ContDiff ℝ ∞ fun p : ℂ × ℂ × (Fin (2 * n) → ℂ) => collisionFactor p :=
  Complex.conjCLE.contDiff.comp contDiff_mul_outerValue

theorem contDiff_collisionRadius :
    ContDiff ℝ ∞ fun p : ℂ × ℂ × (Fin (2 * n) → ℂ) => collisionRadius p := by
  simp only [collisionRadius, Complex.normSq_apply]
  exact ((Complex.reCLM.contDiff.comp contDiff_mul_outerValue).mul
    (Complex.reCLM.contDiff.comp contDiff_mul_outerValue)).add
      ((Complex.imCLM.contDiff.comp contDiff_mul_outerValue).mul
        (Complex.imCLM.contDiff.comp contDiff_mul_outerValue))

/-- The coordinates depend smoothly on the data. -/
theorem contDiff_collisionCoord_factor :
    ContDiff ℝ ∞ fun z : (ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1) =>
      collisionCoord (collisionFactor z.1) z.1.1 z.2 := by
  have h := ((contDiff_collisionCoord (n := n)).restrict_scalars ℝ).of_le (m := ∞) le_top
  have h1 : ContDiff ℝ ∞ fun z : (ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1) =>
      ((collisionFactor z.1, z.1.1), z.2) := ((contDiff_collisionFactor.comp contDiff_fst).prodMk
    (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd
  exact h.comp h1

/-- **The collisions are folds.** -/
theorem isFold_collision {K : Set ((ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1))} (hK : IsCompact K)
    (hK' : ∀ z ∈ K, 2 * z.1.1 + ∑ k, z.1.2.2 k = 0 ∧ z.1.2.1 ≠ 0 ∧ Function.Injective z.1.2.2 ∧
      (∀ k, z.1.1 ≠ z.1.2.2 k) ∧ z.2 ∈ doubleLocus n z.1.1 z.1.2.2) :
    IsFold (P := ℂ × ℂ × (Fin (2 * n) → ℂ)) (E := Slice (n + 1)) (W := Fin (2 * n) → ℂ)
      (fun z => collisionEquation z.1 z.2) collisionForm collisionCentre collisionRadius
      collisionRetract (fun z => collisionCoord (collisionFactor z.1) z.1.1 z.2) K := by
  have h : ∀ z ∈ K, ∃ Q, IsCollisionPoint z.1 z.2 Q := fun z hz => by
    obtain ⟨Q, h1, h2, h3⟩ := (mem_doubleLocus_iff _ _ _).1 (hK' z hz).2.2.2.2
    exact ⟨Q, h1, h2, h3⟩
  have hR : ∀ z ∈ K, outerValue z.1 ≠ 0 := fun z hz => outerValue_ne_zero (hK' z hz).2.2.2.1
  have hf : ∀ z ∈ K, collisionFactor z.1 ≠ 0 := fun z hz =>
    collisionFactor_ne_zero (hK' z hz).2.1 (hR z hz)
  have hc : ∀ z ∈ K, collisionFactor z.1 ^ 2 * outerValue z.1 / 2 ≠ 0 := fun z hz =>
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 (hf z hz)) (hR z hz)) two_ne_zero
  have h0 : ∀ z ∈ K, ∀ a b, (blockPolynomial z.2 a b).eval z.1.1 = 0 := fun z hz a b => by
    obtain ⟨Q, hQ⟩ := h z hz
    rw [hQ.eq_mul, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  exact {
    contDiff := (contDiff_collisionEquation_uncurry.restrict_scalars ℝ).of_le le_top
    differentiable := fun p => (contDiff_collisionEquation p).differentiable (by simp)
    contDiff_form := contDiff_mixedForm (E := Slice (n + 1))
      (((contDiff_collisionFactor.pow 2).mul ((contDiff_outerValue.restrict_scalars ℝ).of_le
        le_top)).div_const 2) fun a b =>
        (((contDiff_valueEntry a b).restrict_scalars ℝ).of_le le_top).comp contDiff_fst
    symm := fun p v w => by
      rw [collisionForm, valueForm_apply, valueForm_apply]
      simp only [mixedDet, eval_sub, eval_add, eval_mul]
      ring
    contDiff_centre := (contDiff_collisionCentre.restrict_scalars ℝ).of_le le_top
    contDiff_radius := contDiff_collisionRadius
    contDiff_retract := (contDiff_collisionRetract.restrict_scalars ℝ).of_le le_top
    form_retract := fun z => valueForm_collisionRetract _ z
    contDiff_coord := contDiff_collisionCoord_factor
    isCompact := hK
    radius_ne_zero := fun z hz => Complex.normSq_eq_zero.not.2
      (mul_ne_zero (hK' z hz).2.1 (hR z hz))
    map_eq_zero := fun z hz => (h z hz).choose_spec.collisionEquation_eq_zero
    retract_eq := fun z hz => collisionRetract_eq (hK' z hz).1 (h0 z hz)
    surjective := fun z hz => (h z hz).choose_spec.surjective (hR z hz) (hK' z hz).2.2.1
    form_eq := fun z hz v hv => (h z hz).choose_spec.form_eq (hR z hz) hv
    exists_coord := fun z hz c => (h z hz).choose_spec.exists_coord (hR z hz) (hf z hz)
      (hK' z hz).2.2.1 c
    form_eq_zero := fun z hz v hv hv' => valueForm_eq_zero
      ((h z hz).choose_spec.eval_tail_eq_zero (hR z hz) (hf z hz) hv hv')
    coord_eq_zero := fun z hz v hv => collisionCoord_eq_zero
      (eval_tail_eq_zero_of_valueForm (hc z hz) hv) _
    exists_lift := by
      obtain ⟨R, hR'⟩ := hK.isBounded.exists_norm_le
      obtain ⟨C, hC⟩ := exists_lift_collision (n := n) R
      refine ⟨C, fun z hz s hs y hy => ?_⟩
      rw [foldFibre_collision (hK' z hz).1 (hR z hz) (hK' z hz).2.1] at hy
      obtain ⟨v, hv, hv', hvC⟩ := hC z.1 (hK' z hz).1 ((norm_fst_le z).trans (hR' z hz)) s
        ⟨hs.1, hs.2.le⟩ y hy
      refine ⟨v, hv, (hv' _).trans ?_, hvC⟩
      rw [collisionFactor, ← Complex.normSq_eq_conj_mul_self, collisionRadius]
      push_cast
      rfl }

end FurtherProofs.SeidelSmith
