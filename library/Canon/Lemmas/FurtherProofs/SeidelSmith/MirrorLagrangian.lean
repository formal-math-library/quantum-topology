import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Conjugation.Mirror
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.FurtherProofs.SeidelSmith.SmoothFibre
import Mathlib.LinearAlgebra.Lagrange

/-!
# The real points of a fibre

The common zeros of a regular equation that are fixed by an involution which the equation respects
form a submanifold.  For the mirror image on a fibre of the slice over distinct points it is a
compact exact Lagrangian submanifold.  (It is empty unless the configuration is symmetric to the
imaginary axis.)

## Main results

* `SeidelSmith.isSubmanifold_fixed`
* `FurtherTheory.SymplecticKhovanov.isCompactExactLagrangian_mirror_eq`
-/

open Set Polynomial SymplecticKhovanov FurtherProofs.SeidelSmith EmbeddedKahler Module
open scoped ComplexConjugate InnerProductSpace ContDiff

namespace SeidelSmith

section Fixed

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- At a fixed point the derivative of a map that respects two linear maps respects them. -/
theorem fderiv_apply_of_fixed {τ : V →ₗ[ℝ] V} {κ : W →ₗ[ℝ] W} {G : V → W} {y : V}
    (hG : DifferentiableAt ℝ G y) (hGτ : ∀ y, G (τ y) = κ (G y)) (hy : τ y = y) (v : V) :
    fderiv ℝ G y (τ v) = κ (fderiv ℝ G y v) := by
  have h1 : HasFDerivAt (fun z => G (τ z)) ((fderiv ℝ G y).comp τ.toContinuousLinearMap) y := by
    have h2 : HasFDerivAt G (fderiv ℝ G y) (τ.toContinuousLinearMap y) := by
      have h3 : τ.toContinuousLinearMap y = y := hy
      rw [h3]
      exact hG.hasFDerivAt
    exact h2.comp y τ.toContinuousLinearMap.hasFDerivAt
  have h2 : HasFDerivAt (fun z => G (τ z)) (κ.toContinuousLinearMap.comp (fderiv ℝ G y)) y := by
    simp only [hGτ]
    exact κ.toContinuousLinearMap.hasFDerivAt.comp y hG.hasFDerivAt
  exact DFunLike.congr_fun (h1.unique h2) v

/-- The fixed points of an involution among the regular zeros of an equation that it respects form
a submanifold. -/
theorem isSubmanifold_fixed {τ : V →ₗ[ℝ] V} {κ : W →ₗ[ℝ] W} (hτ : ∀ v, τ (τ v) = v)
    (hκ : ∀ w, κ (κ w) = w) {G : V → W} (hG : ContDiff ℝ ∞ G) (hGτ : ∀ y, G (τ y) = κ (G y))
    {S : Set V} (hS : ∀ y, y ∈ S ↔ G y = 0 ∧ τ y = y)
    (hs : ∀ y ∈ S, Function.Surjective (fderiv ℝ G y)) {d : ℕ}
    (hd : finrank ℝ (LinearMap.ker (τ + 1)) + finrank ℝ (LinearMap.ker (κ - 1)) + d =
      finrank ℝ V) : HigherBord.IsSubmanifold d S := by
  let p : V →ₗ[ℝ] LinearMap.ker (τ + 1) := LinearMap.codRestrict _ ((2 : ℝ)⁻¹ • (1 - τ))
    fun v => by simp [hτ]
  let q : W →ₗ[ℝ] LinearMap.ker (κ - 1) := LinearMap.codRestrict _ ((2 : ℝ)⁻¹ • (1 + κ))
    fun w => by simp [hκ, add_comm]
  let P := LinearMap.toContinuousLinearMap p
  let Q := LinearMap.toContinuousLinearMap q
  have hp : ∀ v, (p v : V) = (2 : ℝ)⁻¹ • (v - τ v) := fun v => rfl
  have hq : ∀ w, (q w : W) = (2 : ℝ)⁻¹ • (w + κ w) := fun w => rfl
  intro y hy
  obtain ⟨hy0, hyτ⟩ := (hS y).1 hy
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
    (E := LinearMap.ker (τ + 1) × LinearMap.ker (κ - 1))
    (F := Fin (finrank ℝ (LinearMap.ker (τ + 1)) + finrank ℝ (LinearMap.ker (κ - 1))) → ℝ)
    (by simp)
  have hGy := hG.differentiable (by simp)
  have hF : HasFDerivAt (fun z => e (P z, Q (G z)))
      (e.toContinuousLinearMap.comp (P.prod (Q.comp (fderiv ℝ G y)))) y :=
    e.toContinuousLinearMap.hasFDerivAt.comp y
      (P.hasFDerivAt.prodMk (Q.hasFDerivAt.comp y (hGy y).hasFDerivAt))
  refine ⟨_, fun z => e (P z, Q (G z)), hd,
    e.contDiff.comp (P.contDiff.prodMk (Q.contDiff.comp hG)), ?_, univ, isOpen_univ, trivial, ?_⟩
  · rw [hF.fderiv]
    refine e.surjective.comp ?_
    rintro ⟨a, b⟩
    have hD := fderiv_apply_of_fixed (hGy y) hGτ hyτ
    have ha : τ a = -a := eq_neg_of_add_eq_zero_left a.2
    have hκ' : ∀ w : LinearMap.ker (κ - 1), κ w = w := fun w => sub_eq_zero.1 w.2
    obtain ⟨u, hu⟩ := hs y hy (b - q (fderiv ℝ G y a) : LinearMap.ker (κ - 1))
    refine ⟨a + (2 : ℝ)⁻¹ • (u + τ u), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change (p _ : V) = a
      rw [hp]
      simp only [map_add, map_smul, hτ, ha]
      module
    · have h1 : ∀ w : LinearMap.ker (κ - 1), q w = w := fun w => Subtype.ext (by
        rw [hq, hκ', ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])
      have h2 : fderiv ℝ G y (a + (2 : ℝ)⁻¹ • (u + τ u)) =
          fderiv ℝ G y a + (b - q (fderiv ℝ G y a) : LinearMap.ker (κ - 1)) := by
        rw [map_add, map_smul, map_add, hD, hu, hκ', ← two_smul ℝ, smul_smul,
          inv_mul_cancel₀ two_ne_zero, one_smul]
      change (q (fderiv ℝ G y _) : W) = b
      rw [h2, map_add, h1, add_sub_cancel]
  · rw [inter_univ, inter_univ]
    ext z
    have h0 : (2 : ℝ)⁻¹ ≠ 0 := by norm_num
    have h1 : p z = 0 ↔ τ z = z := by
      rw [← Subtype.coe_inj, hp, Submodule.coe_zero, smul_eq_zero_iff_right h0, sub_eq_zero,
        eq_comm]
    have h2 : τ z = z → (q (G z) = 0 ↔ G z = 0) := fun h => by
      rw [← Subtype.coe_inj, hq, Submodule.coe_zero, smul_eq_zero_iff_right h0, ← hGτ, h,
        ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero]
    rw [hS, mem_preimage, mem_singleton_iff, EmbeddingLike.map_eq_zero_iff, Prod.mk_eq_zero]
    change _ ↔ p z = 0 ∧ q (G z) = 0
    rw [h1, and_comm]
    exact and_congr_right fun h => (h2 h).symm

end Fixed

/-- The fixed vectors of an antilinear involution, and the vectors that it carries to their
negatives, have half the real dimension. -/
theorem finrank_ker_antilinear {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : V →ₗ[ℝ] V} (hτ : ∀ v, τ (τ v) = v) (hI : ∀ v, τ (Complex.I • v) = -(Complex.I • τ v)) :
    finrank ℝ (LinearMap.ker (τ - 1)) = finrank ℂ V ∧
      finrank ℝ (LinearMap.ker (τ + 1)) = finrank ℂ V := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  have hm : ∀ v, v ∈ LinearMap.ker (τ - 1) ↔ τ v = v := fun v => sub_eq_zero
  have hp : ∀ v, v ∈ LinearMap.ker (τ + 1) ↔ τ v = -v := fun v => add_eq_zero_iff_eq_neg
  have hII : ∀ v : V, Complex.I • Complex.I • v = -v := fun v => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  let e : LinearMap.ker (τ - 1) ≃ₗ[ℝ] LinearMap.ker (τ + 1) :=
    { toFun := fun v => ⟨Complex.I • (v : V), (hp _).2 (by rw [hI, (hm _).1 v.2])⟩
      invFun := fun v => ⟨-(Complex.I • (v : V)), (hm _).2 (by
        rw [map_neg, hI, (hp _).1 v.2, smul_neg, neg_neg])⟩
      map_add' := fun v w => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c v => Subtype.ext (smul_comm _ _ _)
      left_inv := fun v => Subtype.ext (by simp [hII])
      right_inv := fun v => Subtype.ext (by simp [hII]) }
  have h1 := e.finrank_eq
  have h2 : IsCompl (LinearMap.ker (τ - 1)) (LinearMap.ker (τ + 1)) := by
    refine ⟨Submodule.disjoint_def.2 fun v hv hv' => ?_, codisjoint_iff.2 (eq_top_iff.2 fun v _ =>
      Submodule.mem_sup.2 ⟨(2 : ℝ)⁻¹ • (v + τ v), ?_, (2 : ℝ)⁻¹ • (v - τ v), ?_, ?_⟩)⟩
    · have h := ((hm v).1 hv).symm.trans ((hp v).1 hv')
      have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel v
      exact (smul_eq_zero_iff_right two_ne_zero).1 h2
    · rw [hm, map_smul, map_add, hτ, add_comm]
    · rw [hp, map_smul, map_sub, hτ, ← smul_neg, neg_sub]
    · module
  have h3 := Submodule.finrank_add_eq_of_isCompl h2
  rw [finrank_real_of_complex] at h3
  omega

end SeidelSmith

noncomputable section

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- The mirror image conjugates inner products. -/
theorem inner_mirror (y z : Slice n) : ⟪mirror n y, mirror n z⟫_ℂ = conj ⟪y, z⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_inner, PiLp.inner_apply, PiLp.inner_apply, map_sum]
  refine Fintype.sum_equiv ((Equiv.refl _).prodCongr (Fin.revPerm.prodCongr Fin.revPerm)) _ _
    fun ⟨i, a, b⟩ => ?_
  rw [mirror_apply, mirror_apply, RCLike.inner_apply, RCLike.inner_apply]
  have h : (-1 : ℂ) ^ (i.val + 1 + a.val + b.val) * (-1) ^ (i.val + 1 + a.val + b.val) = 1 := by
    rw [← mul_pow]
    simp
  simp only [map_mul, map_pow, map_neg, map_one, Complex.conj_conj]
  change _ = conj (z.1 (i, a.rev, b.rev)) * y.1 (i, a.rev, b.rev)
  linear_combination (conj (z.1 (i, a.rev, b.rev)) * y.1 (i, a.rev, b.rev)) * h

/-- The mirror image as a real linear map. -/
def realMirror (n : ℕ) : Slice n →L[ℝ] Slice n :=
  (AddMonoidHomClass.toAddMonoidHom (mirror n)).toRealLinearMap (mirror n).continuous

private theorem realMirror_apply (y : Slice n) : realMirror n y = mirror n y :=
  rfl

/-- The effect of the mirror image on the coefficients of the characteristic polynomial. -/
def coeffMirror (m : ℕ) : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ where
  toFun c k := (-1) ^ k.val * conj (c k)
  map_add' c d := funext fun k => by simp [mul_add]
  map_smul' r c := funext fun k => by simp; ring

private theorem coeffMirror_coeffMirror {m : ℕ} (c : Fin m → ℂ) :
    coeffMirror m (coeffMirror m c) = c := funext fun k => by
  change (-1) ^ k.val * conj ((-1) ^ k.val * conj (c k)) = c k
  rw [map_mul, Complex.conj_conj, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
  simp

/-- The mirror image and the adjoint quotient. -/
theorem adjointQuotient_mirror (y : Slice n) :
    adjointQuotient n (mirror n y) = coeffMirror _ (adjointQuotient n y) := funext fun k => by
  change _ = (-1) ^ k.val * conj (adjointQuotient n y k)
  rw [adjointQuotient_apply, adjointQuotient_apply, det_blockPolynomial_mirror,
    show (-X : ℂ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, coeff_map, mul_comm]

/-- The points of a fibre over distinct points that are their own mirror images form a submanifold
of half the dimension. -/
theorem isSubmanifold_mirror_eq (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hμ : ∑ k, μ k = 0)
    (hi : Function.Injective μ) :
    HigherBord.IsSubmanifold (2 * n) {y | y ∈ fibre n μ ∧ mirror n y = y} := by
  intro y₀ hy₀
  let c := adjointQuotient n y₀
  have hc : coeffMirror _ c = c := by rw [← adjointQuotient_mirror, hy₀.2]
  have hf : ∀ y, y ∈ fibre n μ ↔ adjointQuotient n y - c = 0 := fun y => by
    have h := hy₀.1
    rw [fibre_eq_preimage hn hμ, mem_preimage, mem_singleton_iff] at h ⊢
    rw [sub_eq_zero, ← h]
  have h1 := SeidelSmith.finrank_ker_antilinear (τ := (realMirror n : Slice n →ₗ[ℝ] Slice n))
    mirror_mirror fun v => by
      change mirror n _ = -(Complex.I • mirror n v)
      rw [map_smulₛₗ, Complex.conj_I, neg_smul]
  have h2 := SeidelSmith.finrank_ker_antilinear coeffMirror_coeffMirror
    fun v : Fin (2 * n - 1) → ℂ => funext fun k => by
      change (-1) ^ k.val * conj (Complex.I * v k) = -(Complex.I * ((-1) ^ k.val * conj (v k)))
      rw [map_mul, Complex.conj_I]
      ring
  have hd := (contDiff_adjointQuotient n).differentiable (by simp)
  refine SeidelSmith.isSubmanifold_fixed (τ := (realMirror n : Slice n →ₗ[ℝ] Slice n)) mirror_mirror
    coeffMirror_coeffMirror (G := fun y => adjointQuotient n y - c)
    ((((contDiff_adjointQuotient n).of_le le_top).restrict_scalars ℝ).sub contDiff_const)
    (fun y => ?_) (fun y => and_congr_left' (hf y)) (fun y hy => ?_) ?_ y₀ hy₀
  · rw [map_sub, hc, ← adjointQuotient_mirror]
    rfl
  · rw [fderiv_sub_const, (hd y).fderiv_restrictScalars ℝ]
    exact (forall_surjective_fderiv_iff hn hμ).2 hi y hy.1
  · rw [h1.2, h2.1, finrank_real_of_complex, finrank_slice, finrank_fin_fun]
    omega

/-- The matrix of a point that is its own mirror image is bounded on the imaginary axis by its
determinant. -/
theorem norm_eval_blockPolynomial_sq_le {y : Slice n} (hy : mirror n y = y) (x : ℝ)
    (a b : Fin 2) : ‖(blockPolynomial y a b).eval (x * Complex.I)‖ ^ 2 ≤
      ‖(blockPolynomial y).det.eval (x * Complex.I)‖ := by
  have h (a b : Fin 2) : (blockPolynomial y a b).eval (x * Complex.I) =
      (-1) ^ (n + a.val + b.val) * conj ((blockPolynomial y a.rev b.rev).eval (x * Complex.I)) := by
    have h1 : -(x * Complex.I) = conj (x * Complex.I) := by simp
    nth_rewrite 1 [← hy]
    rw [blockPolynomial_mirror, eval_mul, eval_comp, eval_neg, eval_X, h1, eval_map,
      eval₂_at_apply]
    simp
  have h1 : ‖(blockPolynomial y).det.eval (x * Complex.I)‖ =
      ‖(blockPolynomial y 0 0).eval (x * Complex.I)‖ ^ 2 +
        ‖(blockPolynomial y 0 1).eval (x * Complex.I)‖ ^ 2 := by
    have h2 : (blockPolynomial y).det.eval (x * Complex.I) =
        (-1) ^ n * ((‖(blockPolynomial y 0 0).eval (x * Complex.I)‖ ^ 2 +
          ‖(blockPolynomial y 0 1).eval (x * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
      have h3 := h 1 1
      have h4 := h 1 0
      rw [Matrix.det_fin_two, eval_sub, eval_mul, eval_mul, h3, h4]
      push_cast
      rw [← Complex.mul_conj', ← Complex.mul_conj']
      simp [pow_add]
      ring
    rw [h2, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have h5 (a b : Fin 2) : ‖(blockPolynomial y a b).eval (x * Complex.I)‖ =
      ‖(blockPolynomial y a.rev b.rev).eval (x * Complex.I)‖ := by
    rw [h a b, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_conj]
  rw [h1]
  have h6 := h5 1 1
  have h7 := h5 1 0
  fin_cases a <;> fin_cases b
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by positivity)
  · exact (congrArg (· ^ 2) h7).le.trans (le_add_of_nonneg_left (by positivity))
  · exact (congrArg (· ^ 2) h6).le.trans (le_add_of_nonneg_right (by positivity))

/-- The points of a fibre that are their own mirror images form a compact set. -/
private theorem isCompact_mirror_eq (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hμ : ∑ k, μ k = 0) :
    IsCompact {y | y ∈ fibre n μ ∧ mirror n y = y} := by
  let x : Fin n → ℂ := fun k => ((k : ℝ) : ℂ) * Complex.I
  have hx : Function.Injective x := fun k l h => Fin.ext (by simpa [x] using h)
  -- the values of the lower terms at `n` points of the imaginary axis
  let Φ : Slice n →ₗ[ℂ] (Fin n × Fin 2 × Fin 2 → ℂ) := LinearMap.pi fun p =>
    leval (x p.1) ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] p.2.1 p.2.2 ∘ₗ tail
  have hΦ : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot'.2 fun y hy => by
    have h1 : ∀ a b, tail y a b = 0 := fun a b =>
      eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hx.injOn
        (by simpa using degree_tail_lt y a b) fun k _ => congrFun hy (k, a, b)
    refine Subtype.ext (PiLp.ext fun ⟨i, a, b⟩ => ?_)
    rw [← coeff_tail, h1]
    rfl
  obtain ⟨K, -, hK⟩ := Φ.exists_antilipschitzWith hΦ
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_fibre hn hμ).inter
    (isClosed_eq (mirror n).continuous continuous_id)) ((hK.isBounded_preimage
      (Bornology.IsBounded.pi fun p => Metric.isBounded_closedBall (x := (0 : ℂ))
        (r := ‖(Matrix.scalar (Fin 2) (X ^ n : ℂ[X]) p.2.1 p.2.2).eval (x p.1)‖ +
          √‖(∏ k, (X - C (μ k))).eval (x p.1)‖))).subset fun y hy => ?_)
  refine mem_univ_pi.2 fun p => mem_closedBall_zero_iff.2 ?_
  have h1 : Φ y p = (Matrix.scalar (Fin 2) (X ^ n : ℂ[X]) p.2.1 p.2.2).eval (x p.1) -
      (blockPolynomial y p.2.1 p.2.2).eval (x p.1) := by
    rw [← eval_sub, blockPolynomial, Matrix.sub_apply, sub_sub_cancel]
    rfl
  rw [h1, ← (mem_fibre_iff hμ y).1 hy.1]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (Real.le_sqrt_of_sq_le
    (norm_eval_blockPolynomial_sq_le hy.2 _ _ _)))

/-- The regular fibres have the complex dimension `2n`. -/
theorem finrank_tangent_fibre (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ} (hi : Function.Injective μ)
    {y : Slice n} (hy : y ∈ fibre n μ) : finrank ℝ (tangent (fibre n μ) y) = 2 * (2 * n) := by
  obtain ⟨h1, h2⟩ := mem_tangent_fibre_iff hn hi hy
  have h3 : tangent (fibre n μ) y = (LinearMap.ker
      (fderiv ℂ (adjointQuotient n) y).toLinearMap).restrictScalars ℝ := Submodule.ext h2
  rw [h3]
  exact (finrank_real_of_complex _).trans
    (congrArg (2 * ·) (finrank_ker_fderiv_adjointQuotient h1))

/-- The tangent vectors of a set of points that are their own mirror images are so too. -/
theorem mirror_eq_of_mem_tangent {L : Set (Slice n)} (hL : ∀ y ∈ L, mirror n y = y) {y v : Slice n}
    (hy : y ∈ L) (hv : v ∈ tangent L y) : mirror n v = v := by
  have h1 := (realMirror n).hasFDerivWithinAt (s := L) (x := y)
  have h2 := (hasFDerivWithinAt_id (𝕜 := ℝ) y L).congr hL (hL y hy)
  exact (Submodule.span_le (p := LinearMap.eqLocus (realMirror n : Slice n →ₗ[ℝ] Slice n)
    LinearMap.id)).2 (h1.unique_on h2) hv

/-- **The points of a fibre over distinct points that are their own mirror images form a compact
exact Lagrangian submanifold.** -/
theorem isCompactExactLagrangian_mirror_eq (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ}
    (hμ : ∑ k, μ k = 0) (hi : Function.Injective μ) :
    IsCompactExactLagrangian (fibre n μ) {y | y ∈ fibre n μ ∧ mirror n y = y} := by
  have h0 : ∀ {v w : Slice n}, mirror n v = v → mirror n w = w → symplecticForm v w = 0 :=
      fun {v w} hv hw => by
    have h := inner_mirror v w
    rw [hv, hw] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  refine ⟨(isRegularFibre_fibre hn hi).isSymplecticSubmanifold, fun y hy => hy.1,
    isCompact_mirror_eq hn hμ, ⟨2 * n, isSubmanifold_mirror_eq hn hμ hi, fun y hy =>
      finrank_tangent_fibre hn hi hy.1⟩, fun y hy v hv w hw =>
      h0 (mirror_eq_of_mem_tangent (fun z hz => hz.2) hy hv)
        (mirror_eq_of_mem_tangent (fun z hz => hz.2) hy hw),
    fun _ => 0, contDiff_const, fun y hy v hv => ?_⟩
  rw [liouvilleForm, h0 hy.2 (mirror_eq_of_mem_tangent (fun z hz => hz.2) hy hv)]
  simp

end FurtherTheory.SymplecticKhovanov
