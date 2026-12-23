/-
The volume forms of the fibres at the poles of small spheres.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.PolePhase
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Arcs

/-!
# Volume forms at the poles

Three points `-η`, `0`, `η` are close together.  In the coordinates near the double locus the volume
form of the fibre is at the poles of the small spheres a multiple of that of the smaller fibre and a
form in the matrices, and the squared phase of the factor is nearly constant.

## Main results

* `SymplecticKhovanov.fibreVolume_chart`: the volume form in coordinates.
* `SymplecticKhovanov.eventually_volume_strandChart`: at the poles.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Matrix Module Polynomial
open FurtherProofs.SeidelSmith SeidelSmith
open scoped ContDiff Matrix.Norms.Frobenius Topology

noncomputable section

namespace SymplecticKhovanov

/-- The volume form of a fibre in coordinates by a smaller slice and matrices. -/
theorem fibreVolume_chart {j : ℕ} {D : Slice (j + 1) × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (j + 2)}
    {y : Slice (j + 2)} (hy : Surjective (fderiv ℂ (adjointQuotient (j + 2)) y)) {Q : Slice (j + 1)}
    (hQ : Surjective (fderiv ℂ (adjointQuotient (j + 1)) Q)) {m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hm : ∀ i, fderiv ℂ (adjointQuotient (j + 2)) y (D (0, m i)) = 0)
    {M B : Matrix (Fin 2) (Fin 2) ℂ} {r t : ℝ} (hr : matrixBasis.det (Sum.elim m ![M, B]) = r)
    {g : Fin (2 * (j + 1) - 1 + 2) → ℂ} (ht : t ≠ 0)
    (hM : fderiv ℂ (adjointQuotient (j + 2)) y (D (0, M)) = (t : ℂ) • g)
    {w : Fin (2 * (j + 1) - 1) → Slice (j + 1)} {κ : ℂ} (hκ : κ ≠ 0) (hκ' : κ = chartRatio D y Q w
      ![g, fderiv ℂ (adjointQuotient (j + 2)) y (D (0, B))]) {v : Fin (2 * (j + 1)) → Slice (j + 1)}
    (hv : ∀ i, fderiv ℂ (adjointQuotient (j + 1)) Q (v i) = 0)
    {l : Fin (2 * (j + 1)) → Matrix (Fin 2) (Fin 2) ℂ}
    (hl : ∀ i, fderiv ℂ (adjointQuotient (j + 2)) y (D (v i, l i)) = 0) :
    fibreVolume (j + 2) y (Fin.append (n := 2) (fun i => D (v i, l i)) fun i => D (0, m i)) =
      κ * (r / t : ℝ) * fibreVolume (j + 1) Q v := by
  have h1 := det_mul_fibreVolume hy hQ hv hl hm w ![M, B]
  rw [hr] at h1
  generalize hG : (![g, fderiv ℂ (adjointQuotient (j + 2)) y (D (0, B))] : Fin 2 → _) = G at hκ'
  have h2 : (Pi.basisFun ℂ (Fin (2 * (j + 1) - 1 + 2))).det (Fin.append
      (fun i => fderiv ℂ (adjointQuotient (j + 2)) y (D (w i, 0))) fun i =>
        fderiv ℂ (adjointQuotient (j + 2)) y (D (0, ![M, B] i))) = t * baseDet D y w G := by
    have h2 := (Pi.basisFun ℂ (Fin (2 * (j + 1) - 1 + 2))).det.map_smul_univ
      (Fin.append (fun _ => 1) ![(t : ℂ), 1])
      (Fin.append (fun i => fderiv ℂ (adjointQuotient (j + 2)) y (D (w i, 0))) G)
    rw [Fin.prod_univ_add] at h2
    simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, smul_eq_mul] at h2
    refine Eq.trans (congrArg _ (funext fun i => ?_)) h2
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left, Fin.append_left, one_smul]
    · rw [Fin.append_right, Fin.append_right, Fin.append_right, ← hG]
      fin_cases i
      exacts [hM, (one_smul ℂ _).symm]
  rw [chartRatio] at hκ'
  have h3 : baseDet D y w G ≠ 0 := (div_ne_zero_iff.1 (hκ' ▸ hκ)).2
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  refine mul_left_cancel₀ (mul_ne_zero ht' h3) ((congrArg (· * _) h2.symm).trans (h1.trans ?_))
  rw [hκ']
  push_cast
  field_simp

/-- **The volume forms at the poles.** -/
theorem eventually_volume_strandChart {n : ℕ} (hn : 1 ≤ n) {c : Fin (2 * n) → ℂ} (hc : Injective c)
    {k : Fin (2 * n)} (hk : c k = 0) {Q₀ : Slice n} (hQ₀ : Q₀ ∈ fibre n c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ × Slice n in 𝓝 (0, Q₀), x.1 ≠ 0 → x.2 ∈ fibre n c → ∀ {P z},
      P = strandProjection c k x.2 → z = (x.2, x.1 • (1 - P)) →
      ∀ {χ : Slice (n + 1) →L[ℂ] Fin (2 * (n + 1) - 1) → ℂ}
        {D : Slice n × Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Slice (n + 1)},
      χ = fderiv ℂ (adjointQuotient (n + 1)) (strandChart c k z) → Surjective χ →
      D = fderiv ℂ (strandChart c k) z → ∀ {m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ}, s ≠ 0 →
        matrixBasis.det (Sum.elim m ![P, 1 - P]) = s → (∀ i, χ (D (0, m i)) = 0) →
        ∃ κ : ℂ, κ ≠ 0 ∧ (∃ τ : ℝ, |τ| ≤ δ ∧
          κ ^ 2 / (‖κ‖ : ℂ) ^ 2 = productPhase n * Circle.exp (2 * Real.pi * τ)) ∧
          ∀ (v : Fin (2 * n) → Slice n) (l : Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ),
            (∀ i, fderiv ℂ (adjointQuotient n) x.2 (v i) = 0) → (∀ i, χ (D (v i, l i)) = 0) →
              fibreVolume (n + 1) (strandChart c k z) (Fin.append (n := 2) (fun i => D (v i, l i))
                fun i => D (0, m i)) = κ * fibreVolume n x.2 v := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hS : strandChart c k = cubicChart (place c) (c k) (rootWeight c k) := by
    rw [hk]
    rfl
  have hS' : strandProjection c k = rootProjection (place c) (c k) (rootWeight c k) := by
    rw [hk]
    rfl
  have hΨ : ContDiff ℂ ω (strandChart c k) := contDiff_cubicChart_apply _ _ _
  have hPc : Continuous (strandProjection c k) :=
    contDiff_rootProjection.continuous.comp (Continuous.prodMk_right (place c, 0, rootWeight c k))
  let Z : ℝ × Slice (j + 1) → Slice (j + 1) × Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    (x.2, x.1 • (1 - strandProjection c k x.2))
  have hZ : Continuous Z := continuous_snd.prodMk
    (continuous_fst.smul (continuous_const.sub (hPc.comp continuous_snd)))
  have hZ0 : Z (0, Q₀) = (Q₀, 0) := by simp [Z]
  let g : Fin (2 * (j + 1) - 1 + 2) → ℂ :=
    toFn _ (∏ i ∈ Finset.univ.erase k, (X - C (c i + place c)))
  obtain ⟨ρ, hρ, h1⟩ := exists_exp_of_dist_lt hδ
  have h0 : ∀ Q, strandChart c k (Q, 0) = linearChart (place c) 0 0 0 (Q, 0) := fun Q => by
    simp only [hS, cubicChart_zero (t := 0), linearChart, linearModel_zero]
  have hr := cubicChart_core hc hQ₀ (k₀ := k) (P := strandProjection c k Q₀)
    (by rw [hS']; rfl) fun i hi h => hi (hc (h.trans hk.symm))
  rw [← hS] at hr
  filter_upwards [eventually_dist_chartRatio_lt (x₀ := ((0 : ℝ), Q₀)) (e := place c)
    (D := fun x => fderiv ℂ (strandChart c k) (Z x)) (y := fun x => strandChart c k (Z x))
    (q := Prod.snd) (g := fun _ => g) (B := fun x => strandProjection c k x.2)
    ((hΨ.continuous_fderiv (by simp)).comp hZ).continuousAt (hΨ.continuous.comp hZ).continuousAt
    continuousAt_snd continuousAt_const (hPc.comp continuous_snd).continuousAt
    (mem_tangent_fibre_iff (by omega) hc hQ₀).1
    (by rw [hZ0]; exact fderiv_core (hΨ.differentiable (by simp) _) h0)
    (by rw [hZ0, h0, blockPolynomial_linearChart (Matrix.trace_zero _ _)]) (by rw [hZ0]; exact hr)
    one_ne_zero hρ] with ⟨a, Q⟩ ⟨w, κ, hκ0, hκ, hx⟩ ha hQ P z hP hz χ D hχ hχs hD m s hs hdet hm
  simp only at ha hQ hP hz hx ⊢
  subst hP hz
  rw [show Z (a, Q) = (Q, a • (1 - strandProjection c k Q)) from rfl, ← hD] at hκ
  obtain ⟨P, hP⟩ : ∃ P, P = strandProjection c k Q := ⟨_, rfl⟩
  rw [← hP] at hχ hD hdet hκ ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = strandChart c k (Q, a • (1 - P)) := ⟨_, rfl⟩
  rw [← hy] at hχ hκ ⊢
  subst hχ
  -- the direction in which one root moves
  have h2 : fderiv ℂ (adjointQuotient (j + 2)) y (D (0, 1 - P + (2 * a : ℂ) • P)) =
      ((2 * a ^ 2 : ℝ) : ℂ) • g := by
    have h2 := fderiv_adjointQuotient_cubicChart_pole hc hQ (k₀ := k) (P := P)
      (by rw [hP, hS']; rfl) a 0
    rw [zero_smul, add_zero, Complex.coe_smul, ← hS, ← hy, ← hD, hk] at h2
    rw [h2]
    congr 1
    push_cast
    ring
  have h3 : matrixBasis.det (Sum.elim m ![1 - P + (2 * a : ℂ) • P, P]) = (-s : ℝ) := by
    have h3 := det_sumElim matrixBasis m ![P, 1 - P] !![2 * a, 1; 1, 0]
    rw [hdet, Matrix.det_fin_two_of] at h3
    refine Eq.trans (congrArg _ (congrArg _ (funext fun i => ?_))) (h3.trans ?_)
    · fin_cases i <;> simp [Fin.sum_univ_two, add_comm]
    · push_cast
      ring
  have ht : (2 * a ^ 2 : ℝ) ≠ 0 := by positivity
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, (ζ : ℂ) = κ ^ 2 / (‖κ‖ : ℂ) ^ 2 :=
    ⟨⟨_, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, norm_pow, norm_pow, Complex.norm_real, norm_norm,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 hκ0))])⟩, rfl⟩
  obtain ⟨τ, hτ, h4⟩ := h1 (ζ / productPhase (j + 1)) (by
    rw [Circle.coe_div, hζ, dist_eq_norm, div_sub_one (productPhase (j + 1)).coe_ne_zero, norm_div,
      Circle.norm_coe, div_one, ← dist_eq_norm]
    exact hx)
  have hr : (-s / (2 * a ^ 2) : ℝ) ≠ 0 := div_ne_zero (neg_ne_zero.2 hs) ht
  refine ⟨κ * (-s / (2 * a ^ 2) : ℝ), mul_ne_zero hκ0 (Complex.ofReal_ne_zero.2 hr), ⟨τ, hτ, ?_⟩,
    fun v l hv hl => fibreVolume_chart (D := D.toLinearMap) hχs
      (mem_tangent_fibre_iff (by omega) hc hQ).1 hm h3 ht h2 hκ0 hκ hv hl⟩
  generalize (-s / (2 * a ^ 2) : ℝ) = r at hr
  rw [h4, ← Circle.coe_mul, mul_div_cancel, hζ, norm_mul, Complex.ofReal_mul, mul_pow, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow |r|, sq_abs, Complex.ofReal_pow,
    mul_div_mul_right _ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hr))]

end SymplecticKhovanov
