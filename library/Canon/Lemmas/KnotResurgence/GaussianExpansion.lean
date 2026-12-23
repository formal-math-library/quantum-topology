/-
The exponential series at the critical points come from the integrand of the state integral.
-/
import Canon.KnotResurgence.GaloisFamily
import Canon.Lemmas.KnotResurgence.QuadraticForm

/-!
# Formal Gaussian integration at the critical points

The integrand of Dimofte and Garoufalidis's state integral is the exponential of
`W₀(Z) / ħ + W₁(Z) + ⋯`.  At a critical point `Z` of `W₀` formal Gaussian integration gives the
series `exp (W₀(Z) / ħ) c (1 + ⋯)`, where `c² = exp (2 W₁(Z)) / (det B det H)` for the Hessian `H`
of `-W₀`.

## Main results

* `NeumannZagierDatum.isSolutionFamily_iff_gaussian`
* `NeumannZagierDatum.isGaloisFamily_iff_gaussian`: the members at a set of critical points.
-/

open Complex Matrix

open scoped Real

noncomputable section

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The vector `B⁻¹ ν` of the linear part of the exponent. -/
abbrev linearPart : ι → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)

/-- The Hessian of the leading exponent at the shapes `z`, with the opposite sign. -/
abbrev hessian (z : ι → ℂ) : Matrix ι ι ℂ := -D.quadraticMatrix + diagonal fun j => 1 / (1 - z j)

variable {D} (hB : D.B.det ≠ 0) {Z Z'' : ι → ℂ}

include hB

/-- Multiplication by `B` gives the gluing equations for the logarithms. -/
theorem stationary_iff : D.quadraticMatrix *ᵥ Z + Z'' = (π * I : ℂ) • D.linearPart ↔
    ∀ i, ∑ j, ((D.A i j : ℂ) * Z j + (D.B i j : ℂ) * Z'' j) = π * I * D.ν i := by
  have hu := isUnit_iff_ne_zero.2 (ConjectureProofs.Resurgence.det_map_cast_ne_zero hB)
  rw [← (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hu)).eq_iff, mulVec_add,
    mulVec_smul, mulVec_mulVec, mulVec_mulVec, quadraticMatrix, mul_nonsing_inv_cancel_left _ _ hu,
    mul_nonsing_inv _ hu, one_mulVec, funext_iff]
  simp [mulVec, dotProduct, Finset.sum_add_distrib]

theorem linearPart_eq : D.linearPart =
    D.quadraticMatrix *ᵥ (fun j => (D.f j : ℂ)) + fun j => (D.f'' j : ℂ) := by
  have hu := isUnit_iff_ne_zero.2 (ConjectureProofs.Resurgence.det_map_cast_ne_zero hB)
  have h : (fun j => (D.ν j : ℂ)) = D.A.map (Int.cast : ℤ → ℂ) *ᵥ (fun j => (D.f j : ℂ)) +
      D.B.map (Int.cast : ℤ → ℂ) *ᵥ fun j => (D.f'' j : ℂ) := by
    funext i
    rw [← D.flattening]
    simp [mulVec, dotProduct]
  rw [linearPart, h, mulVec_add, mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec,
    quadraticMatrix]

theorem dotProduct_linearPart (h : D.quadraticMatrix *ᵥ Z + Z'' = (π * I : ℂ) • D.linearPart) :
    Z ⬝ᵥ D.linearPart = π * I * ((fun j => (D.f j : ℂ)) ⬝ᵥ D.linearPart) +
      ∑ j, (Z j * D.f'' j - D.f j * Z'' j) := by
  have hs : Z ⬝ᵥ D.quadraticMatrix *ᵥ (fun j => (D.f j : ℂ)) =
      (fun j => (D.f j : ℂ)) ⬝ᵥ D.quadraticMatrix *ᵥ Z := by
    rw [dotProduct_mulVec, ← mulVec_transpose,
      ConjectureProofs.Resurgence.quadraticMatrix_transpose D hB, dotProduct_comm]
  have hZ : D.quadraticMatrix *ᵥ Z = (π * I : ℂ) • D.linearPart - Z'' := eq_sub_of_add_eq h
  conv_lhs => rw [linearPart_eq hB, dotProduct_add, hs, hZ, dotProduct_sub, dotProduct_smul]
  simp only [dotProduct, Finset.sum_sub_distrib, smul_eq_mul]
  ring

/-- The leading exponent at a critical point is the printed formula, up to a multiple of `π² / 2`
that is the same at all points. -/
theorem leadingExponent_eq (h : D.quadraticMatrix *ᵥ Z + Z'' = (π * I : ℂ) • D.linearPart)
    (L : ι → ℂ) : -(π ^ 2 / 2) * ((fun j => (D.f j : ℂ)) ⬝ᵥ D.linearPart) -
        π * I * (Z ⬝ᵥ D.linearPart) + Z ⬝ᵥ D.quadraticMatrix *ᵥ Z / 2 + ∑ j, L j =
      ∑ j, (L j - (Z j - π * I * D.f j) * (Z'' j + π * I * D.f'' j) / 2) +
        π ^ 2 / 2 * ((∑ j, D.f j * D.f'' j : ℤ) : ℂ) := by
  rw [show D.quadraticMatrix *ᵥ Z = (π * I : ℂ) • D.linearPart - Z'' from eq_sub_of_add_eq h,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_linearPart hB h]
  have e : ∑ j, (L j - (Z j - π * I * D.f j) * (Z'' j + π * I * D.f'' j) / 2) +
      π ^ 2 / 2 * ((∑ j, D.f j * D.f'' j : ℤ) : ℂ) = ∑ j, L j - Z ⬝ᵥ Z'' / 2 -
        π * I / 2 * ∑ j, (Z j * D.f'' j - D.f j * Z'' j) := by
    rw [dotProduct, Int.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    linear_combination ((π : ℂ) ^ 2 / 2 * D.f j * D.f'' j) * I_sq
  rw [e]
  linear_combination (-(π : ℂ) ^ 2 / 2 * ((fun j => (D.f j : ℂ)) ⬝ᵥ D.linearPart)) * I_sq

/-- **The one-loop invariant** is the determinant of the Hessian times the next term of the
integrand at the critical point. -/
theorem exp_mul_oneLoop (h : D.quadraticMatrix *ᵥ Z + Z'' = (π * I : ℂ) • D.linearPart)
    (hZ : ∀ j, exp (Z j) = D.z j ∧ exp (Z'' j) = 1 - 1 / D.z j) :
    exp (π * I * ((fun j => (D.f j : ℂ)) ⬝ᵥ D.linearPart) - Z ⬝ᵥ D.linearPart - ∑ j, Z'' j) *
        (2 * D.oneLoop) =
      (-1) ^ Fintype.card ι * (D.B.det * (D.hessian D.z).det) := by
  have hu := isUnit_iff_ne_zero.2 (ConjectureProofs.Resurgence.det_map_cast_ne_zero hB)
  have hd : D.A.map (Int.cast : ℤ → ℂ) * diagonal (fun j => 1 - 1 / D.z j) +
      D.B.map (Int.cast : ℤ → ℂ) * diagonal (fun j => (D.z j)⁻¹) =
      D.B.map (Int.cast : ℤ → ℂ) * (-D.hessian D.z * diagonal fun j => 1 - 1 / D.z j) := by
    have hz (j) : -(1 / (1 - D.z j)) * (1 - 1 / D.z j) = (D.z j)⁻¹ := by
      have h0 := (D.z_ne j).1
      have h1 : 1 - D.z j ≠ 0 := sub_ne_zero.2 (D.z_ne j).2.symm
      field_simp
      ring
    rw [hessian, neg_add, neg_neg, add_mul, diagonal_neg, diagonal_mul_diagonal, mul_add,
      quadraticMatrix, mul_assoc, mul_nonsing_inv_cancel_left _ _ hu]
    simp only [hz]
  have he : exp (π * I * ((fun j => (D.f j : ℂ)) ⬝ᵥ D.linearPart) - Z ⬝ᵥ D.linearPart -
      ∑ j, Z'' j) * (∏ j, (1 - 1 / D.z j)) *
        (∏ j, D.z j ^ D.f'' j * (1 - 1 / D.z j) ^ (-D.f j)) = 1 := by
    have e (j) : D.z j ^ D.f'' j * (1 - 1 / D.z j) ^ (-D.f j) =
        exp (Z j * D.f'' j - D.f j * Z'' j) := by
      rw [← (hZ j).2, ← (hZ j).1, ← exp_int_mul, ← exp_int_mul, ← exp_add]
      congr 1
      push_cast
      ring
    rw [dotProduct_linearPart hB h, ← Finset.prod_congr rfl fun j _ => (hZ j).2,
      Finset.prod_congr rfl fun j _ => e j, ← exp_sum, ← exp_sum, ← exp_add, ← exp_add,
      exp_eq_one_iff]
    exact ⟨0, by push_cast; ring⟩
  have hB' : (D.B.map (Int.cast : ℤ → ℂ)).det = D.B.det := ((Int.castRingHom ℂ).map_det D.B).symm
  rw [oneLoop, hd, det_mul, det_mul, det_neg, det_diagonal, hB']
  linear_combination ((-1) ^ Fintype.card ι * (D.B.det * (D.hessian D.z).det)) * he

omit hB in
/-- **The series at the critical points are the expansions of the integrand of the state integral by
formal Gaussian integration.**  With `b = B⁻¹ ν` and `Q = B⁻¹ A` the exponent of the integrand is
`W₀(Z) / ħ + W₁(Z) + ⋯`, and `Z` is a critical point of `W₀`.  Up to the common prefactor of Dimofte
and Garoufalidis, the exponent of the series is `W₀(Z)`, and the square of its constant is
`exp (2 W₁(Z)) / (det B det H)` for the Hessian `H` of `-W₀` at `Z`. -/
theorem isSolutionFamily_iff_gaussian
    {F : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints} {b f : ι → ℂ}
    {Q : Matrix ι ι ℂ} {H : (ι → ℂ) → Matrix ι ι ℂ} {W₀ W₁ : (ι → ℂ) → (ι → ℂ) → ℂ}
    (hb : b = (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)) (hf : ∀ j, f j = D.f j)
    (hQ : Q = (D.B.map (Int.cast : ℤ → ℂ))⁻¹ * D.A.map (Int.cast : ℤ → ℂ))
    (hH : ∀ z, H z = -Q + diagonal fun j => 1 / (1 - z j))
    (hW₀ : ∀ Z Z'', W₀ Z Z'' = -(π ^ 2 / 2) * (f ⬝ᵥ b) - π * I * (Z ⬝ᵥ b) + Z ⬝ᵥ Q *ᵥ Z / 2 +
      ∑ j, (dilog (exp (-Z j)) + (Z'' j - log (1 - exp (-Z j))) * Z j))
    (hW₁ : ∀ Z Z'', W₁ Z Z'' = π * I / 2 * (f ⬝ᵥ b) - Z ⬝ᵥ b / 2 - ∑ j, Z'' j / 2) :
    D.IsSolutionFamily F ↔ D.B.det ≠ 0 ∧ ∃ (m n : ℤ) (ω : ℂ), ω ^ 4 = 1 ∧
      ∀ p : D.nondegenerateCriticalPoints, ∃ Z Z'' : ι → ℂ,
        (∀ j, exp (Z j) = (p : ι → ℂ) j ∧ exp (Z'' j) = 1 - exp (-Z j)) ∧
        -(π * I : ℂ) • b + Q *ᵥ Z + Z'' = 0 ∧ F.action p = m * (π ^ 2 / 6 : ℝ) + W₀ Z Z'' ∧
        ∃ c : ℂ, c ^ 2 * (D.B.det * (H p).det) = ω * exp (2 * W₁ Z Z'') ∧
          F.series p =
            c • PowerSeries.rescale (2 * π * I) ((D.atCriticalPoint p.2.1).normalisedSeries n) := by
  obtain rfl : f = fun j => (D.f j : ℂ) := funext hf
  obtain rfl : b = D.linearPart := hb
  obtain rfl : Q = D.quadraticMatrix := hQ
  obtain rfl : H = D.hessian := funext hH
  refine and_congr_right fun hB => ?_
  let k : ℤ := ∑ j, D.f j * D.f'' j
  have hN : ((-1 : ℂ) ^ Fintype.card ι) * (-1) ^ Fintype.card ι = 1 := by
    rw [← mul_pow]
    simp
  have h4 (ω : ℂ) (hω : ω ^ 4 = 1) : ((-1) ^ Fintype.card ι * ω) ^ 4 = 1 := by
    rw [mul_pow, hω, mul_one, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have key (m n : ℤ) (ω : ℂ) (p : D.nondegenerateCriticalPoints) :
      ((D.atCriticalPoint p.2.1).IsLeadingValue m (F.action p) ∧
        ∃ c : ℂ, c ^ 2 * (2 * (D.atCriticalPoint p.2.1).oneLoop) = ω ∧ F.series p =
          c • PowerSeries.rescale (2 * π * I) ((D.atCriticalPoint p.2.1).normalisedSeries n)) ↔
      ∃ Z Z'' : ι → ℂ, (∀ j, exp (Z j) = (p : ι → ℂ) j ∧ exp (Z'' j) = 1 - exp (-Z j)) ∧
        -(π * I : ℂ) • D.linearPart + D.quadraticMatrix *ᵥ Z + Z'' = 0 ∧
        F.action p = (m - 3 * k : ℤ) * (π ^ 2 / 6 : ℝ) + W₀ Z Z'' ∧
        ∃ c : ℂ, c ^ 2 * (D.B.det * (D.hessian p).det) =
            (-1) ^ Fintype.card ι * ω * exp (2 * W₁ Z Z'') ∧
          F.series p = c • PowerSeries.rescale (2 * π * I)
            ((D.atCriticalPoint p.2.1).normalisedSeries n) := by
    set D' := D.atCriticalPoint p.2.1
    have hst (Z Z'' : ι → ℂ) :
        -(π * I : ℂ) • D.linearPart + D.quadraticMatrix *ᵥ Z + Z'' = 0 ↔
        D'.quadraticMatrix *ᵥ Z + Z'' = (π * I : ℂ) • D'.linearPart := by
      rw [add_assoc, neg_smul, neg_add_eq_zero, eq_comm]
      rfl
    rw [IsLeadingValue, ← exists_and_right]
    refine exists_congr fun Z => ?_
    rw [← exists_and_right]
    refine exists_congr fun Z'' => ?_
    rw [and_assoc, and_assoc]
    have hz : (∀ j, exp (Z j) = (p : ι → ℂ) j ∧ exp (Z'' j) = 1 - exp (-Z j)) ↔
        ∀ j, exp (Z j) = D'.z j ∧ exp (Z'' j) = 1 - 1 / D'.z j :=
      forall_congr' fun j => and_congr_right fun h => by rw [exp_neg, h, one_div]; rfl
    rw [hz, hst]
    refine and_congr_right fun h => ?_
    rw [← stationary_iff (D := D') hB]
    refine and_congr_right fun hs => and_congr ?_ (exists_congr fun c => and_congr_left fun _ => ?_)
    · have e (j) : exp (-Z j) = 1 / D'.z j := by rw [exp_neg, (h j).1, one_div]
      have h0 := (hW₀ Z Z'').trans (leadingExponent_eq (D := D') hB hs fun j =>
        dilog (exp (-Z j)) + (Z'' j - log (1 - exp (-Z j))) * Z j)
      rw [h0, show ∑ j, D'.f j * D'.f'' j = k from rfl]
      refine Eq.congr_right ?_
      simp only [e]
      push_cast
      ring
    · have h1 : exp (2 * W₁ Z Z'') * (2 * D'.oneLoop) =
          (-1) ^ Fintype.card ι * (D.B.det * (D.hessian p).det) := by
        refine Eq.trans ?_ (exp_mul_oneLoop (D := D') hB hs h)
        congr 2
        simp only [hW₁, ← Finset.sum_div]
        show _ = π * I * ((fun j => (D.f j : ℂ)) ⬝ᵥ D.linearPart) - Z ⬝ᵥ D.linearPart - ∑ j, Z'' j
        ring
      have e : (-1) ^ Fintype.card ι * exp (2 * W₁ Z Z'') * (c ^ 2 * (2 * D'.oneLoop)) =
          c ^ 2 * (D.B.det * (D.hessian p).det) := by
        linear_combination c ^ 2 * (-1) ^ Fintype.card ι * h1 +
          c ^ 2 * (D.B.det * (D.hessian p).det) * hN
      rw [← e, mul_right_comm _ ω, mul_right_inj'
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (exp_ne_zero _))]
  constructor
  · rintro ⟨m, n, ω, hω, H⟩
    exact ⟨m - 3 * k, n, (-1) ^ Fintype.card ι * ω, h4 ω hω, fun p => (key m n ω p).1 (H p)⟩
  · rintro ⟨m, n, ω, hω, H⟩
    refine ⟨m + 3 * k, n, (-1) ^ Fintype.card ι * ω, h4 ω hω, fun p => (key _ n _ p).2 ?_⟩
    rw [add_sub_cancel_right, ← mul_assoc, hN, one_mul]
    exact H p

omit hB in
/-- **The series at the points of `P` are the expansions there of the integrand of the state
integral by formal Gaussian integration**, with one common prefactor; other critical points put no
condition on them.  The notation is that of `NeumannZagierDatum.isSolutionFamily_iff_gaussian`. -/
theorem isGaloisFamily_iff_gaussian {P : Set (ι → ℂ)} {F : Resurgence.ExponentialFamily P}
    {b f : ι → ℂ} {Q : Matrix ι ι ℂ} {H : (ι → ℂ) → Matrix ι ι ℂ} {W₀ W₁ : (ι → ℂ) → (ι → ℂ) → ℂ}
    (hb : b = (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ)) (hf : ∀ j, f j = D.f j)
    (hQ : Q = (D.B.map (Int.cast : ℤ → ℂ))⁻¹ * D.A.map (Int.cast : ℤ → ℂ))
    (hH : ∀ z, H z = -Q + diagonal fun j => 1 / (1 - z j))
    (hW₀ : ∀ Z Z'', W₀ Z Z'' = -(π ^ 2 / 2) * (f ⬝ᵥ b) - π * I * (Z ⬝ᵥ b) + Z ⬝ᵥ Q *ᵥ Z / 2 +
      ∑ j, (dilog (exp (-Z j)) + (Z'' j - log (1 - exp (-Z j))) * Z j))
    (hW₁ : ∀ Z Z'', W₁ Z Z'' = π * I / 2 * (f ⬝ᵥ b) - Z ⬝ᵥ b / 2 - ∑ j, Z'' j / 2) :
    D.IsGaloisFamily F ↔ D.galoisOrbit ⊆ P ∧ D.B.det ≠ 0 ∧ ∃ (m n : ℤ) (ω : ℂ), ω ^ 4 = 1 ∧
      ∀ p : P, ∃ (h : (p : ι → ℂ) ∈ D.nondegenerateCriticalPoints) (Z Z'' : ι → ℂ),
        (∀ j, exp (Z j) = (p : ι → ℂ) j ∧ exp (Z'' j) = 1 - exp (-Z j)) ∧
        -(π * I : ℂ) • b + Q *ᵥ Z + Z'' = 0 ∧ F.action p = m * (π ^ 2 / 6 : ℝ) + W₀ Z Z'' ∧
        ∃ c : ℂ, c ^ 2 * (D.B.det * (H p).det) = ω * exp (2 * W₁ Z Z'') ∧
          F.series p =
            c • PowerSeries.rescale (2 * π * I) ((D.atCriticalPoint h.1).normalisedSeries n) := by
  have key (G) := D.isSolutionFamily_iff_gaussian (F := G) hb hf hQ hH hW₀ hW₁
  constructor
  · rintro ⟨hP, G, hG, hF⟩
    obtain ⟨hB, m, n, ω, hω, hG⟩ := (key G).1 hG
    refine ⟨hP, hB, m, n, ω, hω, fun p => ?_⟩
    obtain ⟨h, ha, hs⟩ := hF p
    rw [ha, hs]
    exact ⟨h, hG ⟨p, h⟩⟩
  · rintro ⟨hP, hB, m, n, ω, hω, hF⟩
    have hex (p : D.nondegenerateCriticalPoints) : ∃ (a : ℂ) (s : PowerSeries ℂ),
        (∀ h : (p : ι → ℂ) ∈ P, a = F.action ⟨p, h⟩ ∧ s = F.series ⟨p, h⟩) ∧ ∃ Z Z'' : ι → ℂ,
        (∀ j, exp (Z j) = (p : ι → ℂ) j ∧ exp (Z'' j) = 1 - exp (-Z j)) ∧
        -(π * I : ℂ) • b + Q *ᵥ Z + Z'' = 0 ∧ a = m * (π ^ 2 / 6 : ℝ) + W₀ Z Z'' ∧
        ∃ c : ℂ, c ^ 2 * (D.B.det * (H p).det) = ω * exp (2 * W₁ Z Z'') ∧
          s = c • PowerSeries.rescale (2 * π * I)
            ((D.atCriticalPoint p.2.1).normalisedSeries n) := by
      by_cases hp : (p : ι → ℂ) ∈ P
      · obtain ⟨h, hF⟩ := hF ⟨p, hp⟩
        exact ⟨_, _, fun _ => ⟨rfl, rfl⟩, hF⟩
      · set D' := D.atCriticalPoint p.2.1 with hD'
        obtain ⟨-, Z, Z'', hZ, he⟩ := D.mem_criticalShapes_iff.1 p.2.1
        have hst : D'.quadraticMatrix *ᵥ Z + Z'' = (π * I : ℂ) • D'.linearPart :=
          (stationary_iff (D := D') hB).2 he
        have hst' : -(π * I : ℂ) • b + Q *ᵥ Z + Z'' = 0 := by
          rw [hb, hQ, add_assoc, neg_smul, neg_add_eq_zero]
          exact hst.symm
        have hd : (D.B.det : ℂ) * (H p).det ≠ 0 := fun h0 => by
          have h := exp_mul_oneLoop (D := D') hB hst hZ
          rw [show D'.hessian D'.z = H p by rw [hH, hQ]; rfl, show D'.B = D.B from rfl, h0,
            mul_zero] at h
          exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero two_ne_zero (p.2.2 p.2.1)) h
        obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 2 = ω * exp (2 * W₁ Z Z'') / (D.B.det * (H p).det) :=
          ⟨_, cpow_nat_inv_pow _ two_ne_zero⟩
        exact ⟨_, _, fun h => (hp h).elim, Z, Z'', fun j => ⟨(hZ j).1, by
          rw [(hZ j).2, exp_neg, (hZ j).1, one_div]⟩, hst', rfl, c, by
          rw [hc, div_mul_cancel₀ _ hd], rfl⟩
    choose a s h1 h2 using hex
    exact ⟨hP, ⟨a, s⟩, (key _).2 ⟨hB, m, n, ω, hω, h2⟩, fun p => by
      obtain ⟨h, -⟩ := hF p
      exact ⟨h, (h1 ⟨p, h⟩ p.2).1.symm, (h1 ⟨p, h⟩ p.2).2.symm⟩⟩

end NeumannZagierDatum
