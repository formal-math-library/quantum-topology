/-
The tangent space of the brane of a torus knot.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane.Lagrangian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The tangent space of the brane of a torus knot

A point of the resolved conifold lies on the brane exactly if its base point in the three-sphere is
a point of the knot and one real function of it, the pairing of its covector with the velocity of
the knot, has the value that it has on the disc.  So three real functions are constant on the brane,
and their derivatives are the equations of its tangent space at the point `(1, 1, 0)` of the disc.

## Main results

* `FurtherNotions.TorusKnotBrane.mem_brane_iff`: the brane in coordinates.
* `FurtherNotions.TorusKnotBrane.exists_mem_braneTangent_iff`: its tangent space at `(1, 1, 0)`.
-/

noncomputable section

namespace FurtherNotions.TorusKnotBrane

open Complex ComplexConjugate GromovWitten.TorusKnotBrane

/-- The factor by which the radial map stretches the coordinates `y` and `z = yζ`. -/
def stretch (ε : ℝ) (p : Fin 3 → ℂ) : ℝ :=
  √(‖p 1‖ ^ 2 + ‖p 1 * p 2‖ ^ 2 + ε ^ 2) / √(‖p 1‖ ^ 2 + ‖p 1 * p 2‖ ^ 2)

/-- The first two of the real coordinates of the base point, before it is normalised. -/
def baseFst (ε : ℝ) (p : Fin 3 → ℂ) : ℂ := p 0 + conj (stretch ε p * (p 1 * p 2))

/-- The last two of the real coordinates of the base point, before it is normalised. -/
def baseSnd (ε : ℝ) (p : Fin 3 → ℂ) : ℂ := stretch ε p * p 1 - conj (p 0 * p 2)

/-- The map to the cotangent bundle, with the norm of the base point written out. -/
theorem toCotangent_eq (q : Fin 4 → ℂ) :
    toCotangent q =
      ((2 / √(‖q 0 + conj (q 2)‖ ^ 2 + ‖q 1 - conj (q 3)‖ ^ 2) : ℂ) •
        !₂[(q 0 + conj (q 2)) / 2, -(q 1 - conj (q 3)) / 2],
      (√(‖q 0 + conj (q 2)‖ ^ 2 + ‖q 1 - conj (q 3)‖ ^ 2) / 2 : ℂ) •
        !₂[I * (q 0 - conj (q 2)) / 2, -(I * (q 1 + conj (q 3))) / 2]) := by
  have h : ‖(!₂[(q 0 + conj (q 2)) / 2, (conj (q 3) - q 1) / 2] : EuclideanSpace ℂ (Fin 2))‖ =
      √(‖q 0 + conj (q 2)‖ ^ 2 + ‖q 1 - conj (q 3)‖ ^ 2) / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq]; norm_num, ← Real.sqrt_div (by positivity)]
    congr 1
    simp [norm_sub_rev (conj (q 3)) (q 1), div_pow]
    ring
  simp only [toCotangent, h]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp <;> field_simp <;> ring_nf <;> simp

/-- The norm of the base point before it is normalised. -/
def baseNorm (ε : ℝ) (p : Fin 3 → ℂ) : ℝ := √(‖baseFst ε p‖ ^ 2 + ‖baseSnd ε p‖ ^ 2)

/-- The image of a point of the resolved conifold in the cotangent bundle. -/
theorem cotangentPoint_eq (ε : ℝ) (p : Fin 3 → ℂ) :
    cotangentPoint ε p =
      ((baseNorm ε p : ℂ)⁻¹ • !₂[baseFst ε p, -baseSnd ε p],
      (baseNorm ε p / 4 : ℂ) • !₂[I * (p 0 - conj (stretch ε p * (p 1 * p 2))),
        -(I * (stretch ε p * p 1 + conj (p 0 * p 2)))]) := by
  rw [cotangentPoint, toCotangent_eq]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp [radialMap, baseNorm, baseFst, baseSnd, stretch] <;> ring
  · ext i
    fin_cases i <;> simp [radialMap, baseNorm, baseFst, baseSnd, stretch] <;> ring

/-- The base point over the boundary of the disc lies on the torus knot. -/
theorem base_discMap (P Q : ℕ) (ε θ : ℝ) :
    baseFst ε (discMap P Q 1 (exp (θ * I))) = exp (Q * θ * I) ∧
    baseSnd ε (discMap P Q 1 (exp (θ * I))) = √(1 + ε ^ 2) * exp (P * θ * I) ∧
    stretch ε (discMap P Q 1 (exp (θ * I))) = √(1 + ε ^ 2) := by
  have h : stretch ε (discMap P Q 1 (exp (θ * I))) = √(1 + ε ^ 2) := by
    simp [stretch, discMap, norm_exp_ofReal_mul_I]
  refine ⟨?_, ?_, h⟩
  · simp [baseFst, discMap, ← exp_nat_mul, mul_assoc]
  · rw [baseSnd, h]
    simp [discMap, ← exp_nat_mul, mul_assoc]

/-- The norm of a base point over a point of the knot. -/
theorem baseNorm_eq {ε : ℝ} {p : Fin 3 → ℂ} {R a b : ℝ} (hR : 0 < R)
    (hA : baseFst ε p = R * exp (a * I)) (hB : baseSnd ε p = R * (√(1 + ε ^ 2) * exp (b * I))) :
    baseNorm ε p = R * √(2 + ε ^ 2) := by
  rw [baseNorm, hA, hB]
  simp only [norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_eq_abs, abs_of_pos hR,
    mul_one, mul_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 1 + ε ^ 2)]
  rw [← mul_one_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
  ring_nf

/-- The real inner product of two real multiples of vectors of `ℂ²`. -/
theorem re_inner_smul_smul (a b : ℝ) (u₀ u₁ v₀ v₁ : ℂ) :
    (inner ℂ ((a : ℂ) • !₂[u₀, u₁]) ((b : ℂ) • !₂[v₀, v₁])).re =
      a * b * ((v₀ * conj u₀).re + (v₁ * conj u₁).re) := by
  rw [inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two, conj_ofReal,
    ← mul_assoc, ← ofReal_mul, re_ofReal_mul, add_re]
  rfl

/-- The covector is orthogonal to the base point. -/
theorem re_inner_cotangentPoint (ε : ℝ) (p : Fin 3 → ℂ) :
    (inner ℂ (cotangentPoint ε p).1 (cotangentPoint ε p).2).re = 0 := by
  rw [cotangentPoint_eq, ← ofReal_inv, ← ofReal_ofNat, ← ofReal_div, re_inner_smul_smul]
  refine mul_eq_zero_of_right _ ?_
  simp [baseFst, baseSnd]
  ring

/-- The pairing of the covector with the velocity of the knot. -/
theorem re_inner_velocity {P Q : ℕ} {ε : ℝ} {p : Fin 3 → ℂ} {R θ : ℝ} (hR : 0 < R)
    (hA : baseFst ε p = R * exp (Q * θ * I))
    (hB : baseSnd ε p = R * (√(1 + ε ^ 2) * exp (P * θ * I))) :
    (inner ℂ (cotangentPoint ε p).2 ((((√(2 + ε ^ 2))⁻¹ : ℝ) : ℂ) •
      !₂[Q * I * exp (Q * θ * I), -(√(1 + ε ^ 2) * (P * I * exp (P * θ * I)))])).re =
      (Q * (‖p 0‖ ^ 2 - ‖stretch ε p * (p 1 * p 2)‖ ^ 2) +
        P * (‖stretch ε p * p 1‖ ^ 2 - ‖p 0 * p 2‖ ^ 2)) / 4 := by
  have hA' : (exp (Q * θ * I)) = (R : ℂ)⁻¹ * baseFst ε p := by
    rw [hA, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hR.ne')]
  have hB' : (√(1 + ε ^ 2) * exp (P * θ * I)) = (R : ℂ)⁻¹ * baseSnd ε p := by
    rw [hB, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hR.ne')]
  have hn : baseNorm ε p = R * √(2 + ε ^ 2) :=
    baseNorm_eq (a := Q * θ) (b := P * θ) hR (by exact_mod_cast hA) (by exact_mod_cast hB)
  rw [cotangentPoint_eq, ← ofReal_inv, ← ofReal_ofNat, ← ofReal_div, re_inner_smul_smul, hn,
    mul_left_comm (√(1 + ε ^ 2) : ℂ), hB', hA', ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  have h2 : √(2 + ε ^ 2) ≠ 0 := by positivity
  simp [baseFst, baseSnd, normSq_apply]
  field_simp
  ring

/-- The torus knot in the three-sphere. -/
theorem cotangentPoint_discMap_fst (P Q : ℕ) (ε θ : ℝ) :
    (cotangentPoint ε (discMap P Q 1 (exp (θ * I)))).1 =
      (((√(2 + ε ^ 2))⁻¹ : ℝ) : ℂ) •
        !₂[exp (Q * θ * I), -(√(1 + ε ^ 2) * exp (P * θ * I))] := by
  obtain ⟨hA, hB, -⟩ := base_discMap P Q ε θ
  rw [cotangentPoint_eq, baseNorm_eq (R := 1) (a := Q * θ) (b := P * θ) one_pos (by simpa using hA)
    (by simpa using hB), hA, hB, one_mul, ofReal_inv]

/-- The velocity of the torus knot. -/
theorem deriv_cotangentPoint_discMap (P Q : ℕ) (ε θ : ℝ) :
    deriv (fun t : ℝ => (cotangentPoint ε (discMap P Q 1 (exp (t * I)))).1) θ =
      (((√(2 + ε ^ 2))⁻¹ : ℝ) : ℂ) •
        !₂[Q * I * exp (Q * θ * I), -(√(1 + ε ^ 2) * (P * I * exp (P * θ * I)))] := by
  simp only [cotangentPoint_discMap_fst]
  have h (k : ℕ) : HasDerivAt (fun t : ℝ => exp (k * t * I)) (k * I * exp (k * θ * I)) θ := by
    have h1 : HasDerivAt (fun t : ℝ => (k * t * I : ℂ)) (k * I) θ := by
      simpa using ((ofRealCLM.hasDerivAt (x := θ)).const_mul (k : ℂ)).mul_const I
    simpa [mul_comm] using h1.cexp
  have h2 : HasDerivAt (fun t : ℝ => ![exp (Q * t * I), -(√(1 + ε ^ 2) * exp (P * t * I))])
      ![Q * I * exp (Q * θ * I), -(√(1 + ε ^ 2) * (P * I * exp (P * θ * I)))] θ := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact h Q
    · exact ((h P).const_mul _).neg
  have h3 : HasDerivAt (fun t : ℝ => (!₂[exp (Q * t * I), -(√(1 + ε ^ 2) * exp (P * t * I))] :
      EuclideanSpace ℂ (Fin 2)))
      !₂[Q * I * exp (Q * θ * I), -(√(1 + ε ^ 2) * (P * I * exp (P * θ * I)))] θ :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm :
      (Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2)).hasFDerivAt.comp_hasDerivAt θ h2
  exact (h3.const_smul (((√(2 + ε ^ 2))⁻¹ : ℝ) : ℂ)).deriv

/-- **The brane in coordinates.** The base point of `p` is a positive multiple of a point of the
knot, and the pairing of the covector with the velocity is that of the disc. -/
theorem mem_brane_iff {P Q : ℕ} {ε : ℝ} {p : Fin 3 → ℂ} :
    p ∈ brane P Q ε ↔ p 1 ≠ 0 ∧ ∃ R θ : ℝ, 0 < R ∧ baseFst ε p = R * exp (Q * θ * I) ∧
      baseSnd ε p = R * (√(1 + ε ^ 2) * exp (P * θ * I)) ∧
      Q * (‖p 0‖ ^ 2 - ‖stretch ε p * (p 1 * p 2)‖ ^ 2) +
        P * (‖stretch ε p * p 1‖ ^ 2 - ‖p 0 * p 2‖ ^ 2) = Q + P * (1 + ε ^ 2) := by
  have h2 : √(2 + ε ^ 2) ≠ 0 := by positivity
  have key {R θ : ℝ} (hR : 0 < R) (hA : baseFst ε p = R * exp (Q * θ * I))
      (hB : baseSnd ε p = R * (√(1 + ε ^ 2) * exp (P * θ * I))) :
      (inner ℂ ((cotangentPoint ε p).2 - (cotangentPoint ε (discMap P Q 1 (exp (θ * I)))).2)
        (deriv (fun t : ℝ => (cotangentPoint ε (discMap P Q 1 (exp (t * I)))).1) θ)).re = 0 ↔
      Q * (‖p 0‖ ^ 2 - ‖stretch ε p * (p 1 * p 2)‖ ^ 2) +
        P * (‖stretch ε p * p 1‖ ^ 2 - ‖p 0 * p 2‖ ^ 2) = Q + P * (1 + ε ^ 2) := by
    obtain ⟨hA', hB', hs⟩ := base_discMap P Q ε θ
    have hs' := re_inner_velocity (P := P) (Q := Q) one_pos (by simpa using hA')
      (by simpa using hB')
    rw [deriv_cotangentPoint_discMap, inner_sub_left, sub_re, re_inner_velocity hR hA hB, hs', hs]
    have hd : (discMap P Q 1 (exp (θ * I))) = ![exp (Q * θ * I), exp (P * θ * I), 0] := by
      simp [discMap, ← exp_nat_mul, mul_assoc]
    have hn (k : ℕ) : ‖exp (k * θ * I)‖ = 1 := by exact_mod_cast norm_exp_ofReal_mul_I (k * θ)
    rw [hd]
    simp [hn]
    rw [Real.sq_sqrt (by positivity)]
    constructor <;> intro h <;> linarith
  refine and_congr_right fun hp => ⟨?_, ?_⟩
  · rintro ⟨θ, h1, -, h3⟩
    have h1' := h1
    rw [cotangentPoint_discMap_fst, cotangentPoint_eq] at h1
    have hn : baseNorm ε p ≠ 0 := by
      intro h0
      have := congrArg (fun u : EuclideanSpace ℂ (Fin 2) => u 0) h1
      simp [h0, h2] at this
    have hn' : 0 < baseNorm ε p := lt_of_le_of_ne (Real.sqrt_nonneg _) hn.symm
    have hA : baseFst ε p = (baseNorm ε p / √(2 + ε ^ 2) : ℝ) * exp (Q * θ * I) := by
      have := congrArg (fun u : EuclideanSpace ℂ (Fin 2) => u 0) h1
      simp only [PiLp.smul_apply, smul_eq_mul] at this
      rw [ofReal_div, div_mul_eq_mul_div, mul_div_assoc,
        ← inv_mul_eq_iff_eq_mul₀ (ofReal_ne_zero.2 hn), div_eq_inv_mul]
      simpa using this
    have hB : baseSnd ε p = (baseNorm ε p / √(2 + ε ^ 2) : ℝ) *
        (√(1 + ε ^ 2) * exp (P * θ * I)) := by
      have := congrArg (fun u : EuclideanSpace ℂ (Fin 2) => -(u 1)) h1
      simp only [PiLp.smul_apply, smul_eq_mul] at this
      rw [ofReal_div, div_mul_eq_mul_div, mul_div_assoc,
        ← inv_mul_eq_iff_eq_mul₀ (ofReal_ne_zero.2 hn), div_eq_inv_mul]
      simpa using this
    exact ⟨_, θ, by positivity, hA, hB, (key (by positivity) hA hB).1 h3⟩
  · rintro ⟨R, θ, hR, hA, hB, h3⟩
    refine ⟨θ, ?_, re_inner_cotangentPoint ε p, (key hR hA hB).2 h3⟩
    rw [cotangentPoint_discMap_fst, cotangentPoint_eq, baseNorm_eq (a := Q * θ) (b := P * θ) hR
      (by exact_mod_cast hA) (by exact_mod_cast hB), hA, hB]
    have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    ext i
    fin_cases i <;> simp <;> field_simp

/-- A function that is constant on a set has derivative zero in the directions of its tangent
cone. -/
theorem eq_zero_of_mem_tangentConeAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {s : Set E} {x v : E} {c d : ℝ} (hF : DifferentiableAt ℝ F x)
    (hs : ∀ y ∈ s, F y = c) (hv : v ∈ tangentConeAt ℝ s x)
    (hd : HasDerivAt (fun t : ℝ => F (x + t • v)) d 0) : d = 0 := by
  have h1 := hF.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hv
  have h2 : fderiv ℝ F x v = 0 := by
    refine tangentConeAt_subset_zero (s := {c}) (x := F x)
      (fun h => (Set.finite_singleton c).not_infinite (.of_accPt h)) (tangentConeAt_mono ?_ h1)
    rintro _ ⟨y, hy, rfl⟩
    exact hs y hy
  have h3 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact (hd.unique (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp))).trans h2

/-- The radial factor is smooth away from `y = 0`. -/
theorem differentiableAt_stretch (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) :
    DifferentiableAt ℝ (stretch ε) p := by
  have hp' : 0 < ‖p 1‖ ^ 2 := by positivity
  have h : DifferentiableAt ℝ (fun p : Fin 3 → ℂ => ‖p 1‖ ^ 2 + ‖p 1 * p 2‖ ^ 2) p :=
    (DifferentiableAt.norm_sq ℂ (by fun_prop)).add (DifferentiableAt.norm_sq ℂ (by fun_prop))
  have h1 := (h.add_const (ε ^ 2)).sqrt (by positivity)
  have h2 := (h.sqrt (by positivity)).inv (by positivity)
  exact h1.mul h2

/-- The derivative of the radial factor at `(1, 1, 0)`. -/
theorem hasDerivAt_stretch (ε : ℝ) (v : Fin 3 → ℂ) :
    HasDerivAt (fun t : ℝ => stretch ε (![1, 1, 0] + t • v))
      (-ε ^ 2 / √(1 + ε ^ 2) * (v 1).re) 0 := by
  have h0 (i : Fin 3) : HasDerivAt (fun t : ℝ => (![1, 1, 0] + t • v : Fin 3 → ℂ) i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v i)).const_add ((![1, 1, 0] : Fin 3 → ℂ) i)
  have h : HasDerivAt (fun t : ℝ => ‖(![1, 1, 0] + t • v : Fin 3 → ℂ) 1‖ ^ 2 +
      ‖(![1, 1, 0] + t • v : Fin 3 → ℂ) 1 * (![1, 1, 0] + t • v : Fin 3 → ℂ) 2‖ ^ 2)
      (2 * (v 1).re) 0 := by
    refine ((h0 1).norm_sq.add ((h0 1).mul (h0 2)).norm_sq).congr_deriv ?_
    simp
  have h1 := (h.add_const (ε ^ 2)).sqrt (by simp; positivity)
  have h2 := h.sqrt (by simp)
  refine (h1.div h2 (by simp)).congr_deriv ?_
  have he : √(1 + ε ^ 2) ≠ 0 := by positivity
  have he' : √(1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  simp
  field_simp
  rw [he']
  ring

/-- The coordinates of a line through `(1, 1, 0)`. -/
theorem hasDerivAt_line (v : Fin 3 → ℂ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => (![1, 1, 0] + t • v : Fin 3 → ℂ) i) (v i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v i)).const_add ((![1, 1, 0] : Fin 3 → ℂ) i)

/-- The derivative of the first plane coordinate of the base point at `(1, 1, 0)`. -/
theorem hasDerivAt_baseFst (ε : ℝ) (v : Fin 3 → ℂ) :
    HasDerivAt (fun t : ℝ => baseFst ε (![1, 1, 0] + t • v))
      (v 0 + √(1 + ε ^ 2) * conj (v 2)) 0 := by
  have h := (hasDerivAt_line v 0).add ((hasDerivAt_stretch ε v).ofReal_comp.mul
    ((hasDerivAt_line v 1).mul (hasDerivAt_line v 2))).star
  refine h.congr_deriv ?_
  simp [stretch]

/-- The derivative of the second plane coordinate of the base point at `(1, 1, 0)`. -/
theorem hasDerivAt_baseSnd (ε : ℝ) (v : Fin 3 → ℂ) :
    HasDerivAt (fun t : ℝ => baseSnd ε (![1, 1, 0] + t • v))
      (⟨(v 1).re / √(1 + ε ^ 2), √(1 + ε ^ 2) * (v 1).im⟩ - conj (v 2)) 0 := by
  have h := ((hasDerivAt_stretch ε v).ofReal_comp.mul (hasDerivAt_line v 1)).sub
    ((hasDerivAt_line v 0).mul (hasDerivAt_line v 2)).star
  have he : √(1 + ε ^ 2) ≠ 0 := by positivity
  have he' : √(1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  refine h.congr_deriv (Complex.ext ?_ ?_)
  · simp [stretch, -ofReal_pow]
    field_simp
    rw [he']
    ring
  · simp [stretch, -ofReal_pow]

/-- The first plane coordinate of the base point is smooth away from `y = 0`. -/
theorem differentiableAt_baseFst (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) :
    DifferentiableAt ℝ (baseFst ε) p := by
  have h := (ofRealCLM.differentiableAt.comp p (differentiableAt_stretch ε hp))
  have h2 : DifferentiableAt ℝ (fun p : Fin 3 → ℂ => p 1 * p 2) p := by fun_prop
  have h3 : DifferentiableAt ℝ (fun p : Fin 3 → ℂ => p 0) p := by fun_prop
  exact h3.add (h.mul h2).star

/-- The second plane coordinate of the base point is smooth away from `y = 0`. -/
theorem differentiableAt_baseSnd (ε : ℝ) {p : Fin 3 → ℂ} (hp : p 1 ≠ 0) :
    DifferentiableAt ℝ (baseSnd ε) p := by
  have h := (ofRealCLM.differentiableAt.comp p (differentiableAt_stretch ε hp))
  have h2 : DifferentiableAt ℝ (fun p : Fin 3 → ℂ => p 0 * p 2) p := by fun_prop
  have h3 : DifferentiableAt ℝ (fun p : Fin 3 → ℂ => p 1) p := by fun_prop
  exact (h.mul h3).sub h2.star

/-- The three linear equations of the tangent space at `(1, 1, 0)`. -/
theorem equations_of_mem_tangentConeAt {P Q : ℕ} (hQ : 0 < Q) {ε : ℝ} {v : Fin 3 → ℂ}
    (hv : v ∈ tangentConeAt ℝ (brane P Q ε) ![1, 1, 0]) :
    (v 1).re = (1 + ε ^ 2) * (v 0).re + √(1 + ε ^ 2) * (2 + ε ^ 2) * (v 2).re ∧
    Q * (v 0).re + P * (v 1).re = 0 ∧
    P * √(1 + ε ^ 2) * (v 0).im - Q * √(1 + ε ^ 2) * (v 1).im -
      (P * (1 + ε ^ 2) + Q) * (v 2).im = 0 := by
  have he : √(1 + ε ^ 2) ≠ 0 := by positivity
  have he' : √(1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (![1, 1, 0] : Fin 3 → ℂ) 1 ≠ 0 := by simp
  have hA0 : baseFst ε ![1, 1, 0] = 1 := by simp [baseFst]
  have hB0 : baseSnd ε ![1, 1, 0] = √(1 + ε ^ 2) := by simp [baseSnd, stretch]
  have hA := hasDerivAt_baseFst ε v
  have hB := hasDerivAt_baseSnd ε v
  have hn (R θ : ℝ) (k : ℕ) : ‖exp (k * θ * I)‖ = 1 := by
    exact_mod_cast norm_exp_ofReal_mul_I (k * θ)
  refine ⟨?_, ?_, ?_⟩
  · have h := eq_zero_of_mem_tangentConeAt (c := 0)
      (F := fun p => ‖baseSnd ε p‖ ^ 2 - (1 + ε ^ 2) * ‖baseFst ε p‖ ^ 2)
      ((DifferentiableAt.norm_sq ℂ (differentiableAt_baseSnd ε h1)).sub
        ((DifferentiableAt.norm_sq ℂ (differentiableAt_baseFst ε h1)).const_mul _)) ?_ hv
      (hB.norm_sq.sub (hA.norm_sq.const_mul _))
    · simp [hA0, hB0, sub_mul, he] at h
      linear_combination h / 2
    · intro y hy
      obtain ⟨-, R, θ, -, hA, hB, -⟩ := mem_brane_iff.1 hy
      simp only [hA, hB, norm_mul, hn R θ, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, he']
      ring
  · have h2 : DifferentiableAt ℝ (fun p : Fin 3 → ℂ => (stretch ε p : ℂ)) ![1, 1, 0] :=
      ofRealCLM.differentiableAt.comp _ (differentiableAt_stretch ε h1)
    have h := eq_zero_of_mem_tangentConeAt (c := Q + P * (1 + ε ^ 2))
      (F := fun p => Q * (‖p 0‖ ^ 2 - ‖stretch ε p * (p 1 * p 2)‖ ^ 2) +
        P * (‖stretch ε p * p 1‖ ^ 2 - ‖p 0 * p 2‖ ^ 2)) ?_
      (fun y hy => (mem_brane_iff.1 hy).2.choose_spec.choose_spec.2.2.2) hv
      ((((hasDerivAt_line v 0).norm_sq.sub ((hasDerivAt_stretch ε v).ofReal_comp.mul
        ((hasDerivAt_line v 1).mul (hasDerivAt_line v 2))).norm_sq).const_mul _).add
        ((((hasDerivAt_stretch ε v).ofReal_comp.mul (hasDerivAt_line v 1)).norm_sq.sub
          ((hasDerivAt_line v 0).mul (hasDerivAt_line v 2)).norm_sq).const_mul _))
    · simp [stretch, -ofReal_pow] at h
      field_simp at h
      rw [he'] at h
      linear_combination h / 2
    · have h3 (i : Fin 3) : DifferentiableAt ℝ (fun p : Fin 3 → ℂ => p i) ![1, 1, 0] := by fun_prop
      exact ((((h3 0).norm_sq ℂ).sub ((h2.mul ((h3 1).mul (h3 2))).norm_sq ℂ)).const_mul _).add
        ((((h2.mul (h3 1)).norm_sq ℂ).sub (((h3 0).mul (h3 2)).norm_sq ℂ)).const_mul _)
  · have h := eq_zero_of_mem_tangentConeAt (c := 0)
      (F := fun p => (baseFst ε p ^ P * conj (baseSnd ε p) ^ Q).im) ?_ ?_ hv
      (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hA.pow P).mul (hB.star.pow Q)))
    · simp [hA0, hB0, ← ofReal_pow] at h
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.2 hQ
      have hq : √(1 + ε ^ 2) ^ q ≠ 0 := pow_ne_zero q he
      rw [Nat.add_sub_cancel] at h
      refine mul_left_cancel₀ hq ?_
      rw [mul_zero]
      linear_combination h + √(1 + ε ^ 2) ^ q * P * (v 2).im * he'
    · exact imCLM.differentiableAt.comp _ (((differentiableAt_baseFst ε h1).pow P).mul
        ((differentiableAt_baseSnd ε h1).star.pow Q))
    · intro y hy
      obtain ⟨-, R, θ, -, hA, hB, -⟩ := mem_brane_iff.1 hy
      have h2 : baseFst ε y ^ P * conj (baseSnd ε y) ^ Q =
          (R ^ P * (R * √(1 + ε ^ 2)) ^ Q : ℝ) := by
        have h3 : exp (Q * θ * I) ^ P * conj (exp (P * θ * I)) ^ Q = 1 := by
          rw [← exp_conj, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_zero]
          congr 1
          simp
          ring
        rw [hA, hB]
        push_cast
        rw [map_mul, map_mul, conj_ofReal, conj_ofReal]
        linear_combination (R : ℂ) ^ P * (R * √(1 + ε ^ 2)) ^ Q * h3
      simp only [h2, ofReal_im]

/-- Points of the brane over a given value `ζ` of the third coordinate. -/
theorem mem_brane_of_eq {P Q : ℕ} {ε r : ℝ} {ζ : ℂ} (hr : 0 < r)
    (hD : r ^ 2 * ((Q - P * ‖ζ‖ ^ 2) * ‖1 - √(1 + ε ^ 2) * conj ζ‖ ^ 2 +
      (P - Q * ‖ζ‖ ^ 2) * ‖√(1 + ε ^ 2) + conj ζ‖ ^ 2) = Q + P * (1 + ε ^ 2))
    (hε : ε ^ 2 < (1 + ‖ζ‖ ^ 2) * (r * ‖√(1 + ε ^ 2) + conj ζ‖) ^ 2) :
    ![r * (1 - √(1 + ε ^ 2) * conj ζ),
      r * (√(1 + ε ^ 2) + conj ζ) *
        √(1 - ε ^ 2 / ((1 + ‖ζ‖ ^ 2) * (r * ‖√(1 + ε ^ 2) + conj ζ‖) ^ 2)), ζ] ∈ brane P Q ε := by
  set e := √(1 + ε ^ 2) with he
  set N := (1 + ‖ζ‖ ^ 2) * (r * ‖e + conj ζ‖) ^ 2 with hN
  have hN0 : 0 < N := (sq_nonneg ε).trans_lt hε
  have hτ : 0 < 1 - ε ^ 2 / N := sub_pos.2 ((div_lt_one hN0).2 hε)
  set p : Fin 3 → ℂ := ![r * (1 - e * conj ζ), r * (e + conj ζ) * √(1 - ε ^ 2 / N), ζ] with hp
  have hY : r * ‖e + conj ζ‖ ≠ 0 := fun h => by simp [hN, h] at hN0
  have hy : ‖p 1‖ ^ 2 + ‖p 1 * p 2‖ ^ 2 = N - ε ^ 2 := by
    have : ‖p 1‖ ^ 2 = (r * ‖e + conj ζ‖) ^ 2 * (1 - ε ^ 2 / N) := by
      simp [hp, mul_pow, Real.sq_sqrt hτ.le]
    rw [norm_mul, mul_pow, ← mul_one_add, this, show p 2 = ζ from rfl]
    field_simp
    rw [hN]
    ring
  have hs : stretch ε p = (√(1 - ε ^ 2 / N))⁻¹ := by
    rw [stretch, hy, sub_add_cancel, ← Real.sqrt_inv, ← Real.sqrt_div hN0.le]
    congr 1
    field_simp
  have hs' : (stretch ε p : ℂ) * p 1 = r * (e + conj ζ) := by
    have : (√(1 - ε ^ 2 / N) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hτ).ne'
    rw [hs, ofReal_inv, inv_mul_eq_iff_eq_mul₀ this, mul_comm]
    rfl
  rw [mem_brane_iff]
  refine ⟨?_, r * (1 + ‖ζ‖ ^ 2), 0, by positivity, ?_, ?_, ?_⟩
  · have h1 : (r : ℂ) * (e + conj ζ) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact hY
    exact mul_ne_zero h1 (ofReal_ne_zero.2 (Real.sqrt_pos.2 hτ).ne')
  · have h := mul_conj ζ
    rw [normSq_eq_norm_sq] at h
    rw [baseFst, ← mul_assoc, hs']
    push_cast at h ⊢
    simp [hp]
    linear_combination r * h
  · have h := mul_conj ζ
    rw [normSq_eq_norm_sq] at h
    rw [baseSnd, hs']
    push_cast at h ⊢
    simp [hp]
    linear_combination r * e * h
  · rw [← mul_assoc, hs', ← hD]
    simp [hp, abs_of_pos hr]
    ring

/-- The velocity of a curve in a set lies in its tangent cone. -/
theorem mem_tangentConeAt_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {c : ℝ → E} {x v : E} (hc : HasDerivAt c v 0) (h0 : c 0 = x)
    (hs : ∀ᶠ t in nhds 0, c t ∈ s) : v ∈ tangentConeAt ℝ s x := by
  have h1 := hc.hasFDerivAt.hasFDerivWithinAt (s := {t | c t ∈ s}) |>.mapsTo_tangent_cone
  have h2 := h1 (x := 1) (by rw [tangentConeAt_of_mem_nhds hs]; trivial)
  rw [h0] at h2
  simpa using tangentConeAt_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht) h2

/-- The tangent cone at `(1, 1, 0)` has vectors with every third coordinate. -/
theorem exists_mem_tangentConeAt {P Q : ℕ} (hQ : 0 < Q) (ε : ℝ) (u : ℂ) :
    ∃ v ∈ tangentConeAt ℝ (brane P Q ε) ![1, 1, 0], v 2 = u := by
  set e := √(1 + ε ^ 2) with he
  have he0 : 0 < e := by positivity
  have he2 : e ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  let g : ℝ → ℝ := fun s => (Q - P * ‖s * u‖ ^ 2) * ‖1 - e * conj (s * u)‖ ^ 2 +
      (P - Q * ‖s * u‖ ^ 2) * ‖e + conj (s * u)‖ ^ 2
  let r : ℝ → ℝ := fun s => √((Q + P * (1 + ε ^ 2)) / g s)
  let N : ℝ → ℝ := fun s => (1 + ‖s * u‖ ^ 2) * (r s * ‖e + conj (s * u)‖) ^ 2
  let c : ℝ → Fin 3 → ℂ := fun s => ![r s * (1 - e * conj (s * u)),
      r s * (e + conj (s * u)) * √(1 - ε ^ 2 / N s), s * u]
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hg0 : g 0 = Q + P * (1 + ε ^ 2) := by simp [g, he2]
  have hg0' : 0 < g 0 := by rw [hg0]; positivity
  have hr0 : r 0 = 1 := by
    simp only [r]
    rw [hg0, div_self (hg0 ▸ hg0'.ne'), Real.sqrt_one]
  have hN0 : N 0 = 1 + ε ^ 2 := by simp [N, hr0, he2]
  have h1 : DifferentiableAt ℝ (fun s : ℝ => (s * u : ℂ)) 0 :=
    ofRealCLM.differentiableAt.mul_const u
  have h2 : DifferentiableAt ℝ (fun s : ℝ => 1 - e * conj (s * u : ℂ)) 0 :=
    (h1.star.const_mul (e : ℂ)).const_sub 1
  have h3 : DifferentiableAt ℝ (fun s : ℝ => e + conj (s * u : ℂ)) 0 := h1.star.const_add _
  have hg : DifferentiableAt ℝ g 0 :=
    ((((h1.norm_sq ℂ).const_mul _).const_sub _).mul (h2.norm_sq ℂ)).add
      ((((h1.norm_sq ℂ).const_mul _).const_sub _).mul (h3.norm_sq ℂ))
  have hr : DifferentiableAt ℝ r 0 :=
    ((differentiableAt_const (Q + P * (1 + ε ^ 2))).div hg hg0'.ne').sqrt
      (div_pos (hg0 ▸ hg0') hg0').ne'
  have hN : DifferentiableAt ℝ N 0 :=
    ((h1.norm_sq ℂ).const_add 1).mul ((hr.mul (h3.norm ℂ (by simp [he0.ne']))).pow 2)
  have hN0' : N 0 ≠ 0 := by rw [hN0]; positivity
  have hτ : DifferentiableAt ℝ (fun s => √(1 - ε ^ 2 / N s)) 0 := by
    refine DifferentiableAt.sqrt (((differentiableAt_const (ε ^ 2)).div hN hN0').const_sub 1) ?_
    have h4 : (0 : ℝ) < 1 + ε ^ 2 := by positivity
    rw [hN0, one_sub_div h4.ne', add_sub_cancel_right]
    positivity
  have hr' : DifferentiableAt ℝ (fun s => (r s : ℂ)) 0 := ofRealCLM.differentiableAt.comp 0 hr
  have hτ' : DifferentiableAt ℝ (fun s => (√(1 - ε ^ 2 / N s) : ℂ)) 0 :=
    ofRealCLM.differentiableAt.comp 0 hτ
  have hc : DifferentiableAt ℝ c 0 := by
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i
    · exact hr'.mul h2
    · exact (hr'.mul h3).mul hτ'
    · exact h1
  refine ⟨deriv c 0, mem_tangentConeAt_of_hasDerivAt hc.hasDerivAt ?_ ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [c, hr0]
    · have h4 : (0 : ℝ) < 1 + ε ^ 2 := by positivity
      have h5 : (e : ℂ) ≠ 0 := ofReal_ne_zero.2 he0.ne'
      simp only [c, hN0, hr0, one_sub_div h4.ne', add_sub_cancel_right, Real.sqrt_div zero_le_one]
      simp [← he, h5]
    · simp [c]
  · filter_upwards [hg.continuousAt.tendsto.eventually_const_lt hg0',
      hN.continuousAt.tendsto.eventually_const_lt (hN0 ▸ lt_one_add (ε ^ 2) : ε ^ 2 < N 0)]
      with s h4 h5
    exact mem_brane_of_eq (Real.sqrt_pos.2 (div_pos (hg0 ▸ hg0') h4)) (by
      rw [Real.sq_sqrt (div_pos (hg0 ▸ hg0') h4).le]
      exact div_mul_cancel₀ _ h4.ne') h5
  · have h4 : HasDerivAt (fun s : ℝ => (s * u : ℂ)) u 0 := by
      simpa using (ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u
    exact (hasDerivAt_pi.1 hc.hasDerivAt 2).unique h4

/-- The boundary of the disc lies on the brane. -/
theorem discMap_mem_brane (P Q : ℕ) (ε θ : ℝ) :
    discMap P Q 1 (exp (θ * I)) ∈ brane P Q ε := by
  obtain ⟨hA, hB, hs⟩ := base_discMap P Q ε θ
  have hn : ‖exp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ
  refine mem_brane_iff.2 ⟨pow_ne_zero _ (exp_ne_zero _), 1, θ, one_pos, ?_, ?_, ?_⟩
  · simpa using hA
  · simpa using hB
  · rw [hs]
    simp [discMap, hn, Real.sq_sqrt (by positivity : 0 ≤ 1 + ε ^ 2)]

/-- The velocity of the boundary of the disc is tangent to the brane. -/
theorem velocity_mem_tangentConeAt (P Q : ℕ) (ε : ℝ) :
    ![Q * I, P * I, 0] ∈ tangentConeAt ℝ (brane P Q ε) ![1, 1, 0] := by
  have h (k : ℕ) : HasDerivAt (fun t : ℝ => exp (t * I) ^ (k * 1)) (k * I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t * I : ℂ)) I 0 := by
      simpa using (ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I
    exact (h1.cexp.fun_pow (k * 1)).congr_deriv (by simp)
  refine mem_tangentConeAt_of_hasDerivAt (c := fun t : ℝ => discMap P Q 1 (exp (t * I))) ?_ ?_
    (.of_forall fun t => discMap_mem_brane P Q ε t)
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact h Q
    · exact h P
    · exact hasDerivAt_const _ _
  · ext i
    fin_cases i <;> simp [discMap]

/-- The tangent space of the brane at `(1, 1, 0)`: three real linear equations. -/
theorem exists_mem_braneTangent_iff {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) :
    ∃ κ₀ > 0, ∃ κ₁ > 0, ∀ v : Fin 3 → ℂ, v ∈ braneTangent P Q ε ![1, 1, 0] ↔
      κ₀ * (v 0).re = -P * (v 2).re ∧ κ₀ * (v 1).re = Q * (v 2).re ∧
        -P * (v 0).im + Q * (v 1).im + κ₁ * (v 2).im = 0 := by
  have he : 0 < √(1 + ε ^ 2) := by positivity
  have he2 : √(1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  set e := √(1 + ε ^ 2)
  have hcone {v : Fin 3 → ℂ} (hv : v ∈ tangentConeAt ℝ (brane P Q ε) ![1, 1, 0]) :
      (Q + P * (1 + ε ^ 2)) / (e * (2 + ε ^ 2)) * (v 0).re = -P * (v 2).re ∧
      (Q + P * (1 + ε ^ 2)) / (e * (2 + ε ^ 2)) * (v 1).re = Q * (v 2).re ∧
      -P * (v 0).im + Q * (v 1).im + (P * (1 + ε ^ 2) + Q) / e * (v 2).im = 0 := by
    obtain ⟨h1, h2, h3⟩ := equations_of_mem_tangentConeAt hQ hv
    refine ⟨?_, ?_, ?_⟩
    · field_simp
      linear_combination h2 - P * h1
    · field_simp
      linear_combination (1 + ε ^ 2) * h2 + Q * h1
    · field_simp
      linear_combination -h3
  refine ⟨(Q + P * (1 + ε ^ 2)) / (e * (2 + ε ^ 2)), by positivity,
    (P * (1 + ε ^ 2) + Q) / e, by positivity, fun v => ⟨fun hv => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩⟩
  · induction hv using Submodule.span_induction with
    | mem v hv => exact hcone hv
    | zero => simp
    | add v w _ _ hv hw =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [Pi.add_apply, add_re]
        linear_combination hv.1 + hw.1
      · simp only [Pi.add_apply, add_re]
        linear_combination hv.2.1 + hw.2.1
      · simp only [Pi.add_apply, add_im]
        linear_combination hv.2.2 + hw.2.2
    | smul a v _ hv =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [Pi.smul_apply, real_smul, re_ofReal_mul]
        linear_combination a * hv.1
      · simp only [Pi.smul_apply, real_smul, re_ofReal_mul]
        linear_combination a * hv.2.1
      · simp only [Pi.smul_apply, real_smul, im_ofReal_mul]
        linear_combination a * hv.2.2
  · obtain ⟨w, hw, hw2⟩ := exists_mem_tangentConeAt hQ ε (v 2) (P := P)
    obtain ⟨h1', h2', h3'⟩ := hcone hw
    rw [hw2] at h1' h2' h3'
    have hκ : (Q + P * (1 + ε ^ 2)) / (e * (2 + ε ^ 2)) ≠ 0 := by positivity
    have h4 : v = w + (((v 0).im - (w 0).im) / Q) • ![Q * I, P * I, 0] := by
      have h5 := mul_left_cancel₀ hκ (h1.trans h1'.symm)
      have h6 := mul_left_cancel₀ hκ (h2.trans h2'.symm)
      ext i
      fin_cases i
      · refine Complex.ext ?_ ?_
        · simp [h5]
        · simp
          field_simp
          ring
      · refine Complex.ext ?_ ?_
        · simp [h6]
        · simp
          field_simp
          linear_combination h3 - h3'
      · simp [hw2]
    rw [h4]
    exact add_mem (Submodule.subset_span hw)
      (Submodule.smul_mem _ _ (Submodule.subset_span (velocity_mem_tangentConeAt P Q ε)))

end FurtherNotions.TorusKnotBrane
