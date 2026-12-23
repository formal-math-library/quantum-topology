/-
Sections of eigenlines on a cylinder with given ends.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Division
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineTransport

/-!
# Smooth sections of eigenlines

The eigenline of an endomorphism of the quaternions with the square `-1` is the image of a
projection.  For the endomorphisms of a line field on the cylinder the eigenlines form a line
bundle, and the projection commutes with the operator of Cauchy and Riemann.

Given a section without zeros near both ends of the cylinder, there is a section without zeros on
the whole cylinder which agrees with it on the left and, up to a factor `exp (π k z)`, on the right.
It is found by transport along the lines from the left to the right.

## Main definitions

* `FurtherProofs.PropertyP.lineProj`: the projection to the eigenline.
* `FurtherProofs.PropertyP.lineQuot`: the quotient of two vectors of an eigenline.

## Main results

* `FurtherProofs.PropertyP.lineDbar_lineProj`: the projection is holomorphic.
* `FurtherProofs.PropertyP.IsLineField.exists_smooth_section`: sections with given ends.
-/

open Set Filter Topology
open scoped ContDiff Quaternion Real
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The first component of a quaternion as a vector of a complex plane. -/
def planePart : ℍ[ℝ] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun q => ⟨q.re, q.imI⟩
    map_add' := fun p q => Complex.ext (by simp) (by simp)
    map_smul' := fun c q => Complex.ext (by simp) (by simp) }

theorem planePart_apply (q : ℍ[ℝ]) : planePart q = ⟨q.re, q.imI⟩ := rfl

theorem planePart_coe (c : ℂ) : planePart (c : ℍ[ℝ]) = c := by
  apply Complex.ext <;> simp [planePart_apply]

theorem coeComplex_ne_zero {c : ℂ} (hc : c ≠ 0) : (c : ℍ[ℝ]) ≠ 0 := fun h =>
  hc (by rw [← planePart_coe c, h, map_zero])

theorem coe_planePart {q : ℍ[ℝ]} (h : secondPart q = 0) : (planePart q : ℍ[ℝ]) = q := by
  rw [secondPart_apply, Complex.ext_iff] at h
  simp only [Complex.zero_re, Complex.zero_im, neg_eq_zero] at h
  ext <;> simp [planePart_apply, h]

theorem coe_mul_comm (c d : ℂ) : (c : ℍ[ℝ]) * d = d * c := by
  rw [← Quaternion.coeComplex_mul, mul_comm, Quaternion.coeComplex_mul]

/-- The projection to the eigenline for `i`. -/
def lineProj (x y : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.mul ℝ ℍ[ℝ] (1 + y) -
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (I : ℂ)).comp (ContinuousLinearMap.mul ℝ ℍ[ℝ] x))

variable {x y p q : ℍ[ℝ]}

theorem lineProj_apply (x y q : ℍ[ℝ]) :
    lineProj x y q = (2⁻¹ : ℝ) • ((1 + y) * q - x * q * (I : ℂ)) := rfl

theorem lineProj_mul (x y q : ℍ[ℝ]) (c : ℂ) : lineProj x y (q * c) = lineProj x y q * c := by
  rw [lineProj_apply, lineProj_apply, smul_mul_assoc, sub_mul, mul_assoc (x * q), coe_mul_comm]
  simp only [mul_assoc]

theorem lineProj_eq_iff : lineProj x y q = q ↔ lineEnd x y q = q * (I : ℂ) := by
  have h0 := coeComplex_I_mul_self
  have h1 : lineProj x y q = q ↔ (1 + y) * q - x * q * (I : ℂ) = (2 : ℝ) • q := by
    rw [lineProj_apply, inv_smul_eq_iff₀ two_ne_zero]
  rw [h1, lineEnd]
  constructor <;> intro h
  · have h2 : y * q - x * q * (I : ℂ) = q := by
      rw [two_smul, add_mul, one_mul, add_sub_assoc] at h
      exact add_left_cancel h
    calc x * q + y * q * (I : ℂ) = (y * q - x * q * (I : ℂ)) * (I : ℂ) := by
          rw [sub_mul, mul_assoc (x * q), h0]
          noncomm_ring
      _ = _ := by rw [h2]
  · have h2 : (x * q + y * q * (I : ℂ)) * (I : ℂ) = q * (I : ℂ) * (I : ℂ) := by rw [h]
    rw [add_mul, mul_assoc (y * q), mul_assoc q, h0, mul_neg_one, mul_neg_one] at h2
    rw [two_smul, eq_sub_of_add_eq h2]
    noncomm_ring

theorem lineProj_lineProj (h1 : x * x - y * y = -1) (h2 : x * y + y * x = 0) (q : ℍ[ℝ]) :
    lineProj x y (lineProj x y q) = lineProj x y q := by
  have h3 : x * ((1 + y) * q - x * q * (I : ℂ)) + y * ((1 + y) * q - x * q * (I : ℂ)) * (I : ℂ) =
      ((1 + y) * q - x * q * (I : ℂ)) * (I : ℂ) := by
    linear_combination (norm := noncomm_ring) h2 * q - h1 * q * (I : ℂ) +
      x * q * coeComplex_I_mul_self - y * x * q * coeComplex_I_mul_self
  rw [lineProj_eq_iff, lineEnd, lineProj_apply, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    ← smul_add, h3, smul_mul_assoc]

/-- Two vectors of an eigenline are complex multiples of each other. -/
theorem norm_sq_smul_eq (hx : x.re = 0) (hy : y.re = 0) (hp : lineProj x y p = p)
    (hq : lineProj x y q = q) : ‖p‖ ^ 2 • q = p * (planePart (star p * q) : ℂ) := by
  have hp' := congrArg star (lineProj_eq_iff.1 hp)
  have hq' := lineProj_eq_iff.1 hq
  have hI : star ((I : ℂ) : ℍ[ℝ]) = -(I : ℂ) := by
    ext <;> simp
  rw [lineEnd] at hq'
  rw [lineEnd, star_add, star_mul, star_mul, star_mul, star_mul, Quaternion.star_eq_neg.2 hx,
    Quaternion.star_eq_neg.2 hy, hI] at hp'
  have h1 : secondPart (star p * q) = 0 := by
    have h2 : ∀ u : ℍ[ℝ], secondPart ((I : ℂ) * u) = -(I * secondPart u) := fun u => by
      rw [← secondPart_star_I_mul, hI, neg_mul, map_neg, neg_neg]
    have h3 : (I : ℂ) * (star p * y * q) + star p * y * q * (I : ℂ) =
        star p * q * (I : ℂ) - (I : ℂ) * (star p * q) := by
      linear_combination (norm := noncomm_ring) hp' * q + star p * hq'
    have h4 := congrArg secondPart h3
    rw [map_add, map_sub, h2, h2, secondPart_mul_I, secondPart_mul_I, neg_add_cancel,
      sub_neg_eq_add, ← two_mul] at h4
    simpa using h4.symm
  rw [coe_planePart h1, ← mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
    ← sq, Quaternion.coe_mul_eq_smul]

/-- The quotient of two vectors of an eigenline. -/
def lineQuot (p q : ℍ[ℝ]) : ℂ := (‖p‖ ^ 2)⁻¹ • planePart (star p * q)

/-- The complex numbers in the quaternions. -/
def coeCLM : ℂ →L[ℝ] ℍ[ℝ] := Quaternion.ofComplex.toLinearMap.toContinuousLinearMap

theorem coeCLM_apply (c : ℂ) : coeCLM c = c := rfl

theorem mul_lineQuot (hx : x.re = 0) (hy : y.re = 0) (hp : lineProj x y p = p)
    (hq : lineProj x y q = q) (h0 : p ≠ 0) : p * (lineQuot p q : ℂ) = q := by
  rw [← coeCLM_apply, lineQuot, map_smul, coeCLM_apply, mul_smul_comm,
    ← norm_sq_smul_eq hx hy hp hq, inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))]

theorem contDiff_star : ContDiff ℝ ∞ fun q : ℍ[ℝ] => star q := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  exact (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff

theorem contDiffOn_lineQuot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℍ[ℝ]}
    {U : Set E} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (h0 : ∀ z ∈ U, f z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => lineQuot (f z) (g z)) U :=
  ((hf.norm_sq ℝ).inv fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 z hz))).smul
    (planePart.contDiff.comp_contDiffOn ((contDiff_star.comp_contDiffOn hf).mul hg))

theorem contDiff_lineQuot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℍ[ℝ]}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h0 : ∀ z, f z ≠ 0) :
    ContDiff ℝ ∞ fun z => lineQuot (f z) (g z) :=
  contDiffOn_univ.1 (contDiffOn_lineQuot hf.contDiffOn hg.contDiffOn fun z _ => h0 z)

theorem contDiffOn_lineProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E → ℍ[ℝ]}
    {U : Set E} (hx : ContDiffOn ℝ ∞ x U) (hy : ContDiffOn ℝ ∞ y U) :
    ContDiffOn ℝ ∞ (fun z => lineProj (x z) (y z)) U :=
  ContDiffOn.const_smul (2⁻¹ : ℝ) (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp_contDiffOn
    (contDiffOn_const.add hy)).sub (contDiffOn_const.clm_comp
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp_contDiffOn hx)))

theorem contDiff_lineProj {x y : ℂ → ℍ[ℝ]} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ fun z => lineProj (x z) (y z) :=
  contDiffOn_univ.1 (contDiffOn_lineProj hx.contDiffOn hy.contDiffOn)

theorem tendsto_lineProj {α : Type*} {l : Filter α} {x y s : α → ℍ[ℝ]} {x₀ y₀ v : ℍ[ℝ]}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) (hs : Tendsto s l (𝓝 v)) :
    Tendsto (fun z => lineProj (x z) (y z) (s z)) l (𝓝 (lineProj x₀ y₀ v)) :=
  (((hy.const_add 1).mul hs).sub ((hx.mul hs).mul_const _)).const_smul (2⁻¹ : ℝ)

/-! ### Norms -/

theorem norm_coeComplex (z : ℂ) : ‖(z : ℍ[ℝ])‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_components,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

theorem norm_lineProj_le (x y q : ℍ[ℝ]) :
    ‖lineProj x y q‖ ≤ (1 + (‖x‖ + ‖y‖)) / 2 * ‖q‖ := by
  rw [lineProj_apply, norm_smul]
  have h1 := norm_sub_le ((1 + y) * q) (x * q * (I : ℂ))
  have h2 := norm_add_le 1 y
  rw [norm_mul, norm_mul_coeComplex_I, norm_mul] at h1
  rw [norm_one] at h2
  rw [norm_inv, Real.norm_ofNat]
  nlinarith [norm_nonneg q]

theorem norm_lineProj_sub_le {x y x' y' q : ℍ[ℝ]} (hq : lineProj x' y' q = q) {ε : ℝ}
    (hx : ‖x - x'‖ ≤ ε) (hy : ‖y - y'‖ ≤ ε) : ‖lineProj x y q - q‖ ≤ ε * ‖q‖ := by
  have h1 : lineProj x y q - lineProj x' y' q =
      (2⁻¹ : ℝ) • ((y - y') * q - (x - x') * q * (I : ℂ)) := by
    rw [lineProj_apply, lineProj_apply, ← smul_sub]
    congr 1
    noncomm_ring
  rw [hq] at h1
  rw [h1, norm_smul, norm_inv, Real.norm_ofNat]
  have h2 := norm_sub_le ((y - y') * q) ((x - x') * q * (I : ℂ))
  rw [norm_mul, norm_mul_coeComplex_I, norm_mul] at h2
  nlinarith [norm_nonneg q]

/-! ### The operator of Cauchy and Riemann -/

theorem lineDbar_mul {a b s : ℂ → ℍ[ℝ]} {g : ℂ → ℂ} {z : ℂ} (hs : DifferentiableAt ℝ s z)
    (hg : DifferentiableAt ℝ g z) : lineDbar a b (fun z => s z * g z) z =
      lineDbar a b s z * g z + s z * (HolomorphicCurve.dbar g z : ℂ) := by
  have h1 : fderiv ℝ (fun z => s z * (g z : ℍ[ℝ])) z = _ :=
    (hs.hasFDerivAt.mul' (coeCLM.hasFDerivAt.comp z hg.hasFDerivAt)).fderiv
  rw [lineDbar, lineDbar, h1, HolomorphicCurve.dbar]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, coeCLM_apply,
    Function.comp_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    Quaternion.coeComplex_add, Quaternion.coeComplex_mul]
  linear_combination (norm := noncomm_ring) s z * coe_mul_comm (fderiv ℝ g z I) I +
    (fderiv ℝ s z I + b z * s z) * coe_mul_comm (g z) I

theorem dbar_exp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    HolomorphicCurve.dbar (fun z => Complex.exp (g z)) z =
      Complex.exp (g z) * HolomorphicCurve.dbar g z := by
  rw [HolomorphicCurve.dbar, hg.hasFDerivAt.cexp.fderiv, HolomorphicCurve.dbar]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem lineDbar_congr {a b s t : ℂ → ℍ[ℝ]} {z : ℂ} (h : s =ᶠ[𝓝 z] t) :
    lineDbar a b s z = lineDbar a b t z := by
  rw [lineDbar, lineDbar, h.fderiv_eq, h.eq_of_nhds]

theorem lineDbar_lineProj {a b x y s : ℂ → ℍ[ℝ]} {z : ℂ} (hx : DifferentiableAt ℝ x z)
    (hy : DifferentiableAt ℝ y z) (hs : DifferentiableAt ℝ s z)
    (hl : fderiv ℝ x z 1 + ⁅a z, x z⁆ = fderiv ℝ y z I + ⁅b z, y z⁆)
    (hr : fderiv ℝ y z 1 + ⁅a z, y z⁆ = -(fderiv ℝ x z I + ⁅b z, x z⁆)) :
    lineDbar a b (fun z => lineProj (x z) (y z) (s z)) z =
      lineProj (x z) (y z) (lineDbar a b s z) := by
  have h1 : fderiv ℝ (fun z => lineProj (x z) (y z) (s z)) z = _ :=
    ((((hy.hasFDerivAt.const_add 1).mul' hs.hasFDerivAt).sub
      ((hx.hasFDerivAt.mul' hs.hasFDerivAt).mul_const' ((I : ℂ) : ℍ[ℝ]))).const_smul
        (2⁻¹ : ℝ)).fderiv
  rw [lineDbar, lineDbar, h1]
  rw [Ring.lie_def, Ring.lie_def] at hl hr
  simp only [lineProj_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_smul_comm, smul_mul_assoc, ← smul_add]
  congr 1
  linear_combination (norm := noncomm_ring) hr * s z - hl * s z * (I : ℂ) -
    (fderiv ℝ x z I + (b z * x z - x z * b z)) * s z * coeComplex_I_mul_self

theorem IsLineField.lineDbar_lineProj {a b x y s : ℂ → ℍ[ℝ]} (h : IsLineField a b x y) {z : ℂ}
    (hs : DifferentiableAt ℝ s z) : lineDbar a b (fun z => lineProj (x z) (y z) (s z)) z =
      lineProj (x z) (y z) (lineDbar a b s z) :=
  PropertyP.lineDbar_lineProj (h.contDiff.2.2.1.differentiable (by simp) z)
    (h.contDiff.2.2.2.differentiable (by simp) z) hs (h.fderiv_left z) (h.fderiv_right z)

/-! ### Smooth sections -/

/-- **Smooth sections with given ends.** -/
theorem IsLineField.exists_smooth_section {a b x y : ℂ → ℍ[ℝ]} (h : IsLineField a b x y)
    {p : ℂ → ℍ[ℝ]} (hp : ContDiff ℝ ∞ p) (hpp : ∀ z, p (z + 2 * I) = p z)
    (hpl : ∀ z, lineProj (x z) (y z) (p z) = p z) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z, R ≤ |z.re| → p z ≠ 0) : ∃ (k : ℤ) (s : ℂ → ℍ[ℝ]), ContDiff ℝ ∞ s ∧
      (∀ z, s (z + 2 * I) = s z) ∧ (∀ z, s z ≠ 0) ∧ (∀ z, lineProj (x z) (y z) (s z) = s z) ∧
        (∀ z, z.re ≤ -R → s z = p z) ∧
          ∀ z, R + 1 ≤ z.re → s z = p z * (Complex.exp (π * k * z) : ℂ) := by
  -- the projections
  have hx := h.contDiff.2.2.1
  have hy := h.contDiff.2.2.2
  set P : ℂ → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun z => lineProj (x z) (y z)
  have hPs : ContDiff ℝ ∞ P := contDiff_lineProj hx hy
  have hPd := fun z => (hPs.differentiable (by simp) z).hasFDerivAt
  have hPP : ∀ z, P z * P z = P z := fun z => ContinuousLinearMap.ext fun q =>
    lineProj_lineProj (h.sq_eq z) (h.mul_add z) q
  set D : ℂ → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun z => fderiv ℝ P z 1
  have hDs : ContDiff ℝ ∞ D := (hPs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hPD : ∀ z, P z * D z * P z = 0 := fun z => by
    have h1 : P z * D z + D z * P z = D z := by
      have h2 := ((hPd z).clm_comp (hPd z)).fderiv
      rw [show (fun z => (P z).comp (P z)) = P from funext hPP] at h2
      exact (congrArg (fun L => L 1) h2).symm
    have h3 : P z * (P z * D z + D z * P z) = P z * D z := by rw [h1]
    rw [_root_.mul_add, ← mul_assoc, ← mul_assoc, hPP z] at h3
    exact add_eq_left.1 h3
  have hPmul : ∀ z q (c : ℂ), P z (q * c) = P z q * c := fun z q c => lineProj_mul _ _ q c
  have hDmul : ∀ z q (c : ℂ), D z (q * c) = D z q * c := fun z q c => by
    have h1 : ∀ q, HasFDerivAt (fun z => P z q) ((fderiv ℝ P z).flip q) z := fun q => by
      simpa using (hPd z).clm_apply (hasFDerivAt_const q z)
    have h2 := (h1 q).mul_const' ((c : ℂ) : ℍ[ℝ])
    rw [show (fun z => P z q * (c : ℍ[ℝ])) = fun z => P z (q * c) from
      funext fun z => (hPmul z q c).symm] at h2
    exact congrArg (fun L => L 1) ((h1 (q * c)).unique h2)
  -- periods
  have hPp : ∀ z, P (z + 2 * I) = P z := fun z => by
    simp only [P, (h.add z).2.2.1, (h.add z).2.2.2]
  have hfp : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E},
      (∀ z, f (z + 2 * I) = f z) → ∀ z, fderiv ℝ f (z + 2 * I) = fderiv ℝ f z :=
    fun {E} _ _ {f} hf z => by
      rw [← fderiv_comp_add_right]
      simp only [hf]
  have hDp : ∀ z, D (z + 2 * I) = D z := fun z => congrArg (fun L => L 1) (hfp hPp z)
  -- the term along the line
  set N : ℂ → ℝ := fun z => ‖p z‖ ^ 2 + Real.smoothTransition (R ^ 2 - z.re ^ 2)
  have hN : ∀ z, 0 < N z := fun z => by
    rcases le_or_gt R |z.re| with h1 | h1
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 (hR z h1)) 2)
        (Real.smoothTransition.nonneg _)
    · refine add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.smoothTransition.pos_of_pos ?_)
      rw [← sq_abs z.re, sub_pos]
      exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
  have hNR : ∀ z, R ≤ |z.re| → N z = ‖p z‖ ^ 2 := fun z h1 => by
    refine add_eq_left.2 (Real.smoothTransition.zero_of_nonpos ?_)
    rw [← sq_abs z.re, sub_nonpos]
    exact pow_le_pow_left₀ hR0 h1 2
  set c : ℂ → ℂ := fun z => (N z)⁻¹ • planePart (star (p z) * P z (fderiv ℝ p z 1))
  have hfs : ContDiff ℝ ∞ fun z => fderiv ℝ p z 1 :=
    (hp.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hNs : ContDiff ℝ ∞ N := (hp.norm_sq ℝ).add (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (Complex.reCLM.contDiff.pow 2)))
  have hcs : ContDiff ℝ ∞ c := (hNs.inv fun z => (hN z).ne').smul
    (planePart.contDiff.comp ((contDiff_star.comp hp).mul (hPs.clm_apply hfs)))
  have hcp : ∀ z, c (z + 2 * I) = c z := fun z => by
    simp only [c, N, hpp, hPp, hfp hpp]
    simp
  set A : ℂ → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun z => D z + (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (c z)
  have hA : ∀ z q, A z q = D z q + q * c z := fun z q => rfl
  have hAs : ContDiff ℝ ∞ A := hDs.add
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.comp (coeCLM.contDiff.comp hcs))
  have hAp : ∀ z, A (z + 2 * I) = A z := fun z => by simp only [A, hDp, hcp]
  have hpd := fun z => (hp.differentiable (by simp) z).hasFDerivAt
  have hpA : ∀ z, R ≤ |z.re| → fderiv ℝ p z 1 = A z (p z) := fun z hz => by
    have h1 : fderiv ℝ p z 1 = P z (fderiv ℝ p z 1) + D z (p z) := by
      have h2 := ((hPd z).clm_apply (hpd z)).fderiv
      rw [show (fun z => P z (p z)) = p from funext hpl] at h2
      exact congrArg (fun L => L 1) h2
    have h2 := norm_sq_smul_eq (h.re_eq z).2.2.1 (h.re_eq z).2.2.2 (hpl z)
      (lineProj_lineProj (h.sq_eq z) (h.mul_add z) (fderiv ℝ p z 1))
    have h3 : ((c z : ℂ) : ℍ[ℝ]) = (‖p z‖ ^ 2)⁻¹ •
        ((planePart (star (p z) * P z (fderiv ℝ p z 1)) : ℂ) : ℍ[ℝ]) := by
      rw [← coeCLM_apply, ← coeCLM_apply, ← map_smul, ← hNR z hz]
    rw [hA, h3, mul_smul_comm, ← h2, inv_smul_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hR z hz))),
      add_comm]
    exact h1
  -- the transport
  obtain ⟨σ, hσ, hσ0, hσA⟩ := exists_fderiv_one_eq hAs hp (-R)
  have hσd := fun z => (hσ.differentiable (by simp) z).hasFDerivAt
  have hσl : ∀ z, z.re ≤ -R → σ z = p z := fun z hz => by
    refine eq_of_fderiv_one_eq (z₀ := ⟨-R, z.im⟩) hAs.continuous (hσ.differentiable (by simp))
      (hp.differentiable (by simp)) rfl (hσ0 _ rfl) (fun u _ _ => hσA u) fun u _ hu => hpA u ?_
    rw [uIcc_of_ge hz] at hu
    rw [abs_of_nonpos (hu.2.trans (neg_nonpos.2 hR0))]
    exact le_neg_of_le_neg hu.2
  have hσP : ∀ z, P z (σ z) = σ z := fun z => by
    have h1 : ContDiff ℝ ∞ fun z => (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (c z) - P z * D z :=
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.comp (coeCLM.contDiff.comp hcs)).sub
        (hPs.clm_comp hDs)
    refine (sub_eq_zero.1 (eq_zero_of_fderiv_one_eq (z := z) (z₀ := ⟨-R, z.im⟩)
      (σ := fun z => σ z - P z (σ z)) h1.continuous
      ((hσ.sub (hPs.clm_apply hσ)).differentiable (by simp)) rfl ?_ fun u _ _ => ?_)).symm
    · rw [hσ0 _ rfl]
      exact sub_eq_zero.2 (hpl _).symm
    · have h2 := ((hσd u).sub ((hPd u).clm_apply (hσd u))).fderiv
      have h3 : P u (D u (P u (σ u))) = 0 := congrArg (fun L => L (σ u)) (hPD u)
      calc fderiv ℝ (fun z => σ z - P z (σ z)) u 1 =
            fderiv ℝ σ u 1 - (P u (fderiv ℝ σ u 1) + D u (σ u)) := congrArg (fun L => L 1) h2
        _ = (σ u - P u (σ u)) * (c u : ℍ[ℝ]) - P u (D u (σ u - P u (σ u))) := by
          rw [hσA, hA, map_add, hPmul, map_sub, map_sub, h3, sub_zero, sub_mul]
          abel
  have hσn : ∀ z, σ z ≠ 0 := fun z hz => by
    refine hR ⟨-R, z.im⟩ (by simp [abs_of_nonneg hR0]) ?_
    rw [← hσ0 _ rfl]
    exact eq_zero_of_fderiv_one_eq (z₀ := z) hAs.continuous (hσ.differentiable (by simp)) rfl hz
      fun u _ _ => hσA u
  have hσp : ∀ z, σ (z + 2 * I) = σ z := fun z => by
    refine eq_of_fderiv_one_eq (σ := fun z => σ (z + 2 * I)) (z₀ := ⟨-R, z.im⟩) hAs.continuous
      ((hσ.comp (contDiff_id.add contDiff_const)).differentiable (by simp))
      (hσ.differentiable (by simp)) rfl ?_ (fun u _ _ => ?_) fun u _ _ => hσA u
    · rw [hσ0 _ (by simp), hσ0 _ rfl, hpp]
    · rw [fderiv_comp_add_right, hσA, hAp]
  -- the right end
  set f : ℝ → ℂ := fun t => lineQuot (p (R + t * I)) (σ (R + t * I))
  have hline : ContDiff ℝ ∞ fun t : ℝ => (R : ℂ) + t * I :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hpR : ∀ t : ℝ, p (R + t * I) ≠ 0 := fun t => hR _ (by simp [le_abs_self])
  have hf : ContDiff ℝ ∞ f := contDiff_lineQuot (hp.comp hline) (hσ.comp hline) hpR
  have hfe : ∀ t : ℝ, σ (R + t * I) = p (R + t * I) * (f t : ℂ) := fun t =>
    (mul_lineQuot (h.re_eq _).2.2.1 (h.re_eq _).2.2.2 (hpl _) (hσP _) (hpR t)).symm
  have hf0 : ∀ t, f t ≠ 0 := fun t h0 => hσn (R + t * I) (by rw [hfe, h0]; simp)
  have hfper : ∀ t, f (t + 2) = f t := fun t => by
    have h2 : (R : ℂ) + (t + 2 : ℝ) * I = R + t * I + 2 * I := by
      push_cast
      ring
    simp only [f, h2, hpp, hσp]
  have hσr : ∀ z, R ≤ z.re → σ z = p z * (f z.im : ℂ) := fun z hz => by
    refine eq_of_fderiv_one_eq (τ := fun u => p u * (f z.im : ℂ)) (z₀ := R + z.im * I)
      hAs.continuous (hσ.differentiable (by simp))
      ((hp.mul contDiff_const).differentiable (by simp)) (by simp) (hfe _) (fun u _ _ => hσA u)
      fun u _ hu => ?_
    have h2 : fderiv ℝ p u 1 = A u (p u) := hpA u (by
      rw [show ((R : ℂ) + z.im * I).re = R by simp, uIcc_of_le hz] at hu
      exact hu.1.trans (le_abs_self _))
    rw [((hpd u).mul_const' _).fderiv, hA, hDmul, mul_assoc, coe_mul_comm, ← mul_assoc, ← add_mul,
      ← hA, ← h2]
    rfl
  obtain ⟨k, g, hg, hgf, hgp⟩ := exists_exp_eq_of_periodic hf hf0 hfper
  set χ : ℂ → ℝ := fun z => Real.smoothTransition (z.re - R)
  set e : ℂ → ℂ := fun z => Complex.exp (-(χ z * (g z.im - π * k * z)))
  have he : ContDiff ℝ ∞ e := Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (Complex.reCLM.contDiff.sub contDiff_const))).mul
      ((hg.comp Complex.imCLM.contDiff).sub (contDiff_const.mul contDiff_id))).neg
  refine ⟨k, fun z => σ z * (e z : ℂ), hσ.mul (coeCLM.contDiff.comp he), fun z => ?_, fun z => ?_,
    fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h2 : e (z + 2 * I) = e z := by
      have h3 : (z + 2 * I).im = z.im + 2 := by simp
      have h4 : (z + 2 * I).re = z.re := by simp
      simp only [e, χ, h3, h4, hgp]
      congr 1
      ring
    simp only [h2, hσp]
  · exact mul_ne_zero (hσn z) (coeComplex_ne_zero (Complex.exp_ne_zero _))
  · exact (hPmul _ _ _).trans (by rw [hσP])
  · have h2 : χ z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [e, h2, hσl z hz]
    simp
  · have h2 : χ z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h3 : Complex.exp (g z.im) * e z = Complex.exp (π * k * z) := by
      simp only [e, h2]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    show σ z * (e z : ℍ[ℝ]) = _
    rw [hσr z (by linarith), ← hgf, mul_assoc, ← Quaternion.coeComplex_mul, h3]

end FurtherProofs.PropertyP
