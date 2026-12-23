import Canon.Lemmas.Knot.TrefoilCoordinates
import Canon.Lemmas.Topology.CoveringLift

/-!
# Two loops in the complement of the trefoil that do not commute

The complement of the trefoil of Chmutov–Duzhin–Mostovoy 1.1.3 maps to the space of cubics with
distinct roots (`TrefoilComplement.coeff`), over which the space of ordered roots is a covering.
The core circle of the torus carrying the trefoil lifts to an exchange of two roots, and a loop
through the origin around the outside of the torus lifts to a rotation of the three roots.  These
two permutations do not commute, so the two loops do not commute up to homotopy: the fundamental
group of the complement of the trefoil is not commutative.
-/

open Topology Set unitInterval CubicCovering CoveringLift

namespace TrefoilComplement

/-- The distance from the `z`-axis of a point given by its coordinates. -/
theorem rho_pt (a b c : ℝ) : rho (pt a b c) = Real.sqrt (a ^ 2 + b ^ 2) := by
  simp [rho]

/-- The distance from the core circle of a point given by its coordinates. -/
theorem coreDist_pt (a b c : ℝ) :
    coreDist (pt a b c) = Real.sqrt ((Real.sqrt (a ^ 2 + b ^ 2) - 2) ^ 2 + c ^ 2) := by
  simp [coreDist, rho]

/-- Points of the trefoil are at distance `1` from the core circle. -/
theorem coreDist_eq_one_of_mem {p : E3} (hp : p ∈ range curve) : coreDist p = 1 := by
  obtain ⟨t, rfl⟩ := hp
  exact coreDist_curve t

/-! ### The loop around the outside of the torus -/

/-- A circle of radius `2` around the core circle, in the half-plane `y = 0`, `x ≤ 0`, through
the origin. -/
noncomputable def betaFun (s : ℝ) : E3 :=
  pt (2 * Real.cos (2 * Real.pi * s) - 2) 0 (-(2 * Real.sin (2 * Real.pi * s)))

/-- On the outer loop the distance from the `z`-axis is `2 - 2 cos`. -/
theorem rho_beta (s : ℝ) : rho (betaFun s) = 2 - 2 * Real.cos (2 * Real.pi * s) := by
  rw [betaFun, rho_pt]
  have h : 2 * Real.cos (2 * Real.pi * s) - 2 ≤ 0 := by
    linarith [Real.cos_le_one (2 * Real.pi * s)]
  rw [show (2 * Real.cos (2 * Real.pi * s) - 2) ^ 2 + (0 : ℝ) ^ 2
    = (2 * Real.cos (2 * Real.pi * s) - 2) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonpos h]
  ring

/-- The outer loop stays at distance `2` from the core circle. -/
theorem coreDist_beta (s : ℝ) : coreDist (betaFun s) = 2 := by
  have hr := rho_beta s
  unfold coreDist
  rw [hr]
  have : (2 - 2 * Real.cos (2 * Real.pi * s) - 2) ^ 2 + (betaFun s 2) ^ 2 = 2 ^ 2 := by
    simp only [betaFun, pt_apply_two]
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    linear_combination 4 * this
  rw [this, Real.sqrt_sq (by norm_num)]

/-- The outer loop misses the trefoil. -/
theorem beta_not_mem (s : ℝ) : betaFun s ∉ range curve := fun h => by
  have := coreDist_eq_one_of_mem h
  rw [coreDist_beta] at this
  norm_num at this

/-- On the outer loop `wFun` vanishes. -/
theorem wFun_beta (s : ℝ) : wFun (betaFun s) = 0 := by
  unfold wFun
  rw [chi_eq_zero (coreDist_beta s).ge]
  simp

/-- On the outer loop `zFun` runs once around a circle of radius `4`. -/
theorem zFun_beta (s : ℝ) :
    zFun (betaFun s) = ⟨-(4 * Real.cos (2 * Real.pi * s)), -(4 * Real.sin (2 * Real.pi * s))⟩ := by
  unfold zFun modW offTorus
  rw [chi_eq_zero (coreDist_beta s).ge, coreDist_beta, rho_beta, mk_mul_ofReal]
  simp only [betaFun, pt_apply_two]
  have : max (1 - (2 : ℝ)) (2 * (2 - 1)) = 2 := by norm_num
  rw [this]
  congr 1 <;> ring

/-- The cubics along the outer loop are `x³ - 8 e^{iθ}`. -/
theorem coeff_beta (s : ℝ) :
    coeff (betaFun s) =
      (0, ⟨-(8 * Real.cos (2 * Real.pi * s)), -(8 * Real.sin (2 * Real.pi * s))⟩) := by
  unfold coeff
  rw [wFun_beta, zFun_beta]
  refine Prod.ext (by simp) ?_
  apply Complex.ext <;> simp <;> ring

/-! ### The core circle -/

/-- The core circle of the torus, starting at `(-2, 0, 0)`. -/
noncomputable def alphaFun (s : ℝ) : E3 :=
  pt (-(2 * Real.cos (2 * Real.pi * s))) (-(2 * Real.sin (2 * Real.pi * s))) 0

/-- The core circle is at distance `2` from the `z`-axis. -/
theorem rho_alpha (s : ℝ) : rho (alphaFun s) = 2 := by
  rw [alphaFun, rho_pt]
  have : (-(2 * Real.cos (2 * Real.pi * s))) ^ 2 + (-(2 * Real.sin (2 * Real.pi * s))) ^ 2
      = 2 ^ 2 := by
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    linear_combination 4 * this
  rw [this, Real.sqrt_sq (by norm_num)]

/-- The core circle is at distance `0` from itself. -/
theorem coreDist_alpha (s : ℝ) : coreDist (alphaFun s) = 0 := by
  have hr := rho_alpha s
  unfold coreDist
  rw [hr]
  simp [alphaFun]

/-- The core circle misses the trefoil. -/
theorem alpha_not_mem (s : ℝ) : alphaFun s ∉ range curve := fun h => by
  have := coreDist_eq_one_of_mem h
  rw [coreDist_alpha] at this
  norm_num at this

/-- The cubics along the core circle are `x³ + 6 e^{iθ} x`. -/
theorem coeff_alpha (s : ℝ) :
    coeff (alphaFun s) =
      (⟨6 * Real.cos (2 * Real.pi * s), 6 * Real.sin (2 * Real.pi * s)⟩, 0) := by
  have hd := coreDist_alpha s
  have hchi : chi (alphaFun s) = 1 := chi_eq_one (by rw [hd]; norm_num)
  unfold coeff
  have hw : wFun (alphaFun s)
      = ⟨-(2 * Real.cos (2 * Real.pi * s)), -(2 * Real.sin (2 * Real.pi * s))⟩ := by
    unfold wFun
    rw [hchi]
    simp [alphaFun]
  have hz : zFun (alphaFun s) = 0 := by
    unfold zFun
    rw [rho_alpha]
    have : ((⟨2 - 2, alphaFun s 2⟩ : ℂ)) = 0 := by
      apply Complex.ext <;> simp [alphaFun]
    rw [this, zero_mul]
  rw [hw, hz]
  refine Prod.ext ?_ (by simp)
  apply Complex.ext <;> simp <;> ring

/-! ### The segment from the origin to the core circle -/

/-- The segment from the origin to the point `(-2, 0, 0)` of the core circle. -/
noncomputable def gammaFun (s : ℝ) : E3 := pt (-(2 * s)) 0 0

/-- On the segment the distance from the `z`-axis is `2 s`. -/
theorem rho_gamma {s : ℝ} (hs : 0 ≤ s) : rho (gammaFun s) = 2 * s := by
  rw [gammaFun, rho_pt]
  rw [show (-(2 * s)) ^ 2 + (0 : ℝ) ^ 2 = (2 * s) ^ 2 by ring, Real.sqrt_sq
      (mul_nonneg zero_le_two hs)]

/-- On the segment the distance from the core circle is `2 - 2 s`. -/
theorem coreDist_gamma {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : coreDist (gammaFun s) = 2 - 2 * s := by
  have hr := rho_gamma hs
  unfold coreDist
  rw [hr]
  have : (2 * s - 2) ^ 2 + (gammaFun s 2) ^ 2 = (2 - 2 * s) ^ 2 := by
    simp only [gammaFun, pt_apply_two]; ring
  rw [this, Real.sqrt_sq (sub_nonneg.2 (mul_le_of_le_one_right zero_le_two hs1))]

/-- The value of `wFun` on the segment is the real number `-2 s χ`. -/
theorem wFun_gamma (s : ℝ) :
    wFun (gammaFun s) = ((-(2 * s) * chi (gammaFun s) : ℝ) : ℂ) := by
  unfold wFun
  rw [mk_mul_ofReal]
  apply Complex.ext <;> simp [gammaFun]

/-- The value of `zFun` on the segment is a real number. -/
theorem zFun_gamma {s : ℝ} (hs : 0 ≤ s) :
    zFun (gammaFun s) = (((2 * s - 2) * (modW (gammaFun s) * Real.sqrt (modW (gammaFun s))
      + offTorus (gammaFun s)) : ℝ) : ℂ) := by
  unfold zFun
  rw [mk_mul_ofReal, rho_gamma hs]
  apply Complex.ext <;> simp [gammaFun]

/-- The cut-off is positive on the segment away from the origin. -/
theorem chi_gamma_pos {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : 0 < chi (gammaFun s) := by
  unfold chi
  rw [coreDist_gamma hs.le hs1]
  apply lt_max_of_lt_right
  apply lt_min one_pos
  exact sub_pos.2 (sub_lt_self _ (mul_pos zero_lt_two hs))

/-- The segment misses the trefoil: there `zFun ^ 2 ≥ 0 ≥ wFun ^ 3`, and the two do not vanish
together. -/
theorem gamma_not_mem {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : gammaFun s ∉ range curve := fun h => by
  have hzw := zFun_sq_eq_of_mem h
  rw [zFun_gamma hs, wFun_gamma s, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at hzw
  have hreal := Complex.ofReal_injective hzw
  set R := modW (gammaFun s) * Real.sqrt (modW (gammaFun s)) + offTorus (gammaFun s) with hR
  have hχ := chi_nonneg (gammaFun s)
  have h1 : 0 ≤ ((2 * s - 2) * R) ^ 2 := sq_nonneg _
  have h2 : (-(2 * s) * chi (gammaFun s)) ^ 3 ≤ 0 := by
    have : 0 ≤ (2 * s * chi (gammaFun s)) ^ 3 := pow_nonneg (by positivity) 3
    have e : (-(2 * s) * chi (gammaFun s)) ^ 3 = -(2 * s * chi (gammaFun s)) ^ 3 := by ring
    rw [e]; exact neg_nonpos.2 this
  have h3 : (2 * s * chi (gammaFun s)) ^ 3 = 0 := by
    have e : (-(2 * s) * chi (gammaFun s)) ^ 3 = -(2 * s * chi (gammaFun s)) ^ 3 := by ring
    linarith
  have h4 : 2 * s * chi (gammaFun s) = 0 := by
    exact pow_eq_zero_iff (three_ne_zero) |>.1 h3
  have hs0 : s = 0 := by
    by_contra hne
    have hpos : 0 < s := lt_of_le_of_ne hs (Ne.symm hne)
    have := chi_gamma_pos hpos hs1
    have : 0 < 2 * s * chi (gammaFun s) := by positivity
    exact this.not_ge h4.le
  subst hs0
  have hoff : offTorus (gammaFun 0) = 2 := by
    unfold offTorus
    rw [coreDist_gamma le_rfl zero_le_one]
    norm_num
  have hRpos : 0 < R := by
    rw [hR, hoff]
    have := mul_nonneg (modW_nonneg (gammaFun 0)) (Real.sqrt_nonneg (modW (gammaFun 0)))
    exact add_pos_of_nonneg_of_pos this zero_lt_two
  have h5 : ((2 * (0 : ℝ) - 2) * R) ^ 2 = 0 := by rw [hreal]; simp
  have h6 : (2 * (0 : ℝ) - 2) * R = 0 := pow_eq_zero_iff two_ne_zero |>.1 h5
  nlinarith

/-! ### The complement and the three paths -/

/-- The complement of the trefoil curve. -/
abbrev Compl : Type := ↥(range curve)ᶜ

/-- The map from the complement of the trefoil to coefficient space. -/
noncomputable def toCoeff (x : Compl) : ℂ × ℂ := coeff x.1

/-- The map from the complement to coefficient space is continuous. -/
theorem continuous_toCoeff : Continuous toCoeff := continuous_coeff.comp continuous_subtype_val

/-- The cubic of a point off the trefoil has distinct roots. -/
theorem toCoeff_mem_base (x : Compl) : toCoeff x ∈ base := (coeff_mem_base_iff x.1).2 x.2

/-- The outer loop is continuous. -/
theorem continuous_betaFun : Continuous betaFun := by
  unfold betaFun
  exact continuous_pt (by fun_prop) continuous_const (by fun_prop)

/-- The core circle is continuous. -/
theorem continuous_alphaFun : Continuous alphaFun := by
  unfold alphaFun
  exact continuous_pt (by fun_prop) (by fun_prop) continuous_const

/-- The segment is continuous. -/
theorem continuous_gammaFun : Continuous gammaFun := by
  unfold gammaFun
  exact continuous_pt (by fun_prop) continuous_const continuous_const

/-- The outer loop starts at the origin. -/
theorem betaFun_zero : betaFun 0 = pt 0 0 0 := by simp [betaFun]

/-- The outer loop ends at the origin. -/
theorem betaFun_one : betaFun 1 = pt 0 0 0 := by simp [betaFun]

/-- The segment starts at the origin. -/
theorem gammaFun_zero : gammaFun 0 = pt 0 0 0 := by simp [gammaFun]

/-- The segment ends at `(-2, 0, 0)`. -/
theorem gammaFun_one : gammaFun 1 = pt (-2) 0 0 := by simp [gammaFun]

/-- The core circle starts at `(-2, 0, 0)`. -/
theorem alphaFun_zero : alphaFun 0 = pt (-2) 0 0 := by simp [alphaFun]

/-- The core circle ends at `(-2, 0, 0)`. -/
theorem alphaFun_one : alphaFun 1 = pt (-2) 0 0 := by simp [alphaFun]

/-- The origin, a point of the complement of the trefoil. -/
noncomputable def origin : Compl := ⟨pt 0 0 0, by rw [← betaFun_zero]; exact beta_not_mem 0⟩

/-- The point `(-2, 0, 0)` of the core circle, in the complement of the trefoil. -/
noncomputable def corePoint : Compl :=
  ⟨pt (-2) 0 0, by rw [← alphaFun_zero]; exact alpha_not_mem 0⟩

/-- The loop around the outside of the torus, based at the origin. -/
noncomputable def betaPath : Path origin origin where
  toFun s := ⟨betaFun s, beta_not_mem s⟩
  continuous_toFun := (continuous_betaFun.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (by simpa [origin] using betaFun_zero)
  target' := Subtype.ext (by simpa [origin] using betaFun_one)

/-- The core circle, as a loop based at `(-2, 0, 0)`. -/
noncomputable def alphaPath : Path corePoint corePoint where
  toFun s := ⟨alphaFun s, alpha_not_mem s⟩
  continuous_toFun := (continuous_alphaFun.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (by simpa [corePoint] using alphaFun_zero)
  target' := Subtype.ext (by simpa [corePoint] using alphaFun_one)

/-- The segment from the origin to `(-2, 0, 0)`. -/
noncomputable def gammaPath : Path origin corePoint where
  toFun s := ⟨gammaFun s, gamma_not_mem s.2.1 s.2.2⟩
  continuous_toFun := (continuous_gammaFun.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (by simpa [origin] using gammaFun_zero)
  target' := Subtype.ext (by simpa [corePoint] using gammaFun_one)

/-! ### Lifts to the space of roots -/

/-- A primitive cube root of unity. -/
noncomputable def omega : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The cube root of unity satisfies `ω² + ω + 1 = 0`. -/
theorem omega_sq_add : omega ^ 2 + omega + 1 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omega, pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith
  · simp only [omega, pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

/-- The cube root of unity is `e^{2πi/3}`. -/
theorem exp_two_pi_div_three : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = omega := by
  rw [exp_real_mul_I]
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hc, hs, omega]

/-- The base point of the space of roots: the cube roots `2`, `2ω`, `2ω²` of `8`. -/
noncomputable def root₀ : ℂ × ℂ := (2, 2 * omega)

/-- The point of the space of roots above the core point: the roots `0`, `±i√6`. -/
noncomputable def root₁ : ℂ × ℂ := (0, ⟨0, Real.sqrt 6⟩)

/-- The loop around the outside of the torus rotates the three roots. -/
theorem lifts_beta : Lifts coeffMap toCoeff betaPath root₀ (rotate root₀) := by
  let E : I → ℂ := fun s => Complex.exp (((2 * Real.pi * s / 3 : ℝ) : ℂ) * Complex.I)
  have hE : Continuous E := by fun_prop
  refine ⟨⟨fun s => (2 * E s, 2 * omega * E s), by fun_prop⟩, ?_, ?_, fun s => ?_⟩
  · simp [E, root₀]
  · have h1 : E 1 = omega := by
      simp only [E]
      rw [← exp_two_pi_div_three]
      simp
    have := omega_sq_add
    simp only [ContinuousMap.coe_mk, h1, root₀, rotate]
    refine Prod.ext rfl ?_
    simp only
    linear_combination 2 * this
  · change coeffMap (2 * E s, 2 * omega * E s) = coeff (betaFun s)
    rw [coeff_beta]
    have h3 : E s ^ 3 = ⟨Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)⟩ := by
      simp only [E]
      rw [← Complex.exp_nat_mul, ← exp_real_mul_I]
      congr 1
      push_cast
      ring
    have hω := omega_sq_add
    simp only [coeffMap]
    refine Prod.ext ?_ ?_
    · simp only
      linear_combination (-4 * E s ^ 2) * hω
    · simp only
      have : 2 * E s * (2 * omega * E s) * (2 * E s + 2 * omega * E s) = -8 * E s ^ 3 := by
        linear_combination (8 * E s ^ 3) * hω
      rw [this, h3]
      apply Complex.ext <;> simp

/-- The core circle exchanges the two roots `±i√6`. -/
theorem lifts_alpha : Lifts coeffMap toCoeff alphaPath root₁ (swapLast root₁) := by
  let E : I → ℂ := fun s => Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I)
  have hE : Continuous E := by fun_prop
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hsq : ((⟨0, Real.sqrt 6⟩ : ℂ)) ^ 2 = -6 := by
    apply Complex.ext
    · simp [pow_two, h6]
    · simp [pow_two]
  refine ⟨⟨fun s => (0, (⟨0, Real.sqrt 6⟩ : ℂ) * E s), by fun_prop⟩, ?_, ?_, fun s => ?_⟩
  · simp [E, root₁]
  · have h1 : E 1 = -1 := by
      simp only [E]
      rw [← Complex.exp_pi_mul_I]
      simp
    simp only [ContinuousMap.coe_mk, h1, root₁, swapLast]
    refine Prod.ext rfl ?_
    simp only
    ring
  · change coeffMap (0, (⟨0, Real.sqrt 6⟩ : ℂ) * E s) = coeff (alphaFun s)
    rw [coeff_alpha]
    have h2 : E s ^ 2 = ⟨Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)⟩ := by
      simp only [E]
      rw [← Complex.exp_nat_mul, ← exp_real_mul_I]
      congr 1
      push_cast
      ring
    simp only [coeffMap]
    refine Prod.ext ?_ ?_
    · simp only
      have : -((0 : ℂ) ^ 2 + 0 * ((⟨0, Real.sqrt 6⟩ : ℂ) * E s)
            + ((⟨0, Real.sqrt 6⟩ : ℂ) * E s) ^ 2)
          = 6 * E s ^ 2 := by
        rw [mul_pow, hsq]; ring
      rw [this, h2]
      apply Complex.ext <;> simp
    · simp

/-- The base point of the space of roots lies above the origin. -/
theorem coeffMap_root₀ : coeffMap root₀ = toCoeff origin := by
  have h := lifts_beta
  obtain ⟨Γ, h0, -, hΓ⟩ := h
  have := hΓ 0
  rw [h0] at this
  rw [this, betaPath.source]

/-- The segment from the origin to the core circle carries the roots `2`, `2ω`, `2ω²` to the
roots `0`, `i√6`, `-i√6`. -/
theorem lifts_gamma : Lifts coeffMap toCoeff gammaPath root₀ root₁ := by
  obtain ⟨Γ, h0, hΓ⟩ := exists_lift isCoveringMapOn_coeffMap continuous_toCoeff toCoeff_mem_base
    gammaPath root₀ coeffMap_root₀
  refine ⟨Γ, h0, ?_, hΓ⟩
  have hval : ∀ s : I, coeffMap (Γ s) = (((6 * (s : ℝ) * chi (gammaFun s) : ℝ) : ℂ),
      ((2 * ((2 * (s : ℝ) - 2) * (modW (gammaFun s) * Real.sqrt (modW (gammaFun s))
        + offTorus (gammaFun s))) : ℝ) : ℂ)) := by
    intro s
    rw [hΓ s]
    change coeff (gammaFun s) = _
    unfold coeff
    rw [wFun_gamma, zFun_gamma s.2.1]
    refine Prod.ext ?_ ?_
    · simp only
      push_cast
      ring
    · simp only
      push_cast
      exact rfl
  have hreal := real_lift (Γ := Γ) (fun s => by rw [hΓ s]; exact toCoeff_mem_base _)
    (fun s => by rw [hval s]; exact Complex.ofReal_im _)
    (fun s => by rw [hval s]; exact Complex.ofReal_im _)
    (fun s => by
      rw [hval s, Complex.ofReal_re]
      have := chi_nonneg (gammaFun s)
      have := s.2.1
      positivity)
    (by rw [h0]; simp [root₀])
    (by
      rw [h0]
      simp only [root₀, omega]
      simp)
  obtain ⟨hu, hv⟩ := hreal 1
  have h1 : coeffMap (Γ 1) = (6, 0) := by
    rw [hval 1]
    have hd : coreDist (gammaFun ((1 : I) : ℝ)) = 0 := by
      rw [coreDist_gamma (by simp) (by simp)]; simp
    have hchi : chi (gammaFun ((1 : I) : ℝ)) = 1 := chi_eq_one (by rw [hd]; norm_num)
    rw [hchi]
    refine Prod.ext ?_ ?_
    · simp
    · simp
  -- the real root is zero
  have hfst : (Γ 1).1 = 0 := by
    have hroot := root_fst (Γ 1)
    rw [h1] at hroot
    simp only [add_zero] at hroot
    have hur : (Γ 1).1 = (((Γ 1).1.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hu])
    rw [hur] at hroot ⊢
    have hr : ((Γ 1).1.re) ^ 3 + 6 * (Γ 1).1.re = 0 := by
      have : ((((Γ 1).1.re ^ 3 + 6 * (Γ 1).1.re : ℝ)) : ℂ) = 0 := by
        push_cast
        linear_combination hroot
      exact_mod_cast this
    have : (Γ 1).1.re = 0 := by
      have hfac : (Γ 1).1.re * ((Γ 1).1.re ^ 2 + 6) = 0 := by linear_combination hr
      rcases mul_eq_zero.1 hfac with h | h
      · exact h
      · nlinarith [sq_nonneg ((Γ 1).1.re)]
    rw [this]; simp
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hsnd : (Γ 1).2 = ⟨0, Real.sqrt 6⟩ := by
    have hc := congrArg Prod.fst h1
    simp only [coeffMap, hfst] at hc
    have hsq : (Γ 1).2 ^ 2 = -6 := by linear_combination -hc
    have hfac : ((Γ 1).2 - ⟨0, Real.sqrt 6⟩) * ((Γ 1).2 + ⟨0, Real.sqrt 6⟩) = 0 := by
      have hI : ((⟨0, Real.sqrt 6⟩ : ℂ)) ^ 2 = -6 := by
        apply Complex.ext
        · simp [pow_two, h6]
        · simp [pow_two]
      linear_combination hsq - hI
    rcases mul_eq_zero.1 hfac with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have : (Γ 1).2 = -⟨0, Real.sqrt 6⟩ := by linear_combination h
      rw [this] at hv
      simp at hv
      have : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
      exact hv.not_ge this
  exact Prod.ext hfst hsnd

/-- The loop that runs along the segment, around the core circle, and back. -/
noncomputable def corePath : Path origin origin := (gammaPath.trans alphaPath).trans gammaPath.symm

/-- The loop through the core circle exchanges two of the three roots. -/
theorem lifts_core : Lifts coeffMap toCoeff corePath root₀ (swapLast root₀) :=
  (lifts_gamma.trans lifts_alpha).trans (lifts_gamma.map continuous_swapLast coeffMap_swapLast).symm

/-- The complement of the trefoil has two loops that do not commute up to homotopy. -/
theorem not_homotopic_core_beta :
    ¬ (corePath.trans betaPath).Homotopic (betaPath.trans corePath) := by
  refine not_homotopic_of_lifts isCoveringMapOn_coeffMap continuous_toCoeff toCoeff_mem_base
    lifts_core (lifts_beta.map continuous_swapLast coeffMap_swapLast) lifts_beta
    (lifts_core.map continuous_rotate coeffMap_rotate) ?_
  intro h
  have h1 := congrArg Prod.fst h
  simp only [swapLast, rotate, root₀] at h1
  have h2 := congrArg Complex.im h1
  simp [omega] at h2
  have : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  linarith

end TrefoilComplement
