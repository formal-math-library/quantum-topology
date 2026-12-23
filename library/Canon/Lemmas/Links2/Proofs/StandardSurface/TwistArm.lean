import Canon.Lemmas.Links2.Proofs.DehnTwist.AnnularBand
import Canon.Lemmas.QuantumRep.InfiniteImage.Twists
import Canon.Published2.DehnTwist.MappingClass

/-!
# The twists of the arms of the standard surface

A twist arm of an open subset of `ℝ³` has a chart onto a slab of a ball that carries the standard
surface to the sphere of radius `2`.  Its twist restricts to the standard surface.  This is the
official Dehn twist along the annular band that the chart makes of a zone of the sphere.

## Main results

* `Published2.Links.TwistArm.surface_eq_twist`, `Published2.Links.TwistArm.exists_surface_eq_twist`:
  the twist of an arm is a Dehn twist along an annular band.
* `Published2.Links.TwistArm.exists_neckDehnTwist_eq`: the twist along the neck curve.
-/

open Set Function Surface
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.TwistArm

/-! ### The zone of the sphere -/

/-- A smooth increasing function from the line onto the interval `(-c, c)`. -/
def height (c s : ℝ) : ℝ := 2 * c / Real.pi * Real.arctan s

/-- The function is smooth. -/
theorem contDiff_height (c : ℝ) : ContDiff ℝ ∞ (height c) :=
  contDiff_const.mul Real.contDiff_arctan

/-- The function increases. -/
theorem strictMono_height {c : ℝ} (hc : 0 < c) : StrictMono (height c) :=
  Real.arctan_strictMono.const_mul (by positivity)

/-- The values lie between `-c` and `c`. -/
theorem abs_height_lt {c : ℝ} (hc : 0 < c) (s : ℝ) : |height c s| < c := by
  have h1 := Real.neg_pi_div_two_lt_arctan s
  have h2 := Real.arctan_lt_pi_div_two s
  have h3 : |Real.arctan s| < Real.pi / 2 := abs_lt.2 ⟨by linarith, h2⟩
  rw [height, abs_mul, abs_of_pos (by positivity)]
  calc _ < 2 * c / Real.pi * (Real.pi / 2) := by gcongr
    _ = c := by field_simp

/-- Every number between `-c` and `c` is a value. -/
theorem exists_height_eq {c x : ℝ} (hx : |x| < c) : ∃ s, height c s = x := by
  have hc : 0 < c := (abs_nonneg x).trans_lt hx
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  refine ⟨Real.tan (x / c * (Real.pi / 2)), ?_⟩
  have h3 : |x / c| < 1 := by rwa [abs_div, abs_of_pos hc, div_lt_one hc]
  obtain ⟨h4, h5⟩ := abs_lt.1 h3
  rw [height, Real.arctan_tan (by nlinarith) (by nlinarith)]
  have := hc.ne'
  field_simp

/-- The radius of the circle of the sphere of radius `2` at the height `x`. -/
def radius (x : ℝ) : ℝ := √(4 - x ^ 2)

/-- The open zone of the sphere of radius `2` between the heights `-c` and `c`, in coordinates. -/
def zone (c : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[height c q.2, radius (height c q.2) * Real.cos (2 * Real.pi * q.1),
    radius (height c q.2) * Real.sin (2 * Real.pi * q.1)]

/-- The heights of the zone are those of circles of the sphere. -/
theorem four_sub_sq_pos {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) (s : ℝ) : 0 < 4 - height c s ^ 2 := by
  have h := abs_height_lt hc s
  rw [← sq_abs]
  nlinarith [abs_nonneg (height c s)]

/-- The zone lies on the sphere of radius `2`. -/
theorem norm_zone {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) (q : ℝ × ℝ) : ‖zone c q‖ ^ 2 = 4 := by
  have h := four_sub_sq_pos hc hc2 q.2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h1 : radius (height c q.2) ^ 2 = 4 - height c q.2 ^ 2 := Real.sq_sqrt h.le
  have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * q.1)
  simp only [zone, PiLp.toLp_apply, Matrix.cons_val]
  rw [mul_pow, mul_pow, h1]
  linear_combination (4 - height c q.2 ^ 2) * h2

/-- The coordinates of the zone are smooth. -/
theorem contDiff_zone {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) : ContDiff ℝ ∞ (zone c) := by
  have hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => height c q.2 := (contDiff_height c).comp contDiff_snd
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => radius (height c q.2) :=
    (contDiff_const.sub (hh.pow 2)).sqrt fun q => (four_sub_sq_pos hc hc2 q.2).ne'
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * Real.pi * q.1 := contDiff_const.mul contDiff_fst
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hh
  · exact hr.mul (Real.contDiff_cos.comp hx)
  · exact hr.mul (Real.contDiff_sin.comp hx)

/-- The circles of the zone are not degenerate. -/
theorem radius_height_pos {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) (s : ℝ) : 0 < radius (height c s) :=
  Real.sqrt_pos.2 (four_sub_sq_pos hc hc2 s)

/-- A point of the zone has one height, and its angle is determined up to full turns. -/
theorem zone_injective_mod {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) {p q : ℝ × ℝ}
    (h : zone c p = zone c q) : p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := by
  have h0 : height c p.2 = height c q.2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h2 := (strictMono_height hc).injective h0
  refine ⟨h2, ?_⟩
  have hr := radius_height_pos hc hc2 q.2
  have hcos : radius (height c p.2) * Real.cos (2 * Real.pi * p.1) =
      radius (height c q.2) * Real.cos (2 * Real.pi * q.1) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have hsin : radius (height c p.2) * Real.sin (2 * Real.pi * p.1) =
      radius (height c q.2) * Real.sin (2 * Real.pi * q.1) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  rw [h0] at hcos hsin
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' hcos) (mul_left_cancel₀ hr.ne' hsin))
  refine ⟨-k, ?_⟩
  have hk' : 2 * Real.pi * q.1 = 2 * Real.pi * (p.1 - k) := by linarith
  have := mul_left_cancel₀ Real.two_pi_pos.ne' hk'
  push_cast
  linarith

/-- The coordinates of the zone are an immersion. -/
theorem injective_fderiv_zone {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) (q : ℝ × ℝ) :
    Injective (fderiv ℝ (zone c) q) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have hd : HasDerivAt (fun t : ℝ => zone c (q + t • w)) 0 0 := by
    have h1 : HasFDerivAt (zone c) (fderiv ℝ (zone c) q) (q + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_zone hc hc2).differentiable (by simp) q).hasFDerivAt
    have h2 := h1.comp_hasDerivAt 0 hline
    rwa [hw] at h2
  have hcoord (i : Fin 3) : HasDerivAt (fun t : ℝ => zone c (q + t • w) i) 0 0 := by
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hd
    rwa [map_zero] at h2
  have hw2 : w.2 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => q.2 + t * w.2) w.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2).const_add q.2
    have h2 := ((Real.hasDerivAt_arctan (q.2 + 0 * w.2)).const_mul (2 * c / Real.pi)).comp 0 h1
    have h3 := h2.unique (hcoord 0)
    have h4 : 2 * c / Real.pi * (1 / (1 + (q.2 + 0 * w.2) ^ 2)) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h3).resolve_left h4
  have hr := radius_height_pos hc hc2 q.2
  have hpi := Real.pi_pos
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (q.1 + t * w.1)) (2 * Real.pi * w.1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add q.1).const_mul (2 * Real.pi)
  have hcos := (h1.cos.const_mul (radius (height c q.2))).unique (by
    simpa [zone, hw2] using hcoord 1)
  have hsin := (h1.sin.const_mul (radius (height c q.2))).unique (by
    simpa [zone, hw2] using hcoord 2)
  have h2 := (mul_eq_zero.1 hcos).resolve_left hr.ne'
  have h3 := (mul_eq_zero.1 hsin).resolve_left hr.ne'
  have h4 := Real.sin_sq_add_cos_sq (2 * Real.pi * (q.1 + 0 * w.1))
  have h5 : 2 * Real.pi * w.1 = 0 := by
    linear_combination -(2 * Real.pi * w.1) * h4 -
      Real.sin (2 * Real.pi * (q.1 + 0 * w.1)) * h2 + Real.cos (2 * Real.pi * (q.1 + 0 * w.1)) * h3
  exact Prod.ext ((mul_eq_zero.1 h5).resolve_left (by positivity)) hw2

/-- A point of the sphere of radius `2` at a height between `-c` and `c` lies in the zone. -/
theorem exists_zone_eq {c : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ^ 2 = 4) {s : ℝ}
    (hs : height c s = v 0) : ∃ x, zone c (x, s) = v := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hv
  set z : ℂ := ⟨v 1, v 2⟩
  have hz : ‖z‖ = radius (v 0) := by
    rw [radius, Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    linarith
  have hx : 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg := mul_div_cancel₀ _ Real.two_pi_pos.ne'
  refine ⟨z.arg / (2 * Real.pi), ?_⟩
  ext i
  fin_cases i
  · exact hs
  · change radius (height c s) * Real.cos (2 * Real.pi * (z.arg / (2 * Real.pi))) = v 1
    rw [hx, hs, ← hz, Complex.norm_mul_cos_arg]
  · change radius (height c s) * Real.sin (2 * Real.pi * (z.arg / (2 * Real.pi))) = v 2
    rw [hx, hs, ← hz, Complex.norm_mul_sin_arg]

/-- Twisting the sphere of radius `2` about its axis moves the points of the zone along their
circles. -/
theorem axisTwist_zone (θ : ℝ → ℝ) (c : ℝ) (q : ℝ × ℝ) :
    axisTwist θ (zone c q) = zone c (q.1 + θ (height c q.2) / (2 * Real.pi), q.2) := by
  have hx : 2 * Real.pi * (q.1 + θ (height c q.2) / (2 * Real.pi)) =
      2 * Real.pi * q.1 + θ (height c q.2) := by
    rw [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  rw [axisTwist_apply]
  ext i
  fin_cases i
  · rfl
  · simp [zone, hx, Real.cos_add]
    ring
  · simp [zone, hx, Real.sin_add]
    ring

/-! ### The band of a twist arm -/

variable {U D C : Set (EuclideanSpace ℝ (Fin 3))}
  {χ χ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {δ a r c : ℝ}

/-- The zone lies in the slab of the ball. -/
theorem zone_mem_twistBall (hc : 0 < c) (hc2 : c ≤ 2) (hcδ : c ≤ δ) (hr : 4 < r) (q : ℝ × ℝ) :
    zone c q ∈ twistBall δ r :=
  ⟨(abs_height_lt hc q.2).trans_le hcδ, (norm_zone hc hc2 q).trans_lt hr⟩

variable (h : IsTwistArm U D C χ χ' δ a r) {g : ℕ} (hS : ∀ q ∈ D, q ∈ standard g ↔ ‖χ q‖ ^ 2 = 4)
  (hc : 0 < c) (hc2 : c ≤ 2) (hcδ : c ≤ δ) (hr : 4 < r)

/-- The zone, seen in the standard surface through the chart of the arm. -/
def armBand (q : ℝ × ℝ) : standard g :=
  ⟨χ' (zone c q), (hS _ (h.mapsTo_symm (zone_mem_twistBall hc hc2 hcδ hr q))).2 (by
    rw [h.rightInvOn (zone_mem_twistBall hc hc2 hcδ hr q), norm_zone hc hc2])⟩

/-- In the chart of the arm the band is the zone. -/
theorem apply_armBand (q : ℝ × ℝ) : χ (armBand h hS hc hc2 hcδ hr q) = zone c q :=
  h.rightInvOn (zone_mem_twistBall hc hc2 hcδ hr q)

/-- The band lies in the arm. -/
theorem armBand_mem (q : ℝ × ℝ) :
    (armBand h hS hc hc2 hcδ hr q : EuclideanSpace ℝ (Fin 3)) ∈ D :=
  h.mapsTo_symm (zone_mem_twistBall hc hc2 hcδ hr q)

/-- The zone is an annular band in the standard surface. -/
theorem isAnnularBand_armBand :
    Canon.IsAnnularBand (𝓡 2) (armBand h hS hc hc2 hcδ hr) := by
  have hmem := zone_mem_twistBall hc hc2 hcδ hr
  have hval : ContDiff ℝ ∞ (Subtype.val ∘ armBand h hS hc hc2 hcδ hr) :=
    contDiff_iff_contDiffAt.2 fun q => ((h.contDiffOn_symm.contDiffAt
      ((isOpen_twistBall δ r).mem_nhds (hmem q))).comp q (contDiff_zone hc hc2).contDiffAt)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (armBand h hS hc hc2 hcδ hr) :=
    contMDiff_standard_of_comp_val g hval.contMDiff
  refine ⟨hsm, fun x s => Subtype.ext (congrArg χ' ?_), fun p q hpq => ?_, fun q => ?_⟩
  · simp [zone, mul_add]
  · exact zone_injective_mod hc hc2 ((apply_armBand h hS hc hc2 hcδ hr p).symm.trans
      ((congrArg (fun x : standard g => χ x) hpq).trans (apply_armBand h hS hc hc2 hcδ hr q)))
  · have hχ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) χ
        (armBand h hS hc hc2 hcδ hr q) :=
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (armBand_mem h hS hc hc2 hcδ hr q))
        ).differentiableAt (by simp)).mdifferentiableAt
    have hz : zone c = χ ∘ Subtype.val ∘ armBand h hS hc hc2 hcδ hr :=
      funext fun q => (apply_armBand h hS hc hc2 hcδ hr q).symm
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (zone c) q) := by
      rw [mfderiv_eq_fderiv]
      exact injective_fderiv_zone hc hc2 q
    rw [hz, mfderiv_comp q hχ (hval.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_comp q ((contMDiff_standard_val g).mdifferentiableAt (by simp))
        (hsm.mdifferentiableAt (by simp))] at hinj
    have hinj' : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (armBand h hS hc hc2 hcδ hr) q) :=
      Injective.of_comp (Injective.of_comp hinj)
    let A : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (armBand h hS hc hc2 hcδ hr) q).toLinearMap
    exact ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A)
      (by simp)).1 hinj'⟩

open Published2.DehnTwist (AnnularBand Profile)
open Published2.Links.DehnTwist (closedBand closedBand_apply)

/-- The height is an odd function. -/
theorem height_neg (c s : ℝ) : height c (-s) = -height c s := by
  rw [height, height, Real.arctan_neg, mul_neg]

/-- The angle of the model twist does not decrease. -/
theorem monotone_twistAngle (ha : 0 < a) : Monotone (twistAngle a) := fun x y hxy =>
  mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by gcongr)) Real.two_pi_pos.le

/-- The parameters of positive height are positive. -/
theorem pos_of_lt_height (ha : 0 < a) (hc : 0 < c) {s : ℝ} (hs : a < height c s) : 0 < s :=
  (strictMono_height hc).lt_iff_lt.1 (by
    rw [show height c 0 = 0 by rw [height, Real.arctan_zero, mul_zero]]
    exact ha.trans hs)

/-- The angle function of the twist of an arm, on the part of the zone between the parameters `-s`
and `s`. -/
def armProfile (ha : 0 < a) (hc : 0 < c) {s : ℝ} (hs : a < height c s) : Profile where
  toFun t := twistAngle a (height c (-s + t * (s - -s))) / (2 * Real.pi)
  contDiff := ((contDiff_twistAngle a).comp ((contDiff_height c).comp
    (contDiff_const.add (contDiff_id.mul contDiff_const)))).div_const _
  monotone x y hxy := by
    have hs0 := pos_of_lt_height ha hc hs
    refine div_le_div_of_nonneg_right (monotone_twistAngle ha
      ((strictMono_height hc).monotone ?_)) Real.two_pi_pos.le
    nlinarith
  eq_zero := by
    have hs0 := pos_of_lt_height ha hc hs
    obtain ⟨s₀, h₀⟩ := exists_height_eq (c := c) (x := a) (by
      rw [abs_of_pos ha]
      exact hs.trans ((le_abs_self _).trans_lt (abs_height_lt hc s)))
    have h1 : s₀ < s := (strictMono_height hc).lt_iff_lt.1 (h₀ ▸ hs)
    refine ⟨(s - s₀) / (2 * s), div_pos (sub_pos.2 h1) (by positivity), fun t ht => ?_⟩
    rw [le_div_iff₀ (by positivity)] at ht
    rw [twistAngle_of_le ha, zero_div]
    rw [← h₀, ← height_neg]
    exact (strictMono_height hc).monotone (by linarith)
  eq_one := by
    have hs0 := pos_of_lt_height ha hc hs
    obtain ⟨s₀, h₀⟩ := exists_height_eq (c := c) (x := a) (by
      rw [abs_of_pos ha]
      exact hs.trans ((le_abs_self _).trans_lt (abs_height_lt hc s)))
    have h1 : s₀ < s := (strictMono_height hc).lt_iff_lt.1 (h₀ ▸ hs)
    refine ⟨(s + s₀) / (2 * s), by rw [div_lt_one (by positivity)]; linarith, fun t ht => ?_⟩
    rw [div_le_iff₀ (by positivity)] at ht
    rw [twistAngle_of_ge ha, div_self Real.two_pi_pos.ne']
    rw [← h₀]
    exact (strictMono_height hc).monotone (by linarith)

/-- **The twist of an arm is the official Dehn twist along the closed part of its band.** -/
theorem surface_eq_twist (hSU : standard g ⊆ U) {s : ℝ} (hs : a < height c s) :
    h.surface hS hSU =
      (closedBand (isAnnularBand_armBand h hS hc hc2 hcδ hr)
        (neg_lt_self (pos_of_lt_height h.pos hc hs))).twist (armProfile h.pos hc hs) 1 := by
  have he := isAnnularBand_armBand h hS hc hc2 hcδ hr
  have hs0 := pos_of_lt_height h.pos hc hs
  refine AnnularBand.eq_twist (fun p => ?_) fun x hx => Subtype.ext ?_
  · obtain ⟨u, hu⟩ := Circle.exp_surjective p.1
    have hp : p = (Circle.exp (2 * Real.pi * (u / (2 * Real.pi))), p.2) := Prod.ext
      (by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hu]) rfl
    set x := u / (2 * Real.pi)
    have h1 : (armProfile h.pos hc hs).annulusTwist 1 (Circle.exp (2 * Real.pi * x), p.2) =
        (Circle.exp (2 * Real.pi * (x + armProfile h.pos hc hs p.2)), p.2) := by
      refine Prod.ext ?_ rfl
      change Circle.exp (2 * Real.pi * x) *
        Circle.exp (2 * Real.pi * armProfile h.pos hc hs p.2) ^ (1 : ℤ) = _
      rw [zpow_one, ← Circle.exp_add, mul_add]
    rw [hp, h1, closedBand_apply, closedBand_apply]
    refine Subtype.ext ?_
    rw [h.surface_val hS hSU, armTwist, conjOn_of_mem (armBand_mem h hS hc hc2 hcδ hr _),
      apply_armBand h hS hc hc2 hcδ hr, axisTwist_zone]
    rfl
  · refine conjOn_eq_self h.leftInvOn fun hD => ?_
    by_contra hne
    have h1 : |χ x 0| < a := not_le.1 fun h1 => hne (axisTwist_twistAngle_of_le h.pos h1)
    obtain ⟨t, ht⟩ := exists_height_eq
      (h1.trans (hs.trans ((le_abs_self _).trans_lt (abs_height_lt hc s))))
    obtain ⟨u, hu⟩ := exists_zone_eq ((hS _ hD).1 x.2) ht
    obtain ⟨h2, h3⟩ := abs_lt.1 (ht ▸ h1)
    have h4 : t < s := (strictMono_height hc).lt_iff_lt.1 (h3.trans hs)
    have h5 : -s < t := (strictMono_height hc).lt_iff_lt.1 (by rw [height_neg]; linarith)
    refine hx ⟨(Circle.exp (2 * Real.pi * u), ⟨(t + s) / (2 * s), div_nonneg (by linarith)
      (by linarith), by rw [div_le_one (by positivity)]; linarith⟩), ?_⟩
    rw [closedBand_apply]
    refine Subtype.ext ?_
    change χ' (zone c (u, -s + (t + s) / (2 * s) * (s - -s))) = x
    rw [show -s + (t + s) / (2 * s) * (s - -s) = t by field_simp; ring, hu, h.leftInvOn hD]

/-- The core of the band is the curve of the surface in the middle plane of the arm. -/
theorem range_core {s : ℝ} (hs : -s < s) :
    range (closedBand (isAnnularBand_armBand h hS hc hc2 hcδ hr) hs).core =
      {x : standard g | (x : EuclideanSpace ℝ (Fin 3)) ∈ D ∧ χ x 0 = 0} := by
  have hcore (x : ℝ) : (closedBand (isAnnularBand_armBand h hS hc hc2 hcδ hr) hs).core
      (Circle.exp (2 * Real.pi * x)) = armBand h hS hc hc2 hcδ hr (x, 0) := by
    rw [AnnularBand.core, closedBand_apply]
    exact congrArg _ (Prod.ext rfl (by ring))
  have h0 : height c 0 = 0 := by rw [height, Real.arctan_zero, mul_zero]
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    rw [← mul_div_cancel₀ u Real.two_pi_pos.ne', hcore]
    exact ⟨armBand_mem h hS hc hc2 hcδ hr _,
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
        (apply_armBand h hS hc hc2 hcδ hr _)).trans h0⟩
  · obtain ⟨u, hu⟩ := exists_zone_eq ((hS _ hx.1).1 x.2) (h0.trans hx.2.symm)
    refine ⟨Circle.exp (2 * Real.pi * u), (hcore u).trans (Subtype.ext ?_)⟩
    change χ' (zone c (u, 0)) = x
    rw [hu, h.leftInvOn hx.1]

include h hS in
/-- **The twist of an arm is a Dehn twist.**  If the chart of the arm contains the zone of the
sphere of radius `2` in which the model twist turns, the twist of the arm is, on the standard
surface, the official Dehn twist by one turn along an annular band.  The core of the band is the
curve in which the surface meets the middle plane of the arm. -/
theorem exists_surface_eq_twist (hSU : standard g ⊆ U) (ha : a < 2) (hr : 4 < r) :
    ∃ (b : AnnularBand (𝓡 2) (standard g)) (f : Profile), h.surface hS hSU = b.twist f 1 ∧
      range b.core = {x : standard g | (x : EuclideanSpace ℝ (Fin 3)) ∈ D ∧ χ x 0 = 0} := by
  have haδ : a < δ := by
    obtain ⟨q, hq, hqC⟩ := h.exists_notMem
    exact (h.le_abs q hq hqC).trans_lt (h.mapsTo hq).1
  have hac : a < min δ 2 := lt_min haδ ha
  have hc : 0 < min δ 2 := h.pos.trans hac
  obtain ⟨s, hs⟩ := exists_height_eq (c := min δ 2) (x := (a + min δ 2) / 2) (by
    rw [abs_of_pos (by linarith [h.pos])]; linarith)
  have hs' : a < height (min δ 2) s := by rw [hs]; linarith
  exact ⟨_, _, surface_eq_twist h hS hc (min_le_right _ _) (min_le_left _ _) hr hSU hs',
    range_core h hS hc (min_le_right _ _) (min_le_left _ _) hr _⟩

open Surface.StandardModel in
/-- **The Dehn twist along the neck curve** is the official Dehn twist by one turn along a band
whose core is the neck curve. -/
theorem exists_neckDehnTwist_eq {ε : ℝ} (hg : 2 ≤ g) (hε : 0 < ε) :
    ∃ (b : AnnularBand (𝓡 2) (standard g)) (f : Profile),
      neckDehnTwist hg hε = b.twistDiffeo (standardOrientation g) (disjoint_empty _) f 1 ∧
        range b.core = {x : standard g | (x : EuclideanSpace ℝ (Fin 3)) 0 = neckCentre g} := by
  have hg' : (0 : ℝ) < g := Nat.cast_pos.2 (by omega)
  obtain ⟨b, f, hb, hcore⟩ := exists_surface_eq_twist (isTwistArm_neck hg hε)
    (fun _ hq => mem_standard_iff_norm_plusChart hg (Or.inl (neckCore_subset_neckSlab hg ε hq)))
    (standard_subset_handleSet hg hε) (by
      have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
      rw [div_lt_iff₀ (by positivity)]
      linarith) (by linarith)
  refine ⟨b, f, Subtype.ext hb, hcore.trans (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)⟩
  · have h1 := plusChart_apply_zero_of_mem_neckSlab hg (neckCore_subset_neckSlab hg ε hx.1)
    exact sub_eq_zero.1 (h1.symm.trans hx.2)
  · have h0 : |(x : EuclideanSpace ℝ (Fin 3)) 0 - neckCentre g| = 0 := by
      rw [show (x : EuclideanSpace ℝ (Fin 3)) 0 = neckCentre g from hx, sub_self, abs_zero]
    have hslab : (x : EuclideanSpace ℝ (Fin 3)) ∈ neckSlab g := by
      change |(x : EuclideanSpace ℝ (Fin 3)) 0 - neckCentre g| < 1 / (3 * (g : ℝ))
      rw [h0]
      positivity
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change |(x : EuclideanSpace ℝ (Fin 3)) 0 - neckCentre g| < 1 / (4 * (g : ℝ))
      rw [h0]
      positivity
    · rw [(mem_standard_iff_norm_plusChart hg (Or.inl hslab)).1 x.2]
      linarith
    · rw [plusChart_apply_zero_of_mem_neckSlab hg hslab]
      exact abs_eq_zero.1 h0

end Published2.Links.TwistArm
