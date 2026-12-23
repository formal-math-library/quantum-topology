/-
The cusp at infinity of the sphere with three punctures.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.Hyperbolic.PleatedExamples
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The cusp at infinity of the sphere with three punctures

The sphere with three punctures is the quotient of the upper half-plane by the level two group.
The points of height greater than `1` are moved among themselves only by the translations by even
integers, so the points of height at least `2` cover a punctured closed disc that is closed in the
sphere.

* `Hyperbolic.Pleated.smul_eq_translate_of_one_lt_im`: two points of height greater than `1` in
  one orbit differ by an even integer.
* `Hyperbolic.Pleated.cuspDisc`, `isClosedEmbedding_cuspDisc`: the punctured disc at infinity.
* `Hyperbolic.Pleated.cuspSubgroup`: the subgroup of the fundamental group that it carries;
  `sphereHolonomy_of_mem_cuspSubgroup`, `exists_mem_cuspSubgroup`: its holonomy consists of
  translations by even integers, and contains the translation by `2`.
* `Hyperbolic.Pleated.sphereFlip`, `cuspZeroSubgroup`: the symmetry `z ↦ -1 / z` carries the
  disc at infinity to a punctured disc at the cusp `0`, whose holonomy fixes `0`.
-/

namespace Hyperbolic

namespace Pleated

open Matrix UpperHalfPlane Surface Topology FundamentalGroup

open scoped MatrixGroups Real

open FareySet.Modular (sanov mem_sanov translation translation_mem)

noncomputable section

/-! ### Points of height greater than one -/

/-- A matrix of the level two group that keeps the height of a point of height greater than `1`
above `1` is a translation by an even integer. -/
theorem eq_translate_of_one_lt_im {γ : SL(2, ℤ)} (hγ : γ ∈ sanov) {z : ℍ} (hz : 1 < z.im)
    (hγz : 1 < (γ • z).im) :
    γ 1 0 = 0 ∧ γ 0 0 = 1 ∧ γ 1 1 = 1 ∧ ∃ n : ℤ, γ 0 1 = 2 * n := by
  obtain ⟨ha, hb, -, hd⟩ := mem_sanov.1 hγ
  have hc : γ 1 0 = 0 := by
    by_contra hc
    have hc1 : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ γ 1 0 ^ 2 := by
        have := Int.one_le_abs hc
        nlinarith [sq_abs (γ 1 0)]
      exact_mod_cast h1
    rw [im_smul, lt_div_iff₀ (denom_pos γ z), one_mul] at hγz
    nlinarith [sq_nonneg ((γ 1 0 : ℝ) * z.re + γ 1 1), mul_pos (sub_pos.2 hz) z.im_pos,
      mul_le_mul_of_nonneg_right hc1 (sq_nonneg z.im)]
  have hdet := det_entries γ
  rw [hc, mul_zero, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h
  · refine ⟨hc, h, ?_, hb⟩
    rw [h, one_mul] at hdet
    exact hdet
  · exfalso
    rw [h] at ha
    omega

/-- Two points of height greater than `1` in one orbit of the level two group differ by an even
integer. -/
theorem smul_eq_translate_of_one_lt_im {γ : SL(2, ℤ)} (hγ : γ ∈ sanov) {z : ℍ} (hz : 1 < z.im)
    (hγz : 1 < (γ • z).im) : ∃ n : ℤ, (γ • z).re = z.re + 2 * n ∧ (γ • z).im = z.im := by
  obtain ⟨hc, ha, hd, n, hn⟩ := eq_translate_of_one_lt_im hγ hz hγz
  refine ⟨n, ?_, ?_⟩
  · rw [re_smul, hc, ha, hd, hn]
    push_cast
    ring
  · rw [im_smul, hc, hd]
    push_cast
    ring

/-- Translating a point by an even integer does not change its image in the sphere. -/
theorem sphereProj_eq_of_translate {z w : ℍ} (n : ℤ) (hre : w.re = z.re + 2 * n)
    (him : w.im = z.im) : sphereProj w = sphereProj z := by
  refine sphereProj_eq_iff.2 ⟨⟨translation, translation_mem⟩ ^ n, ?_⟩
  have h : ((⟨translation, translation_mem⟩ : sanov) ^ n : sanov) • z =
      (translation ^ n : SL(2, ℤ)) • z := rfl
  obtain ⟨h1, h2⟩ := translation_zpow_smul n z
  rw [h]
  exact UpperHalfPlane.ext (Complex.ext (h1.trans hre.symm) (h2.trans him.symm))

/-! ### The punctured disc at infinity -/

/-- The point of the upper half-plane over a non-zero complex number of modulus at most `1`: its
abscissa is the argument divided by `π`, its height is `2` minus the logarithm of the modulus
divided by `π`, cut off at `1`. -/
def cuspPoint (w : ℂ) : ℍ :=
  ⟨⟨w.arg / π, max (2 - Real.log ‖w‖ / π) 1⟩, lt_of_lt_of_le one_pos (le_max_right _ _)⟩

/-- The coordinate `exp (πi (z - 2i))` on the upper half-plane. -/
def cuspCoord (z : ℍ) : ℂ := Complex.exp (π * Complex.I * ((z : ℂ) - 2 * Complex.I))

/-- The modulus of the coordinate of a point. -/
theorem norm_cuspCoord (z : ℍ) : ‖cuspCoord z‖ = Real.exp (π * (2 - z.im)) := by
  rw [cuspCoord, Complex.norm_exp]
  congr 1
  simp
  ring

/-- The height of a point over a point of the punctured closed disc. -/
theorem im_cuspPoint {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (cuspPoint w).im = 2 - Real.log ‖w‖ / π ∧ 2 ≤ (cuspPoint w).im := by
  have h : Real.log ‖w‖ / π ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_nonneg w) hw) Real.pi_pos.le
  have h1 : (cuspPoint w).im = 2 - Real.log ‖w‖ / π :=
    max_eq_left (by linarith)
  exact ⟨h1, by linarith⟩

/-- The point over `w` has the coordinate `w`. -/
theorem cuspCoord_cuspPoint {w : ℂ} (h0 : w ≠ 0) (hw : ‖w‖ ≤ 1) :
    cuspCoord (cuspPoint w) = w := by
  have hre : (cuspPoint w).re = w.arg / π := rfl
  have e : (π : ℂ) * Complex.I * ((cuspPoint w : ℂ) - 2 * Complex.I) = Complex.log w := by
    apply Complex.ext
    · simp only [Complex.log_re]
      simp [(im_cuspPoint hw).1]
      field_simp
    · simp only [Complex.log_im]
      simp [hre]
      field_simp
  rw [cuspCoord, e, Complex.exp_log h0]

/-- A point of height greater than `1` and the point over its coordinate have the same image in
the sphere. -/
theorem sphereProj_cuspPoint_cuspCoord {z : ℍ} (hz : 1 < z.im) :
    sphereProj (cuspPoint (cuspCoord z)) = sphereProj z := by
  have him : (cuspPoint (cuspCoord z)).im = z.im := by
    show max (2 - Real.log ‖cuspCoord z‖ / π) 1 = z.im
    rw [norm_cuspCoord, Real.log_exp, mul_div_cancel_left₀ _ Real.pi_pos.ne', sub_sub_cancel,
      max_eq_left hz.le]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Complex.arg_exp (π * Complex.I * ((z : ℂ) - 2 * Complex.I)) ▸
      (Real.Angle.coe_toReal (((π * Complex.I * ((z : ℂ) - 2 * Complex.I)).im : ℝ) : Real.Angle)) :
      ((cuspCoord z).arg : Real.Angle) =
        (((π * Complex.I * ((z : ℂ) - 2 * Complex.I)).im : ℝ) : Real.Angle))
  refine sphereProj_eq_of_translate k ?_ him
  show (cuspCoord z).arg / π = z.re + 2 * k
  have h1 : ((π * Complex.I * ((z : ℂ) - 2 * Complex.I)).im : ℝ) = π * z.re := by simp
  rw [h1] at hk
  rw [show (cuspCoord z).arg = π * z.re + 2 * π * k by rw [cuspCoord]; linarith]
  field_simp

/-- The punctured closed disc at the cusp at infinity of the sphere with three punctures. -/
def cuspDisc (w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0})) : IdealRealization sphereSide :=
  sphereProj (cuspPoint w)

/-- A point of the punctured closed disc is not zero and has modulus at most `1`. -/
theorem cuspDisc_dom (w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0})) :
    (w : ℂ) ≠ 0 ∧ ‖(w : ℂ)‖ ≤ 1 :=
  ⟨w.2.2, by simpa using w.2.1⟩

/-- The punctured disc at infinity is continuous. -/
theorem continuous_cuspDisc : Continuous cuspDisc := by
  have hlog : ∀ w : ℂ, w ≠ 0 → ContinuousAt (fun u : ℂ => max (2 - Real.log ‖u‖ / π) 1) w :=
    fun w hw => (continuousAt_const.sub
      ((continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hw)).div_const _)).max
        continuousAt_const
  refine continuous_iff_continuousAt.2 fun w => ?_
  obtain ⟨h0, -⟩ := cuspDisc_dom w
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane h0 with h | h
  · suffices hcp : ContinuousAt cuspPoint (w : ℂ) from
      (sphereProj.continuous.continuousAt.comp hcp).comp continuous_subtype_val.continuousAt
    rw [isEmbedding_coe.continuousAt_iff]
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      (((Complex.continuousAt_arg h).div_const _).prodMk (hlog _ h0))
  · let g : ℂ → ℍ := fun u =>
      ⟨⟨(Complex.arg (-u) + π) / π, max (2 - Real.log ‖u‖ / π) 1⟩,
        lt_of_lt_of_le one_pos (le_max_right _ _)⟩
    have hg : ContinuousAt g (w : ℂ) := by
      rw [isEmbedding_coe.continuousAt_iff]
      exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
        (((((Complex.continuousAt_arg h).comp continuous_neg.continuousAt).add
          continuousAt_const).div_const _).prodMk (hlog _ h0))
    have e : cuspDisc =
        fun u : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) => sphereProj (g u) := by
      funext u
      obtain ⟨hu0, -⟩ := cuspDisc_dom u
      have ha : ((Complex.arg (-(u : ℂ)) + π : ℝ) : Real.Angle) = (Complex.arg u : Real.Angle) := by
        rw [Real.Angle.coe_add, Complex.arg_neg_coe_angle hu0, add_assoc,
          Real.Angle.coe_pi_add_coe_pi, add_zero]
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
      refine (sphereProj_eq_of_translate (z := cuspPoint (u : ℂ)) (w := g u) k ?_ rfl).symm
      show (Complex.arg (-(u : ℂ)) + π) / π = Complex.arg u / π + 2 * k
      rw [show Complex.arg (-(u : ℂ)) + π = Complex.arg u + 2 * π * k by linarith]
      field_simp
    rw [e]
    exact (sphereProj.continuous.continuousAt.comp hg).comp continuous_subtype_val.continuousAt

/-- A point of height at least `2` has coordinate in the punctured closed disc. -/
theorem cuspCoord_mem {z : ℍ} (hz : 2 ≤ z.im) :
    cuspCoord z ∈ Metric.closedBall (0 : ℂ) 1 \ {0} :=
  ⟨by
    rw [mem_closedBall_zero_iff, norm_cuspCoord, Real.exp_le_one_iff]
    nlinarith [Real.pi_pos], Complex.exp_ne_zero _⟩

/-- The image of the punctured disc at infinity is the image of the points of height at least
`2`. -/
theorem range_cuspDisc : Set.range cuspDisc = sphereProj '' {z | 2 ≤ z.im} := by
  ext s
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, (im_cuspPoint (cuspDisc_dom w).2).2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hz' : 1 < z.im := lt_of_lt_of_le one_lt_two hz
    exact ⟨⟨cuspCoord z, cuspCoord_mem hz⟩, sphereProj_cuspPoint_cuspCoord hz'⟩

/-- Points of height greater than `1` with the same image have the same coordinate. -/
theorem cuspCoord_eq_of_sphereProj_eq {z z' : ℍ} (hz : 1 < z.im) (hz' : 1 < z'.im)
    (h : sphereProj z = sphereProj z') : cuspCoord z = cuspCoord z' := by
  obtain ⟨γ, rfl⟩ := sphereProj_eq_iff.1 h
  obtain ⟨n, hre, him⟩ := smul_eq_translate_of_one_lt_im γ.2 hz' hz
  have e : ((γ • z' : ℍ) : ℂ) = (z' : ℂ) + 2 * n :=
    Complex.ext (hre.trans (by simp)) (him.trans (by simp))
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  rw [e]
  ring

/-- The punctured disc at infinity is a closed embedding. -/
theorem isClosedEmbedding_cuspDisc : IsClosedEmbedding cuspDisc := by
  have hcoord : ∀ w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}), ∀ z : ℍ, 1 < z.im →
      cuspDisc w = sphereProj z → cuspCoord z = (w : ℂ) := fun w z hz h => by
    obtain ⟨h0, h1⟩ := cuspDisc_dom w
    rw [← cuspCoord_eq_of_sphereProj_eq (lt_of_lt_of_le one_lt_two (im_cuspPoint h1).2) hz h,
      cuspCoord_cuspPoint h0 h1]
  have hinj : Function.Injective cuspDisc := fun w w' h => Subtype.ext <|
    (hcoord w _ (lt_of_lt_of_le one_lt_two (im_cuspPoint (cuspDisc_dom w').2).2) h).symm.trans
      (cuspCoord_cuspPoint (cuspDisc_dom w').1 (cuspDisc_dom w').2)
  have hopen : IsOpenMap sphereProj := isCoveringMap_sphereProj.isOpenMap
  have hcont : Continuous cuspCoord :=
    Complex.continuous_exp.comp
      (continuous_const.mul (isEmbedding_coe.continuous.sub continuous_const))
  have hemb : IsEmbedding cuspDisc := by
    have h1 : IsOpenEmbedding (Set.rangeFactorization cuspDisc) := by
      refine .of_continuous_injective_isOpenMap continuous_cuspDisc.rangeFactorization
        (fun w w' h => hinj (congrArg Subtype.val h)) fun O hO => ?_
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      refine isOpen_induced_iff.2 ⟨sphereProj '' ({z | 1 < z.im} ∩ cuspCoord ⁻¹' O'),
        hopen _ ((isOpen_lt continuous_const continuous_im).inter (hO'.preimage hcont)), ?_⟩
      ext ⟨_, w, rfl⟩
      constructor
      · rintro ⟨z, ⟨hz, hzO⟩, h⟩
        refine ⟨w, ?_, rfl⟩
        show (w : ℂ) ∈ O'
        rw [← hcoord w z hz h.symm]
        exact hzO
      · rintro ⟨w', hw', h⟩
        obtain rfl : w' = w := hinj (congrArg Subtype.val h)
        obtain ⟨h0, h1⟩ := cuspDisc_dom w'
        exact ⟨cuspPoint w', ⟨lt_of_lt_of_le one_lt_two (im_cuspPoint h1).2,
          by rw [Set.mem_preimage, cuspCoord_cuspPoint h0 h1]; exact hw'⟩, rfl⟩
    exact IsEmbedding.subtypeVal.comp h1.isEmbedding
  refine ⟨hemb, ?_⟩
  rw [range_cuspDisc]
  refine isQuotientCoveringMap_sphereProjFun.toIsQuotientMap.isClosed_preimage.1
    (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_))
  have hsmall : ∀ γ : sanov, ((γ : SL(2, ℤ)) • z).im < 2 := fun γ => not_le.1 fun h =>
    hz ⟨(γ : SL(2, ℤ)) • z, h, sphereProjFun_smul γ z⟩
  by_cases hbig : ∃ γ : sanov, 1 < ((γ : SL(2, ℤ)) • z).im
  · obtain ⟨γ, hγ⟩ := hbig
    have ho : IsOpen {u : ℍ | 1 < ((γ : sanov) • u).im ∧ ((γ : sanov) • u).im < 2} :=
      (isOpen_lt continuous_const (continuous_im.comp (continuous_const_smul γ))).inter
        (isOpen_lt (continuous_im.comp (continuous_const_smul γ)) continuous_const)
    refine Filter.mem_of_superset (ho.mem_nhds ⟨hγ, hsmall γ⟩) fun u hu hu' => ?_
    obtain ⟨v, hv, hvu⟩ := hu'
    obtain ⟨δ, hδ⟩ := sphereProj_eq_iff.1 hvu
    have h3 : ((δ * γ⁻¹ : sanov) : SL(2, ℤ)) • ((γ : sanov) • u) = v := by
      show (δ * γ⁻¹ : sanov) • ((γ : sanov) • u) = v
      rw [smul_smul, inv_mul_cancel_right, hδ]
    obtain ⟨n, -, him⟩ := smul_eq_translate_of_one_lt_im (δ * γ⁻¹).2 hu.1
      (by rw [h3]; exact lt_of_lt_of_le one_lt_two hv)
    rw [h3] at him
    have : (2 : ℝ) ≤ v.im := hv
    linarith [hu.2]
  · push Not at hbig
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z (Real.log_pos one_lt_two))
      fun u hu hu' => ?_
    obtain ⟨v, hv, hvu⟩ := hu'
    obtain ⟨δ, rfl⟩ := sphereProj_eq_iff.1 hvu
    have hd : dist ((δ : SL(2, ℤ)) • u) ((δ : SL(2, ℤ)) • z) = dist u z :=
      dist_smul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (δ : SL(2, ℤ))) u z
    have h1 := im_le_im_mul_exp_dist ((δ : SL(2, ℤ)) • u) ((δ : SL(2, ℤ)) • z)
    rw [hd] at h1
    have h2 : Real.exp (dist u z) < 2 := by
      rw [← Real.exp_log two_pos]
      exact Real.exp_lt_exp.2 hu
    have h3 : ((δ : SL(2, ℤ)) • z).im ≤ 1 := hbig δ
    have h4 : (2 : ℝ) ≤ ((δ : SL(2, ℤ)) • u).im := hv
    nlinarith [Real.exp_pos (dist u z)]

/-! ### The subgroup of the cusp -/

/-- The point of height `2` on the imaginary axis. -/
def twoI : ℍ := ⟨⟨0, 2⟩, two_pos⟩

/-- The image of the point `2i` lies in the punctured disc at infinity. -/
theorem sphereProj_twoI_mem : sphereProj twoI ∈ Set.range cuspDisc :=
  range_cuspDisc ▸ ⟨twoI, show (2 : ℝ) ≤ twoI.im from le_rfl, rfl⟩

/-- The path in the sphere from the image of `2i` to the base point. -/
def cuspPath : Path (sphereProj twoI) (sphereProj UpperHalfPlane.I) :=
  (PathConnectedSpace.somePath twoI UpperHalfPlane.I).map sphereProj.continuous

/-- The subgroup of the fundamental group carried by the punctured disc at infinity. -/
def cuspSubgroup : Subgroup (FundamentalGroup (IdealRealization sphereSide)
    (sphereProj UpperHalfPlane.I)) :=
  FundamentalGroup.peripheralSubgroupB (Set.range cuspDisc) ⟨_, sphereProj_twoI_mem⟩ cuspPath

/-- A loop of the sphere at the image of `x` that lifts to a path from `x` to `γ • x` has, carried
to the base point along the image of a path `σ` from `x` to `i`, holonomy the inverse of `γ`. -/
theorem sphereHolonomy_conj_path {x : ℍ} (σ : Path x UpperHalfPlane.I) (γ : sanov)
    (p : Path x (γ • x)) (L : Path (sphereProj x) (sphereProj x))
    (hL : ∀ t, sphereProj (p t) = L t) :
    sphereHolonomy (fundamentalGroupMulEquivOfPath (σ.map sphereProj.continuous)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L))) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) ((γ⁻¹ : sanov) : SL(2, ℤ)) := by
  have hend : sphereProj (γ • UpperHalfPlane.I) = sphereProj UpperHalfPlane.I :=
    sphereProjFun_smul γ _
  rw [← sphereHolonomy_fromPath (σ.symm.trans (p.trans (σ.map (continuous_const_smul γ))))
    (Path.refl UpperHalfPlane.I) hend (γ₀ := γ) rfl]
  congr 1
  have e : ((σ.symm.trans (p.trans (σ.map (continuous_const_smul γ)))).map
      sphereProj.continuous).cast rfl hend.symm =
        (σ.map sphereProj.continuous).symm.trans (L.trans (σ.map sphereProj.continuous)) := by
    ext t
    show sphereProj ((σ.symm.trans (p.trans (σ.map (continuous_const_smul γ)))) t) = _
    simp only [Path.trans_apply]
    split_ifs with h h'
    · rfl
    · exact hL _
    · exact sphereProjFun_smul γ _
  show Path.Homotopic.Quotient.mk
    ((σ.map sphereProj.continuous).symm.trans (L.trans (σ.map sphereProj.continuous))) = _
  rw [← e]
  have key : ∀ {y z : IdealRealization sphereSide} (P : Path (sphereProj UpperHalfPlane.I) y)
      (h : y = z), (P.cast rfl h.symm).Homotopic
        ((P.cast rfl rfl).trans ((Path.refl z).symm.cast h rfl)) := by
    rintro y _ P rfl
    exact ⟨(Path.Homotopy.transRefl P).symm⟩
  exact Path.Homotopic.Quotient.eq.2 (key _ hend)

/-- A loop at the image of `2i` in the punctured disc at infinity lifts to a path from `2i` to
`γ • 2i`, for a matrix `γ` whose inverse is a translation by an even integer. -/
theorem exists_lift_of_forall_mem (L : Path (sphereProj twoI) (sphereProj twoI))
    (hL : ∀ t, L t ∈ Set.range cuspDisc) :
    ∃ (γ : sanov) (n : ℤ) (p : Path twoI (γ • twoI)), (∀ t, sphereProj (p t) = L t) ∧
      ((γ⁻¹ : sanov) : SL(2, ℤ)).1 = !![1, 2 * n; 0, 1] := by
  let p := isCoveringMap_sphereProj.liftPath L twoI L.source
  have hp : ∀ t, sphereProj (p t) = L t := fun t =>
    congrFun (isCoveringMap_sphereProj.liftPath_lifts L twoI L.source) t
  have hp0 : p 0 = twoI := isCoveringMap_sphereProj.liftPath_zero L twoI L.source
  have hcases : ∀ t, 2 ≤ (p t).im ∨ (p t).im ≤ 1 := by
    intro t
    refine or_iff_not_imp_right.2 fun h => ?_
    have hmem : sphereProj (p t) ∈ sphereProj '' {z | 2 ≤ z.im} := by
      rw [← range_cuspDisc, hp]
      exact hL t
    obtain ⟨v, hv, hvp⟩ := hmem
    obtain ⟨δ, rfl⟩ := sphereProj_eq_iff.1 hvp
    obtain ⟨n, -, him⟩ := smul_eq_translate_of_one_lt_im δ.2 (not_le.1 h)
      (lt_of_lt_of_le one_lt_two hv)
    have : (2 : ℝ) ≤ ((δ : SL(2, ℤ)) • p t).im := hv
    linarith
  have hp1 : 2 ≤ (p 1).im := by
    refine (hcases 1).resolve_right fun h => ?_
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 (continuous_im.comp p.continuous)
      (show (3 / 2 : ℝ) ∈ Set.Icc (p 1).im (p 0).im by
        rw [hp0]
        exact ⟨by linarith, by show (3 / 2 : ℝ) ≤ 2; norm_num⟩)
    have ht' : (p t).im = 3 / 2 := ht
    rcases hcases t with h' | h' <;> linarith
  obtain ⟨γ, hγ⟩ := sphereProj_eq_iff.1
    ((hp 1).trans L.target : sphereProj (p 1) = sphereProj twoI)
  obtain ⟨hc, ha, hd, n, hn⟩ := eq_translate_of_one_lt_im (γ⁻¹ : sanov).2
    (show 1 < (γ • twoI).im by rw [hγ]; linarith)
    (by show 1 < ((γ⁻¹ : sanov) • γ • twoI).im
        rw [inv_smul_smul]; exact one_lt_two)
  refine ⟨γ, n, ⟨⟨p, p.continuous⟩, hp0, hγ.symm⟩, hp, ?_⟩
  generalize ((γ⁻¹ : sanov) : SL(2, ℤ)) = g at hc ha hd hn ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hc, ha, hd, hn]

/-- The holonomy of an element of the subgroup of the cusp is a translation by an even
integer. -/
theorem sphereHolonomy_of_mem_cuspSubgroup {c : FundamentalGroup (IdealRealization sphereSide)
    (sphereProj UpperHalfPlane.I)} (hc : c ∈ cuspSubgroup) :
    ∃ n : ℤ, (sphereHolonomy c).1 = !![1, 2 * (n : ℂ); 0, 1] := by
  obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hc
  induction q using Quotient.inductionOn with
  | h ℓ =>
    obtain ⟨γ, n, p, hp, hγ⟩ :=
      exists_lift_of_forall_mem (ℓ.map continuous_subtype_val) fun t => (ℓ t).2
    refine ⟨n, ?_⟩
    erw [sphereHolonomy_conj_path (PathConnectedSpace.somePath twoI UpperHalfPlane.I) γ p _ hp]
    show (((γ⁻¹ : sanov) : SL(2, ℤ)).1).map (Int.castRingHom ℂ) = _
    rw [hγ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The horizontal segment of height `2` that goes from `2i` two units to the left: it ends at
the image of `2i` under the inverse of the translation by `2`. -/
theorem exists_path_translation : ∃ (γ : sanov) (P : Path twoI (γ • twoI)),
    (∀ t, 2 ≤ (P t).im) ∧ ((γ⁻¹ : sanov) : SL(2, ℤ)) = translation := by
  let T : sanov := ⟨translation, translation_mem⟩
  have hγ : (T⁻¹ • twoI).re = -2 ∧ (T⁻¹ • twoI).im = 2 := by
    show ((translation⁻¹ : SL(2, ℤ)) • twoI).re = -2 ∧
      ((translation⁻¹ : SL(2, ℤ)) • twoI).im = 2
    rw [← zpow_neg_one, (translation_zpow_smul (-1) twoI).1, (translation_zpow_smul (-1) twoI).2]
    norm_num [twoI]
  refine ⟨T⁻¹,
    { toFun := fun t => ⟨⟨-2 * (t : ℝ), 2⟩, two_pos⟩
      continuous_toFun := by
        rw [isEmbedding_coe.continuous_iff]
        exact Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_const.mul continuous_subtype_val).prodMk continuous_const)
      source' := UpperHalfPlane.ext (Complex.ext (by simp [twoI]) rfl)
      target' := UpperHalfPlane.ext (Complex.ext (by simp [hγ.1]) (by simp [hγ.2])) },
    fun t => le_refl (2 : ℝ), by rw [inv_inv]⟩

/-- The subgroup of the cusp contains an element whose holonomy is the translation by `2`. -/
theorem exists_mem_cuspSubgroup :
    ∃ c ∈ cuspSubgroup, (sphereHolonomy c).1 = !![1, 2; 0, 1] := by
  obtain ⟨γ, P, hP, hγ⟩ := exists_path_translation
  have hend : sphereProj (γ • twoI) = sphereProj twoI := sphereProjFun_smul γ _
  let L : Path (sphereProj twoI) (sphereProj twoI) :=
    (P.map sphereProj.continuous).cast rfl hend.symm
  have hmem : ∀ t, L t ∈ Set.range cuspDisc := fun t =>
    range_cuspDisc ▸ ⟨P t, hP t, rfl⟩
  let ℓ : Path (⟨_, sphereProj_twoI_mem⟩ : Set.range cuspDisc) ⟨_, sphereProj_twoI_mem⟩ :=
    { toFun := fun t => ⟨L t, hmem t⟩
      continuous_toFun := L.continuous.subtype_mk _
      source' := Subtype.ext L.source
      target' := Subtype.ext L.target }
  refine ⟨_, ⟨_, ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ), rfl⟩, rfl⟩, ?_⟩
  erw [sphereHolonomy_conj_path (PathConnectedSpace.somePath twoI UpperHalfPlane.I) γ P L
    fun _ => rfl]
  rw [hγ]
  exact map_translation

/-! ### The cusp at `0` -/

/-- The conjugate of a matrix of the level two group by `z ↦ -1 / z` lies in the level two
group. -/
theorem inversion_conj_mem {γ : SL(2, ℤ)} (hγ : γ ∈ sanov) :
    ModularGroup.S * γ * ModularGroup.S⁻¹ ∈ sanov ∧
      (ModularGroup.S * γ * ModularGroup.S⁻¹).1 = !![γ 1 1, -γ 1 0; -γ 0 1, γ 0 0] := by
  have e : (ModularGroup.S * γ * ModularGroup.S⁻¹).1 = !![γ 1 1, -γ 1 0; -γ 0 1, γ 0 0] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_S, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, e⟩
  obtain ⟨h1, h2, h3, h4⟩ := mem_sanov.1 hγ
  rw [mem_sanov, e]
  simp [h1, h2, h3, h4]

/-- The transformation `z ↦ -1 / z` of the upper half-plane is continuous. -/
theorem continuous_S_smul : Continuous fun z : ℍ => ModularGroup.S • z :=
  continuous_const_smul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S)

/-- The projection of the upper half-plane onto the sphere is a quotient map. -/
theorem isQuotientMap_sphereProj : IsQuotientMap sphereProj :=
  isQuotientCoveringMap_sphereProjFun.toIsQuotientMap

/-- The symmetry of the sphere induced by `z ↦ -1 / z`, as a continuous map. -/
def sphereFlipMap : C(IdealRealization sphereSide, IdealRealization sphereSide) :=
  isQuotientMap_sphereProj.lift
    (sphereProj.comp ⟨fun z => ModularGroup.S • z, continuous_S_smul⟩) fun z w h => by
      obtain ⟨γ, rfl⟩ := sphereProj_eq_iff.1 h
      refine sphereProj_eq_iff.2 ⟨⟨_, (inversion_conj_mem γ.2).1⟩, ?_⟩
      show (ModularGroup.S * (γ : SL(2, ℤ)) * ModularGroup.S⁻¹) • ModularGroup.S • w =
        ModularGroup.S • (γ : SL(2, ℤ)) • w
      rw [smul_smul, inv_mul_cancel_right, mul_smul]

/-- The symmetry on the images of points of the upper half-plane. -/
theorem sphereFlipMap_proj (z : ℍ) :
    sphereFlipMap (sphereProj z) = sphereProj (ModularGroup.S • z) := by
  show (sphereFlipMap.comp sphereProj) z = _
  exact congrArg (fun g : C(ℍ, IdealRealization sphereSide) => g z)
    (isQuotientMap_sphereProj.lift_comp _ _)

/-- Applying `z ↦ -1 / z` twice gives back every point. -/
theorem S_smul_S_smul (z : ℍ) : ModularGroup.S • ModularGroup.S • z = z := by
  rw [smul_smul, show ModularGroup.S * ModularGroup.S = -1 by decide,
    ModularGroup.SL_neg_smul, one_smul]

/-- The symmetry is an involution. -/
theorem sphereFlipMap_involutive : Function.Involutive sphereFlipMap := by
  intro v
  obtain ⟨z, rfl⟩ := isQuotientCoveringMap_sphereProjFun.toIsQuotientMap.surjective v
  show sphereFlipMap (sphereFlipMap (sphereProj z)) = sphereProj z
  rw [sphereFlipMap_proj, sphereFlipMap_proj, S_smul_S_smul]

/-- The symmetry of the sphere induced by `z ↦ -1 / z`. -/
def sphereFlip : IdealRealization sphereSide ≃ₜ IdealRealization sphereSide :=
  ⟨sphereFlipMap_involutive.toPerm _, sphereFlipMap.continuous, sphereFlipMap.continuous⟩

/-- The punctured closed disc at the cusp `0`. -/
def cuspZeroDisc (w : ↥(Metric.closedBall (0 : ℂ) 1 \ {0})) : IdealRealization sphereSide :=
  sphereFlip (cuspDisc w)

/-- The punctured disc at `0` is a closed embedding. -/
theorem isClosedEmbedding_cuspZeroDisc : IsClosedEmbedding cuspZeroDisc :=
  sphereFlip.isClosedEmbedding.comp isClosedEmbedding_cuspDisc

/-- The image of `i/2` lies in the punctured disc at `0`. -/
theorem sphereProj_S_twoI_mem :
    sphereProj (ModularGroup.S • twoI) ∈ Set.range cuspZeroDisc := by
  obtain ⟨w, hw⟩ := sphereProj_twoI_mem
  exact ⟨w, by rw [← sphereFlipMap_proj twoI, ← hw]; rfl⟩

/-- A path from `i/2` to `i`. -/
def cuspZeroPath : Path (ModularGroup.S • twoI) UpperHalfPlane.I :=
  PathConnectedSpace.somePath _ _

/-- The subgroup of the fundamental group carried by the punctured disc at `0`. -/
def cuspZeroSubgroup : Subgroup (FundamentalGroup (IdealRealization sphereSide)
    (sphereProj UpperHalfPlane.I)) :=
  FundamentalGroup.peripheralSubgroupB (Set.range cuspZeroDisc) ⟨_, sphereProj_S_twoI_mem⟩
    (cuspZeroPath.map sphereProj.continuous)

/-- The holonomy of an element of the subgroup of the cusp at `0` fixes `0`: it is lower
triangular, with diagonal entries `1` and an even entry below them. -/
theorem sphereHolonomy_of_mem_cuspZeroSubgroup {c : FundamentalGroup (IdealRealization sphereSide)
    (sphereProj UpperHalfPlane.I)} (hc : c ∈ cuspZeroSubgroup) :
    ∃ n : ℤ, (sphereHolonomy c).1 = !![1, 0; 2 * (n : ℂ), 1] := by
  obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hc
  induction q using Quotient.inductionOn with
  | h ℓ =>
    let L : Path (sphereProj (ModularGroup.S • twoI)) (sphereProj (ModularGroup.S • twoI)) :=
      ℓ.map continuous_subtype_val
    have h0 : sphereProj twoI = sphereFlipMap (sphereProj (ModularGroup.S • twoI)) := by
      rw [sphereFlipMap_proj, S_smul_S_smul]
    obtain ⟨γ, n, p, hp, hγ⟩ := exists_lift_of_forall_mem
      ((L.map sphereFlipMap.continuous).cast h0 h0) fun t => by
        obtain ⟨w, hw⟩ := (ℓ t).2
        exact ⟨w, (sphereFlipMap_involutive _).symm.trans (congrArg sphereFlipMap hw)⟩
    let γ' : sanov := ⟨_, (inversion_conj_mem γ.2).1⟩
    have he : γ' • ModularGroup.S • twoI = ModularGroup.S • (γ • twoI) := by
      show (ModularGroup.S * (γ : SL(2, ℤ)) * ModularGroup.S⁻¹) • ModularGroup.S • twoI =
        ModularGroup.S • (γ : SL(2, ℤ)) • twoI
      rw [smul_smul, inv_mul_cancel_right, mul_smul]
    have hp' : ∀ t, sphereProj (ModularGroup.S • p t) = L t := fun t => by
      rw [← sphereFlipMap_proj, hp t]
      exact sphereFlipMap_involutive _
    refine ⟨-n, ?_⟩
    erw [sphereHolonomy_conj_path cuspZeroPath γ'
      ((p.map continuous_S_smul).cast rfl he) L hp']
    show (((γ'⁻¹ : sanov) : SL(2, ℤ)).1).map (Int.castRingHom ℂ) = _
    rw [show ((γ'⁻¹ : sanov) : SL(2, ℤ)) =
        ModularGroup.S * ((γ⁻¹ : sanov) : SL(2, ℤ)) * ModularGroup.S⁻¹ from
          (conj_inv (a := (γ : SL(2, ℤ))) (b := ModularGroup.S)),
      (inversion_conj_mem (γ⁻¹ : sanov).2).2, hγ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The subgroup of the cusp at `0` contains an element whose holonomy is
`z ↦ z / (-2 z + 1)`. -/
theorem exists_mem_cuspZeroSubgroup :
    ∃ c ∈ cuspZeroSubgroup, (sphereHolonomy c).1 = !![1, 0; -2, 1] := by
  obtain ⟨γ, P, hP, hγ⟩ := exists_path_translation
  let γ' : sanov := ⟨_, (inversion_conj_mem γ.2).1⟩
  have he : γ' • ModularGroup.S • twoI = ModularGroup.S • (γ • twoI) := by
    show (ModularGroup.S * (γ : SL(2, ℤ)) * ModularGroup.S⁻¹) • ModularGroup.S • twoI =
      ModularGroup.S • (γ : SL(2, ℤ)) • twoI
    rw [smul_smul, inv_mul_cancel_right, mul_smul]
  let P' : Path (ModularGroup.S • twoI) (γ' • ModularGroup.S • twoI) :=
    (P.map continuous_S_smul).cast rfl he
  have hend : sphereProj (γ' • ModularGroup.S • twoI) = sphereProj (ModularGroup.S • twoI) :=
    sphereProjFun_smul γ' _
  let L : Path (sphereProj (ModularGroup.S • twoI)) (sphereProj (ModularGroup.S • twoI)) :=
    (P'.map sphereProj.continuous).cast rfl hend.symm
  have hmem : ∀ t, L t ∈ Set.range cuspZeroDisc := fun t => by
    obtain ⟨w, hw⟩ : sphereProj (P t) ∈ Set.range cuspDisc :=
      range_cuspDisc ▸ ⟨P t, hP t, rfl⟩
    refine ⟨w, ?_⟩
    show sphereFlipMap (cuspDisc w) = sphereProj (ModularGroup.S • P t)
    rw [hw, sphereFlipMap_proj]
  let ℓ : Path (⟨_, sphereProj_S_twoI_mem⟩ : Set.range cuspZeroDisc) ⟨_, sphereProj_S_twoI_mem⟩ :=
    { toFun := fun t => ⟨L t, hmem t⟩
      continuous_toFun := L.continuous.subtype_mk _
      source' := Subtype.ext L.source
      target' := Subtype.ext L.target }
  refine ⟨_, ⟨_, ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ), rfl⟩, rfl⟩, ?_⟩
  erw [sphereHolonomy_conj_path cuspZeroPath γ' P' L fun _ => rfl]
  show (((γ'⁻¹ : sanov) : SL(2, ℤ)).1).map (Int.castRingHom ℂ) = _
  rw [show ((γ'⁻¹ : sanov) : SL(2, ℤ)) =
      ModularGroup.S * ((γ⁻¹ : sanov) : SL(2, ℤ)) * ModularGroup.S⁻¹ from
        (conj_inv (a := (γ : SL(2, ℤ))) (b := ModularGroup.S)),
    (inversion_conj_mem (γ⁻¹ : sanov).2).2, hγ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [translation]

end

end Pleated

end Hyperbolic
