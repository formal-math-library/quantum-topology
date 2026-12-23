/-
Cut-off models which straighten a crossing in space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Profile
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box

/-!
# Straightening near a crossing

In the coordinates `(x + y i, z)` of space a sheared tube of the radius one eighth along the
`x`-axis, long and squashed, is carried by an isotopy supported near the axis onto the straight
unsquashed tube.  A plane map with derivative the identity is, on a small squashed disc, that of
a diffeomorphism supported in a small ball after a dilation.

## Main results

* `HandleCalculus.Cerf.exists_straighten`: the isotopy;
* `HandleCalculus.Cerf.exists_planar`: the plane diffeomorphism;
* `HandleCalculus.Cerf.exists_bend_eq`: every positive number is a value of a bend on its axis.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- Every positive number is a value of the bend on the axis of the sector. -/
theorem exists_bend_eq (η μ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Icc (1 : ℝ) (max R (9 / 5)), bend η μ (r, 0) = R := by
  have hre : ∀ r, bend η μ (r, 0) = ((bendRadius η r - η * bendShift r : ℝ) : ℂ) := fun r => by
    simp [bend]
  have hcont : Continuous fun r => bendRadius η r - η * bendShift r :=
    (contDiff_bendRadius η).continuous.sub (continuous_const.mul contDiff_bendShift.continuous)
  have hle : (1 : ℝ) ≤ max R (9 / 5) := le_max_of_le_right (by norm_num)
  have h1 : bendRadius η 1 - η * bendShift 1 = 0 := by
    simp [bendRadius, bendShift,
      Real.smoothTransition.zero_of_nonpos (show ((1 : ℝ) - 13 / 10) * 2 ≤ 0 by norm_num),
      Real.smoothTransition.zero_of_nonpos (show ((1 : ℝ) - 13 / 10) * 5 ≤ 0 by norm_num)]
  have h2 : R ≤ bendRadius η (max R (9 / 5)) - η * bendShift (max R (9 / 5)) := by
    have h := le_max_right R (9 / 5 : ℝ)
    rw [bendRadius, bendShift_of_ge (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    simp
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc hle hcont.continuousOn
    (show R ∈ Icc (bendRadius η 1 - η * bendShift 1) _ from ⟨h1 ▸ hR.le, h2⟩)
  exact ⟨r, hr, by rw [hre]; exact congrArg _ e⟩

/-- One up to `1`, zero from `4` on. -/
def straightCut (u : ℝ) : ℝ := 1 - Real.smoothTransition ((u - 1) / 3)

theorem contDiff_straightCut : ContDiff ℝ ∞ straightCut :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const 3))

theorem straightCut_mem (u : ℝ) : straightCut u ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem straightCut_of_le {u : ℝ} (h : u ≤ 1) : straightCut u = 1 := by
  rw [straightCut, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem straightCut_of_ge {u : ℝ} (h : 4 ≤ u) : straightCut u = 0 := by
  rw [straightCut, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem antitone_straightCut : Antitone straightCut := fun _ _ h =>
  sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) _

/-- The slope of the cut-off of a square is bounded and points to zero. -/
theorem exists_bound_deriv_straightCut :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, |deriv (fun q => straightCut (q ^ 2)) q| ≤ C ∧
      deriv (fun q => straightCut (q ^ 2)) q * q ≤ 0 := by
  set h := fun q : ℝ => straightCut (q ^ 2)
  have hh : ContDiff ℝ ∞ h := contDiff_straightCut.comp (contDiff_id.pow 2)
  have hsupp : HasCompactSupport h := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun q hq => ?_
    refine straightCut_of_ge ?_
    simp only [mem_Icc, not_and_or, not_le] at hq
    rcases hq with hq | hq <;> nlinarith
  obtain ⟨C, hC⟩ := hsupp.deriv.exists_bound_of_continuous (hh.continuous_deriv (by simp))
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun q => ⟨hC q, ?_⟩⟩
  have hd : HasDerivAt h (deriv straightCut (q ^ 2) * (2 * q)) q := by
    refine ((contDiff_straightCut.differentiable (by simp) _).hasDerivAt.comp q
      ((hasDerivAt_pow 2 q).congr_deriv ?_))
    simp
  rw [hd.deriv, show deriv straightCut (q ^ 2) * (2 * q) * q
    = deriv straightCut (q ^ 2) * (2 * q ^ 2) by ring]
  exact mul_nonpos_of_nonpos_of_nonneg antitone_straightCut.deriv_nonpos (by positivity)

/-- A map along the second factor which increases there and moves points boundedly is bijective
with injective derivatives. -/
theorem bijective_fibre {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V × ℝ → ℝ}
    (hf : Differentiable ℝ f) (hpos : ∀ p : V × ℝ, 0 < deriv (fun t => f (p.1, t)) p.2)
    (hb : ∀ v, ∃ B, ∀ t : ℝ, B ≤ |t| → f (v, t) = t) :
    Bijective (fun p : V × ℝ => (p.1, f p)) ∧
      ∀ p, Injective (fderiv ℝ (fun p : V × ℝ => (p.1, f p)) p) := by
  have hline : ∀ v, Differentiable ℝ fun t => f (v, t) := fun v =>
    hf.comp ((differentiable_const v).prodMk differentiable_id)
  have hmono : ∀ v, StrictMono fun t => f (v, t) := fun v =>
    strictMono_of_deriv_pos fun t => hpos (v, t)
  refine ⟨⟨fun p q e => ?_, fun q => ?_⟩, fun p => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj e
    refine Prod.ext h1 ((hmono p.1).injective ?_)
    show f (p.1, p.2) = f (p.1, q.2)
    rw [show f (p.1, q.2) = f q from by rw [h1]]
    exact h2
  · obtain ⟨B, hB⟩ := hb q.1
    obtain ⟨t, ht⟩ := (hline q.1).continuous.surjective
      (tendsto_id.congr' ((eventually_ge_atTop B).mono fun t ht =>
        (hB t (ht.trans (le_abs_self t))).symm))
      (tendsto_id.congr' ((eventually_le_atBot (-B)).mono fun t ht =>
        (hB t (by rw [le_abs]; right; linarith)).symm)) q.2
    exact ⟨(q.1, t), Prod.ext rfl ht⟩
  · rw [(differentiableAt_fst.hasFDerivAt.prodMk (hf p).hasFDerivAt).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, fderiv_fst,
      ContinuousLinearMap.coe_fst'] at hw
    refine Prod.ext hw.1 (by_contra fun hne => ?_)
    have hd : HasDerivAt (fun t => f (p.1, t)) (fderiv ℝ f p (0, 1)) p.2 :=
      (hf p).hasFDerivAt.comp_hasDerivAt_of_eq p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl
    have hw' : w = w.2 • ((0, 1) : V × ℝ) := Prod.ext (by simp [hw.1]) (by simp)
    have h0 := hw.2
    rw [hw', map_smul, smul_eq_mul, mul_eq_zero] at h0
    exact (hpos p).ne' (hd.deriv ▸ h0.resolve_left hne)

/-- The radial factor of a squash at the scale one eighth. -/
def squashFactor (a : ℝ) : ℝ := (√(1 + 64 * a))⁻¹

/-- A squash at the scale one eighth, and smaller, is a squeeze. -/
theorem squashFactor_squeeze {l a : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (ha : 0 ≤ a) :
    DifferentiableAt ℝ (fun a => l * squashFactor a) a ∧ l * squashFactor a ∈ Ioc (0 : ℝ) 1 ∧
      0 < l * squashFactor a + 2 * a * deriv (fun a => l * squashFactor a) a := by
  have h : 0 < 1 + 64 * a := by linarith
  have hs : 0 < √(1 + 64 * a) := Real.sqrt_pos.2 h
  have hd : HasDerivAt (fun a => l * squashFactor a)
      (l * (-(64 / (2 * √(1 + 64 * a))) / √(1 + 64 * a) ^ 2)) a :=
    ((((hasDerivAt_id' a).const_mul 64).const_add 1 |>.congr_deriv (by ring)).sqrt h.ne'
      |>.inv hs.ne').const_mul l
  refine ⟨hd.differentiableAt, ⟨mul_pos hl (inv_pos.2 hs),
    mul_le_one₀ hl1 (inv_pos.2 hs).le (inv_le_one_of_one_le₀ ?_)⟩, ?_⟩
  · exact Real.one_le_sqrt.2 (by linarith)
  · rw [hd.deriv, squashFactor]
    have e : l * (√(1 + 64 * a))⁻¹ +
        2 * a * (l * (-(64 / (2 * √(1 + 64 * a))) / √(1 + 64 * a) ^ 2)) =
        l * (√(1 + 64 * a) ^ 2 - 64 * a) / √(1 + 64 * a) ^ 3 := by
      field_simp
      ring
    rw [e, Real.sq_sqrt h.le]
    simp only [add_sub_cancel_right, mul_one]
    positivity

/-- The squash at the scale one eighth. -/
theorem squashFactor_smul (w : ℂ) :
    squashFactor (‖(1 / 8 : ℝ) • w‖ ^ 2) • ((1 / 8 : ℝ) • w) = (1 / 8 : ℝ) • squash w := by
  have e : 64 * ‖(1 / 8 : ℝ) • w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), mul_pow]; ring
  rw [squashFactor, e, squash, smul_smul, smul_smul, mul_comm]

theorem contDiff_squashFactor : ContDiff ℝ ∞ fun v : ℂ => squashFactor (‖v‖ ^ 2) := by
  have h : ∀ v : ℂ, 0 < 1 + 64 * ‖v‖ ^ 2 := fun v => by positivity
  exact ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt
    fun v => (h v).ne').inv fun v => (Real.sqrt_pos.2 (h v)).ne'

/-- The squeeze of the plane to the scale `l` and by the squash, cut off outside the radius one
quarter. -/
def squashMap (l σ : ℝ) (v : ℂ) : ℂ :=
  (1 + σ * straightCut (64 * ‖v‖ ^ 2) * (l * squashFactor (‖v‖ ^ 2) - 1)) • v

theorem contDiff_squashMap (l : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℂ => squashMap l q.1 q.2 :=
  (contDiff_const.add ((contDiff_fst.mul ((contDiff_straightCut.comp
    (contDiff_const.mul (contDiff_norm_sq ℝ))).comp contDiff_snd)).mul
    ((contDiff_const.mul (contDiff_squashFactor.comp contDiff_snd)).sub contDiff_const))).smul
    contDiff_snd

theorem squashMap_of_norm_ge (l σ : ℝ) {v : ℂ} (h : 1 / 4 ≤ ‖v‖) : squashMap l σ v = v := by
  rw [squashMap, straightCut_of_ge (by nlinarith)]
  simp

theorem squashMap_one (l : ℝ) {w : ℂ} (h : ‖w‖ ≤ 1) :
    squashMap l 1 ((1 / 8 : ℝ) • w) = (l / 8) • squash w := by
  have hn : ‖(1 / 8 : ℝ) • w‖ ≤ 1 / 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]; linarith
  rw [squashMap, straightCut_of_le (by nlinarith [norm_nonneg ((1 / 8 : ℝ) • w)]), one_mul,
    one_mul, add_sub_cancel, mul_smul, squashFactor_smul, smul_smul, mul_one_div]

/-- The squeezes with a parameter cut off are bijective with injective derivatives. -/
theorem bijective_squashMap {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) {σ : Y → ℝ} (hσ : Differentiable ℝ σ)
    (hσI : ∀ y, σ y ∈ Icc (0 : ℝ) 1) :
    Bijective (fun p : ℂ × Y => (squashMap l (σ p.2) p.1, p.2)) ∧
      ∀ p, Injective (fderiv ℝ (fun p : ℂ × Y => (squashMap l (σ p.2) p.1, p.2)) p) :=
  bijective_squeeze (χ := fun a => straightCut (64 * a)) (f := fun a => l * squashFactor a)
    ((contDiff_straightCut.differentiable (by simp)).comp (differentiable_id.const_mul 64))
    (antitone_straightCut.comp_monotone fun _ _ h => by linarith)
    (fun a => straightCut_mem _)
    ((eventually_ge_atTop 1).mono fun a ha => straightCut_of_ge (by linarith))
    (fun a ha => (squashFactor_squeeze hl hl1 ha).1)
    (fun a ha => (squashFactor_squeeze hl hl1 ha).2.1)
    (fun a ha => (squashFactor_squeeze hl hl1 ha).2.2) hσ hσI

/-- Space in the coordinates of a normal plane and an axis. -/
def axisCoords : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (⟨p.2, p.1.re⟩, p.1.im)
      invFun := fun p => (⟨p.1.im, p.2⟩, p.1.re)
      map_add' := fun _ _ => Prod.ext (Complex.ext rfl rfl) rfl
      map_smul' := fun _ _ => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem axisCoords_apply (v : ℂ) (x : ℝ) : axisCoords (v, x) = (⟨x, v.re⟩, v.im) := rfl

theorem axisCoords_symm_apply (p : ℂ × ℝ) :
    axisCoords.symm p = (⟨p.1.im, p.2⟩, p.1.re) := rfl

/-- **Straightening.**  For small `d` an isotopy supported in a box about the first axis, which
keeps that axis and the origin, carries the squashed tube of the radius one eighth sheared by `c`
to a tube which, over `|x| ≤ 3 / (4 d)`, is the straight one shortened by `16 d` and elsewhere
misses the slab `|x| < 8`. -/
theorem exists_straighten (c : ℝ) : ∃ d₀ > 0, ∀ d ∈ Ioc (0 : ℝ) d₀,
    ∃ P : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] ℂ × ℝ, ContDiff ℝ ∞ (fun q : ℝ × ℂ × ℝ => P q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ × ℝ => (P q.1).symm q.2) ∧ (∀ q, P 0 q = q) ∧
      (∀ s q, 2 / d ≤ |q.1.re| ∨ 2 ≤ |q.1.im| ∨ 2 ≤ |q.2| → P s q = q) ∧
      (∀ (s x : ℝ), ∃ y : ℝ, P s ((x : ℂ), 0) = ((y : ℂ), 0)) ∧ (∀ s, P s 0 = 0) ∧
      (∀ (x : ℝ) (w : ℂ), |x| ≤ 3 / (4 * d) → ‖w‖ ≤ 1 →
        P 1 (⟨x - c * ((squash w).im / 8), (squash w).re / 8⟩, (squash w).im / 8) =
          (⟨16 * d * x, w.re / 8⟩, w.im / 8)) ∧
      ∀ (x : ℝ) (w : ℂ), 1 / (2 * d) ≤ |x| →
        8 ≤ |(P 1 (⟨x - c * ((squash w).im / 8), (squash w).re / 8⟩, (squash w).im / 8)).1.re| := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_straightCut
  refine ⟨min (1 / 16) (1 / (4 * (|c| + 1) * (C + 1))), lt_min (by norm_num) (by positivity),
    fun d ⟨hd0, hd⟩ => ?_⟩
  have hd16 : 16 * d ≤ 1 := by linarith [hd.trans (min_le_left _ _)]
  have hdc : d * (4 * (|c| + 1) * (C + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hd.trans (min_le_right _ _))
  set τ := Real.smoothTransition
  have hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  set h := fun q : ℝ => straightCut (q ^ 2)
  have hh : ContDiff ℝ ∞ h := contDiff_straightCut.comp (contDiff_id.pow 2)
  have hhI : ∀ q, h q ∈ Icc (0 : ℝ) 1 := fun q => straightCut_mem _
  have hh1 : ∀ x, |x| ≤ 1 / d → h (d * x) = 1 := fun x hx => straightCut_of_le <|
    (sq_le_one_iff_abs_le_one _).2 (by
      rw [abs_mul, abs_of_pos hd0]; exact (le_div_iff₀' hd0).1 hx)
  have hh0 : ∀ x, 2 / d ≤ |x| → h (d * x) = 0 := fun x hx => straightCut_of_ge <| by
    have h2 : 2 ≤ |d * x| := by rw [abs_mul, abs_of_pos hd0]; exact (div_le_iff₀' hd0).1 hx
    nlinarith [sq_abs (d * x)]
  set β := fun v : ℂ => straightCut (‖v‖ ^ 2)
  have hβ : ContDiff ℝ ∞ β := contDiff_straightCut.comp (contDiff_norm_sq ℝ)
  have hβ1 : ∀ v, ‖v‖ ≤ 1 → β v = 1 := fun v hv =>
    straightCut_of_le (by nlinarith [norm_nonneg v])
  have hβ0 : ∀ v, 2 ≤ ‖v‖ → β v = 0 := fun v hv => straightCut_of_ge (by nlinarith)
  have hdh : ∀ x, HasDerivAt (fun x => h (d * x)) (deriv h (d * x) * d) x := fun x =>
    ((hh.differentiable (by simp) _).hasDerivAt.comp x
      ((hasDerivAt_id' x).const_mul d |>.congr_deriv (mul_one d)))
  -- the shear
  set FH := fun q : ℝ × ℂ × ℝ => τ q.1 * c * (q.2.1.im * β q.2.1) * h (d * q.2.2)
  have hFH : ContDiff ℝ ∞ FH :=
    (((hτ.comp contDiff_fst).mul contDiff_const).mul
      ((Complex.imCLM.contDiff.comp contDiff_snd.fst).mul (hβ.comp contDiff_snd.fst))).mul
      (hh.comp (contDiff_const.mul contDiff_snd.snd))
  have hH := fun s => bijective_fibre (V := ℂ) (f := fun p => p.2 + FH (s, p))
    ((contDiff_snd.add (hFH.comp (contDiff_const.prodMk contDiff_id))).differentiable (by simp))
    (fun p => by
      rw [((hasDerivAt_id' p.2).fun_add ((hdh p.2).const_mul
        (τ s * c * (p.1.im * β p.1)))).deriv]
      have hv : |p.1.im * β p.1| ≤ 2 := by
        rw [abs_mul]
        rcases le_or_gt 2 ‖p.1‖ with hge | hlt
        · simp [hβ0 _ hge]
        · exact (mul_le_of_le_one_right (abs_nonneg _)
            ((abs_of_nonneg (straightCut_mem _).1).trans_le (straightCut_mem _).2)).trans
            ((Complex.abs_im_le_norm _).trans hlt.le)
      have hb : |τ s * c * (p.1.im * β p.1) * (deriv h (d * p.2) * d)| ≤ |c| * 2 * (C * d) := by
        rw [abs_mul, abs_mul, abs_mul (τ s), abs_mul (deriv h _), abs_of_pos hd0]
        exact mul_le_mul (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _)
          ((abs_of_nonneg (hτI s).1).trans_le (hτI s).2)) hv (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hC _).1 hd0.le) (by positivity) (by positivity)
      nlinarith [abs_le.1 hb, mul_nonneg (abs_nonneg c) hd0.le, mul_nonneg hC0 hd0.le])
    (fun v => ⟨2 / d, fun t ht => by simp [FH, hh0 t ht]⟩)
  -- the squeeze of the normal plane
  have hR := fun s => bijective_squashMap (Y := ℝ) (l := 1) one_pos le_rfl
    (σ := fun x => τ s * h (d * x))
    ((differentiable_const _).mul ((hh.differentiable (by simp)).comp
      (differentiable_id.const_mul d)))
    (fun x => ⟨mul_nonneg (hτI s).1 (hhI _).1, mul_le_one₀ (hτI s).2 (hhI _).1 (hhI _).2⟩)
  -- the squeeze of the axis
  set FK := fun q : ℝ × ℂ × ℝ => τ q.1 * β q.2.1 * (16 * d - 1) * h (d * q.2.2)
  have hFK : ContDiff ℝ ∞ FK :=
    (((hτ.comp contDiff_fst).mul (hβ.comp contDiff_snd.fst)).mul contDiff_const).mul
      (hh.comp (contDiff_const.mul contDiff_snd.snd))
  have hFKb : ∀ q, 16 * d ≤ 1 + FK q := fun q => by
    have h1 : τ q.1 * β q.2.1 * h (d * q.2.2) ≤ 1 := mul_le_one₀
      (mul_le_one₀ (hτI _).2 (straightCut_mem _).1 (straightCut_mem _).2) (hhI _).1 (hhI _).2
    simp only [FK]
    nlinarith
  have hK := fun s => bijective_fibre (V := ℂ) (f := fun p => (1 + FK (s, p)) * p.2)
    (((contDiff_const.add (hFK.comp (contDiff_const.prodMk contDiff_id))).mul
      contDiff_snd).differentiable (by simp))
    (fun p => by
      have e := ((hdh p.2).const_mul (τ s * β p.1 * (16 * d - 1))).const_add 1 |>.mul
        (hasDerivAt_id' p.2)
      rw [show deriv (fun t => (1 + FK (s, (p.1, t))) * t) p.2 = _ from e.deriv]
      have h2 : 0 ≤ τ s * β p.1 * (16 * d - 1) * (deriv h (d * p.2) * d) * p.2 := by
        rw [show τ s * β p.1 * (16 * d - 1) * (deriv h (d * p.2) * d) * p.2 =
          (1 - 16 * d) * (τ s * β p.1) * -(deriv h (d * p.2) * (d * p.2)) by ring]
        exact mul_nonneg (mul_nonneg (by linarith) (mul_nonneg (hτI _).1 (straightCut_mem _).1))
          (neg_nonneg.2 (hC _).2)
      have h3 := hFKb (s, p)
      simp only [FK] at h3
      linarith)
    (fun v => ⟨2 / d, fun t ht => by simp [FK, hh0 t ht]⟩)
  obtain ⟨H, hHs, hHs', hHe⟩ := exists_isotopy_of_bijective
    (F := fun q : ℝ × ℂ × ℝ => (q.2.1, q.2.2 + FH q))
    (contDiff_snd.fst.prodMk (contDiff_snd.snd.add hFH)) (fun s => (hH s).1) fun s => (hH s).2
  obtain ⟨R, hRs, hRs', hRe⟩ := exists_isotopy_of_bijective
    (F := fun q : ℝ × ℂ × ℝ => (squashMap 1 (τ q.1 * h (d * q.2.2)) q.2.1, q.2.2))
    (((contDiff_squashMap 1).comp (((hτ.comp contDiff_fst).mul
      (hh.comp (contDiff_const.mul contDiff_snd.snd))).prodMk contDiff_snd.fst)).prodMk
      contDiff_snd.snd) (fun s => (hR s).1) fun s => (hR s).2
  obtain ⟨K, hKs, hKs', hKe⟩ := exists_isotopy_of_bijective
    (F := fun q : ℝ × ℂ × ℝ => (q.2.1, (1 + FK q) * q.2.2))
    (contDiff_snd.fst.prodMk ((contDiff_const.add hFK).mul contDiff_snd.snd))
    (fun s => (hK s).1) fun s => (hK s).2
  simp only at hHe hRe hKe
  have hRi : ∀ s p q, R s q = p → (R s).symm p = q := fun s p q e => by
    rw [← e, Diffeomorph.symm_apply_apply]
  set L := axisCoords.toDiffeomorph
  refine ⟨fun s => L.symm.trans ((H s).trans ((R s).symm.trans ((K s).trans L))), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact axisCoords.contDiff.comp (hKs.comp (contDiff_fst.prodMk (hRs'.comp
      (contDiff_fst.prodMk (hHs.comp (contDiff_fst.prodMk
        (axisCoords.symm.contDiff.comp contDiff_snd)))))))
  · exact axisCoords.contDiff.comp (hHs'.comp (contDiff_fst.prodMk (hRs.comp
      (contDiff_fst.prodMk (hKs'.comp (contDiff_fst.prodMk
        (axisCoords.symm.contDiff.comp contDiff_snd)))))))
  · intro q
    show axisCoords (K 0 ((R 0).symm (H 0 (axisCoords.symm q)))) = q
    have h0 : τ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
    rw [hHe]; simp only [FH, h0, zero_mul, add_zero]
    rw [hRi 0 _ (axisCoords.symm q) (by rw [hRe]; simp [squashMap, h0]), hKe]
    simp [FK, h0]
  · intro s q hq
    show axisCoords (K s ((R s).symm (H s (axisCoords.symm q)))) = q
    set p := axisCoords.symm q with hp
    have hor : 2 / d ≤ |p.2| ∨ 2 ≤ ‖p.1‖ := by
      rcases hq with hq | hq | hq
      · exact .inl hq
      · exact .inr (hq.trans (Complex.abs_re_le_norm p.1))
      · exact .inr (hq.trans (Complex.abs_im_le_norm p.1))
    have e1 : H s p = p := by
      rw [hHe]
      rcases hor with hc | hc <;> simp [FH, hβ0, hh0, hc]
    have e2 : (R s).symm p = p := hRi s p p <| by
      rw [hRe]
      rcases hor with hc | hc
      · simp [squashMap, hh0 _ hc]
      · rw [squashMap_of_norm_ge _ _ (by linarith)]
    have e3 : FK (s, p) = 0 := by
      rcases hor with hc | hc <;> simp [FK, hβ0, hh0, hc]
    rw [e1, e2, hKe, e3, add_zero, one_mul]
    exact axisCoords.apply_symm_apply q
  · intro s x
    refine ⟨(1 + FK (s, ((0 : ℂ), x))) * x, ?_⟩
    show axisCoords (K s ((R s).symm (H s (axisCoords.symm ((x : ℂ), 0))))) = _
    rw [axisCoords_symm_apply, show (⟨((x : ℂ)).im, 0⟩ : ℂ) = 0 from Complex.ext (by simp) rfl,
      Complex.ofReal_re, hHe, show (x + FH (s, ((0 : ℂ), x))) = x by simp [FH],
      hRi s _ ((0 : ℂ), x) (by rw [hRe]; simp [squashMap]), hKe, axisCoords_apply]
    exact Prod.ext (Complex.ext (by simp) (by simp)) rfl
  · intro s
    show axisCoords (K s ((R s).symm (H s (axisCoords.symm 0)))) = 0
    rw [map_zero, hHe, show ((0 : ℂ × ℝ).1, (0 : ℂ × ℝ).2 + FH (s, 0)) = 0 by simp [FH],
      hRi s 0 0 (by rw [hRe]; simp [squashMap]), hKe]
    simp
  all_goals intro x w hx
  · intro hw
    show axisCoords (K 1 ((R 1).symm (H 1 (axisCoords.symm
      (⟨x - c * ((squash w).im / 8), (squash w).re / 8⟩, (squash w).im / 8))))) = _
    have hsw := norm_squash_lt_one w
    set v : ℂ := (1 / 8 : ℝ) • squash w with hv
    have h1 : τ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    have hvim : |v.im| ≤ 1 / 8 := by
      have := Complex.abs_im_le_norm (squash w)
      rw [hv, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      linarith
    have hxd : |x| ≤ 1 / d := hx.trans (by field_simp; norm_num)
    have hx0 : |x - c * v.im| ≤ 1 / d := by
      have h3 : |c * v.im| ≤ 1 / (4 * d) := by
        rw [abs_mul, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hvim (abs_nonneg c), abs_nonneg c,
          mul_nonneg (abs_nonneg c) hC0, mul_nonneg (mul_nonneg (abs_nonneg c) hC0) hd0.le]
      have := abs_sub x (c * v.im)
      have e : 3 / (4 * d) + 1 / (4 * d) = 1 / d := by field_simp; norm_num
      linarith
    have hvn : ‖v‖ ≤ 1 := by
      rw [hv, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]; linarith
    have hwn : ‖(1 / 8 : ℝ) • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]; linarith
    rw [axisCoords_symm_apply, show (⟨(squash w).re / 8, (squash w).im / 8⟩ : ℂ) = v from
        Complex.ext (by simp [hv]; ring) (by simp [hv]; ring),
      show x - c * ((squash w).im / 8) = x - c * v.im by
        rw [hv, Complex.smul_im, smul_eq_mul]; ring,
      hHe, show x - c * v.im + FH (1, (v, x - c * v.im)) = x by
        simp only [FH, h1, hh1 _ hx0, hβ1 _ hvn]; ring,
      hRi 1 _ ((1 / 8 : ℝ) • w, x) (by
        rw [hRe, h1, hh1 _ hxd, one_mul, squashMap_one _ hw]),
      hKe, show (1 + FK (1, ((1 / 8 : ℝ) • w, x))) * x = 16 * d * x by
        simp only [FK, h1, hh1 _ hxd, hβ1 _ hwn]; ring,
      axisCoords_apply]
    exact Prod.ext (Complex.ext rfl (by simp; ring)) (by simp; ring)
  · show 8 ≤ |(axisCoords (K 1 ((R 1).symm (H 1 (axisCoords.symm
      (⟨x - c * ((squash w).im / 8), (squash w).re / 8⟩, (squash w).im / 8)))))).1.re|
    have hsw := norm_squash_lt_one w
    set v : ℂ := ⟨(squash w).re / 8, (squash w).im / 8⟩ with hv
    have h1 : τ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    have hvn : ‖v‖ ≤ 1 / 8 := by
      rw [show v = (1 / 8 : ℝ) • squash w from
          Complex.ext (by simp [hv]; ring) (by simp [hv]; ring),
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      linarith
    set x₁ := x - c * v.im + FH (1, (v, x - c * v.im))
    have hx₁ : 1 / (2 * d) ≤ |x₁| := by
      rcases le_or_gt |x - c * v.im| (1 / d) with hle | hlt
      · rwa [show x₁ = x by simp only [x₁, FH, h1, hh1 _ hle, hβ1 v (by linarith)]; ring]
      · have h3 : |FH (1, (v, x - c * v.im))| ≤ |c| / 8 := by
          simp only [FH, h1, hβ1 v (by linarith), one_mul, mul_one]
          rw [abs_mul, abs_mul]
          exact (mul_le_of_le_one_right (by positivity)
            ((abs_of_nonneg (hhI _).1).trans_le (hhI _).2)).trans
            (by nlinarith [(Complex.abs_im_le_norm v).trans hvn, abs_nonneg c])
        have h4 : |c| / 8 ≤ 1 / (2 * d) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [abs_nonneg c, mul_nonneg hC0 hd0.le]
        have e : 1 / d = 1 / (2 * d) + 1 / (2 * d) := by field_simp; norm_num
        have := abs_sub_abs_le_abs_sub (x - c * v.im) (-FH (1, (v, x - c * v.im)))
        rw [sub_neg_eq_add, abs_neg] at this
        linarith
    have hy : ‖((R 1).symm (v, x₁)).1‖ ≤ 1 ∧ ((R 1).symm (v, x₁)).2 = x₁ := by
      have e := (R 1).apply_symm_apply (v, x₁)
      rw [hRe] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine ⟨le_of_not_gt fun hlt => ?_, e2⟩
      rw [squashMap_of_norm_ge _ _ (by linarith)] at e1
      linarith [e1 ▸ hlt]
    rw [axisCoords_symm_apply, show x - c * ((squash w).im / 8) = x - c * v.im from rfl, hHe,
      show (v, x - c * v.im + FH (1, (v, x - c * v.im))) = (v, x₁) from rfl, hKe, axisCoords_apply,
      hy.2]
    show 8 ≤ |(1 + FK (1, (R 1).symm (v, x₁))) * x₁|
    have h2 := hFKb (1, (R 1).symm (v, x₁))
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc (8 : ℝ) = 16 * d * (1 / (2 * d)) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul h2 hx₁ (by positivity) (by linarith)

/-- The plane as the product of two lines about `(1, 0)`. -/
def planeCoords : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

/-- **A plane model.**  A map with the derivative identity at the origin is, on every small
squashed disc, a diffeomorphism supported in a small ball applied to the disc of the radius one
eighth about `(1, 0)`. -/
theorem exists_planar {U : ℝ × ℝ → ℝ × ℝ} (hU : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ U z)
    (h0 : U 0 = (1, 0)) (hd0 : fderiv ℝ U 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ)) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), ∃ κ : (ℝ × ℝ) ≃ₘ[ℝ] ℝ × ℝ,
      (∀ p, p ∉ ball ((1 : ℝ), (0 : ℝ)) (1 / 4) → κ p = p) ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → κ (1 + w.re / 8, w.im / 8) =
        U (l / 8 * (squash w).re, l / 8 * (squash w).im) := by
  -- the difference from the translation
  set G₀ : ℂ → ℂ := fun z => planeCoords (U (planeCoords.symm z)) - 1 - z
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.eventually_nhds_iff.1 hU
  have hG : ∀ z, planeCoords.symm z ∈ O → ContDiffAt ℝ ∞ G₀ z := fun z hz =>
    ((planeCoords.contDiff.contDiffAt.comp z
      ((hO _ hz).comp z planeCoords.symm.contDiff.contDiffAt)).sub contDiffAt_const).sub
        contDiffAt_id
  have hz0 : planeCoords.symm (0 : ℂ) ∈ O := by rw [map_zero]; exact h0O
  have hG0 : G₀ 0 = 0 := by
    simp only [G₀, map_zero, h0, sub_zero]
    exact sub_eq_zero.2 (Complex.ext (by simp [planeCoords]) (by simp [planeCoords]))
  have hdG : fderiv ℝ G₀ 0 = 0 := by
    have hUd : HasFDerivAt U (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (planeCoords.symm (0 : ℂ)) := by
      rw [map_zero]
      exact hd0 ▸ ((hO _ h0O).differentiableAt (by simp)).hasFDerivAt
    refine (((planeCoords.hasFDerivAt.comp (0 : ℂ) (hUd.comp (0 : ℂ)
      planeCoords.symm.hasFDerivAt)).sub_const 1).sub (hasFDerivAt_id (0 : ℂ))).fderiv.trans ?_
    ext v
    simp
  obtain ⟨B, hB0, hB⟩ :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖fderiv ℝ (fun z : ℂ => straightCut (‖z‖ ^ 2)) z‖ ≤ B := by
    have hc : ContDiff ℝ ∞ fun z : ℂ => straightCut (‖z‖ ^ 2) :=
      contDiff_straightCut.comp (contDiff_norm_sq ℝ)
    have hs : HasCompactSupport fun z : ℂ => straightCut (‖z‖ ^ 2) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz => straightCut_of_ge <| by
        rw [mem_closedBall_zero_iff, not_le] at hz; nlinarith
    obtain ⟨B, hB⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by simp))
    exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩
  set ε := (1 / 2) / (1 + 2 * B)
  have hε : 0 < ε := by positivity
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z : ℂ, ‖z‖ < r →
      planeCoords.symm z ∈ O ∧ ‖fderiv ℝ G₀ z‖ ≤ ε := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), planeCoords.symm z ∈ O :=
      planeCoords.symm.continuous.continuousAt (hOo.mem_nhds hz0)
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖fderiv ℝ G₀ z‖ ≤ ε := by
      have hc : ContinuousAt (fun z => ‖fderiv ℝ G₀ z‖) 0 :=
        ((hG 0 hz0).fderiv_right (m := ∞) le_rfl).continuousAt.norm
      refine (hc.eventually (eventually_le_nhds ?_))
      show ‖fderiv ℝ G₀ 0‖ < ε
      rw [hdG, norm_zero]; exact hε
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    exact ⟨r, hr, fun z hz => h (by rwa [dist_zero_right])⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 r by exact lt_min one_pos hr)] with l
    ⟨hl, hlr⟩
  rw [lt_min_iff] at hlr
  obtain ⟨hl1, hlr⟩ := hlr
  -- the difference cut off at the radius `l / 4`
  set χ : ℂ → ℝ := fun z => straightCut (‖(8 / l) • z‖ ^ 2)
  have hχ : ContDiff ℝ ∞ χ :=
    contDiff_straightCut.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.const_smul (8 / l)))
  have hχ0 : ∀ z, l / 4 ≤ ‖z‖ → χ z = 0 := fun z hz => straightCut_of_ge <| by
    have : 2 ≤ ‖(8 / l) • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (2 : ℝ) = 8 / l * (l / 4) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
    nlinarith
  set G : ℂ → ℂ := fun z => χ z • G₀ z
  have hnear : ∀ z, l / 4 < ‖z‖ → G =ᶠ[𝓝 z] 0 := fun z hz =>
    (continuous_norm.continuousAt.eventually (eventually_gt_nhds hz)).mono fun y hy => by
      simp [G, hχ0 y hy.le]
  have hGs : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun z => by
    rcases lt_or_ge ‖z‖ r with hz | hz
    · exact hχ.contDiffAt.smul (hG z (hball z hz).1)
    · exact contDiffAt_const.congr_of_eventuallyEq (hnear z (by linarith))
  have hGd : ∀ z, ‖fderiv ℝ G z‖ ≤ 1 / 2 := fun z => by
    rcases lt_or_ge (l / 4) ‖z‖ with hz | hz
    · rw [(hnear z hz).fderiv_eq]; simp
    have hzr : ‖z‖ < r := by linarith
    have hGz : ‖G₀ z‖ ≤ ε * ‖z‖ := by
      have h := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_fderiv_le (f := G₀) (C := ε)
        (fun y hy => (hG y (hball y (mem_ball_zero_iff.1 hy)).1).differentiableAt (by simp))
        (fun y hy => (hball y (mem_ball_zero_iff.1 hy)).2) (mem_ball_self hr)
        (mem_ball_zero_iff.2 hzr)
      simpa [hG0] using h
    have hχd : ‖fderiv ℝ χ z‖ ≤ 8 / l * B := by
      have hcomp : HasFDerivAt χ ((fderiv ℝ (fun z : ℂ => straightCut (‖z‖ ^ 2)) ((8 / l) • z)).comp
          ((8 / l) • ContinuousLinearMap.id ℝ ℂ)) z := by
        refine HasFDerivAt.comp (g := fun z : ℂ => straightCut (‖z‖ ^ 2)) z ?_
          ((hasFDerivAt_id z).const_smul (8 / l))
        exact ((contDiff_straightCut.comp (contDiff_norm_sq ℝ)).differentiable (by simp)
          _).hasFDerivAt
      rw [hcomp.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)
      rw [mul_comm (8 / l) B]
      exact mul_le_mul (hB _) (mul_le_of_le_one_right (by positivity) this) (by positivity) hB0
    rw [show G = fun z => χ z • G₀ z from rfl, fderiv_fun_smul (hχ.differentiable (by simp) z)
      ((hG z (hball z hzr).1).differentiableAt (by simp))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
    have hχI := straightCut_mem (‖(8 / l) • z‖ ^ 2)
    calc |χ z| * ‖fderiv ℝ G₀ z‖ + ‖fderiv ℝ χ z‖ * ‖G₀ z‖ ≤ 1 * ε + 8 / l * B * (ε * (l / 4)) := by
          refine add_le_add (mul_le_mul ((abs_of_nonneg hχI.1).trans_le hχI.2) (hball z hzr).2
            (norm_nonneg _) zero_le_one) ?_
          exact mul_le_mul hχd (hGz.trans (mul_le_mul_of_nonneg_left hz hε.le)) (norm_nonneg _)
            (by positivity)
      _ = (1 + 2 * B) * ε := by field_simp; ring
      _ = 1 / 2 := by simp only [ε]; field_simp
  obtain ⟨hPb, hPd⟩ := bijective_add_smul hGs hGd (s := 1) (by simp)
  simp only [one_smul] at hPb hPd
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_bijective (contDiff_id.add hGs) hPb hPd
  obtain ⟨hSb, hSd⟩ := bijective_squashMap (Y := ℝ) hl hl1.le (σ := fun _ => 1)
    (differentiable_const 1) fun _ => ⟨zero_le_one, le_rfl⟩
  have hsm : ContDiff ℝ ∞ (squashMap l 1) :=
    (contDiff_squashMap l).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Ψ, hΨ⟩ := Canon.exists_diffeomorph_of_bijective hsm
    ⟨fun a b e => congrArg Prod.fst (hSb.1 (a₁ := (a, 0)) (a₂ := (b, 0)) (by simp [e])),
      fun b => let ⟨⟨a, _⟩, e⟩ := hSb.2 (b, 0); ⟨a, congrArg Prod.fst e⟩⟩
    fun x => (injective_iff_map_eq_zero _).2 fun v hv => by
      have hx : HasFDerivAt (fun p : ℂ × ℝ => (squashMap l 1 p.1, p.2))
          (((fderiv ℝ (squashMap l 1) x).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
            (ContinuousLinearMap.snd ℝ ℂ ℝ)) (x, 0) :=
        HasFDerivAt.prodMk (HasFDerivAt.comp (g := squashMap l 1) (f := Prod.fst) (x, (0 : ℝ))
          (hsm.differentiable (by simp) x).hasFDerivAt hasFDerivAt_fst) hasFDerivAt_snd
      have h := hSd (x, 0)
      rw [hx.fderiv] at h
      exact congrArg Prod.fst ((injective_iff_map_eq_zero _).1 h (v, 0) (by simp [hv]))
  -- the translation to `(1, 0)` in coordinates
  set T := planeCoords.toDiffeomorph.trans
    ⟨Equiv.addRight (-1 : ℂ), (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩
  refine ⟨T.trans ((Ψ.trans Φ).trans T.symm), fun p hp => ?_, fun w hw => ?_⟩
  · show T.symm (Φ (Ψ (T p))) = p
    have hn : 1 / 4 ≤ ‖T p‖ := by
      rw [mem_ball, not_lt, Prod.dist_eq] at hp
      have e : T p = ⟨p.1 - 1, p.2⟩ := by
        show planeCoords p + -1 = _
        exact Complex.ext (by simp [planeCoords, sub_eq_add_neg]) (by simp [planeCoords])
      rw [e]
      rcases le_max_iff.1 hp with hp | hp
      · exact hp.trans (Complex.abs_re_le_norm ⟨p.1 - 1, p.2⟩)
      · rw [Real.dist_eq, sub_zero] at hp
        exact hp.trans (Complex.abs_im_le_norm ⟨p.1 - 1, p.2⟩)
    rw [hΨ, squashMap_of_norm_ge _ _ hn, hΦ]
    simp only [id_eq]
    rw [show G (T p) = 0 by simp [G, hχ0 (T p) (by linarith)], add_zero,
      Diffeomorph.symm_apply_apply]
  · show T.symm (Φ (Ψ (T _))) = _
    have e : T (1 + w.re / 8, w.im / 8) = (1 / 8 : ℝ) • w := by
      show planeCoords (1 + w.re / 8, w.im / 8) + -1 = _
      exact Complex.ext (by simp [planeCoords]; ring) (by simp [planeCoords]; ring)
    have hz : ‖(l / 8) • squash w‖ ≤ l / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (norm_squash_lt_one w).le
    have e' : planeCoords.symm ((l / 8) • squash w) =
        (l / 8 * (squash w).re, l / 8 * (squash w).im) := by simp [planeCoords]
    have hχ1 : χ ((l / 8) • squash w) = 1 := by
      refine straightCut_of_le ?_
      rw [smul_smul, show 8 / l * (l / 8) = 1 by field_simp, one_smul]
      nlinarith [norm_nonneg (squash w), (norm_squash_lt_one w).le]
    rw [e, hΨ, squashMap_one l hw, hΦ, ← e']
    show T.symm (_ + χ _ • G₀ _) = _
    rw [hχ1, one_smul]
    rw [← T.symm_apply_apply (U _)]
    congr 1
    show _ = planeCoords (U _) + -1
    simp only [G₀, id_eq]
    ring

end HandleCalculus.Cerf

end
