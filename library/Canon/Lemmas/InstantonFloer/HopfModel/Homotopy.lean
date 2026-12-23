/-
The holonomy of the Hopf model along homotopies of loops, and around a standard loop that links
the arc.
-/
import Canon.Lemmas.InstantonFloer.HopfModel.Holonomy

/-!
# Homotopies of loops and the standard loop around the arc

The real part of the holonomy of `SingularInstanton.hopfModel` depends continuously on a loop in
the space of continuously differentiable loops and takes only the values `0`, `1`, `-1`, so it is
constant along homotopies.  Around the loop `(1, cos τ, 1, ± sin τ)`, radially projected to the
sphere, only one of the two abelian pieces acts at each time, and the four quarter turns multiply
to the commutator `-1` of `i` and `j`.
-/

open scoped Quaternion ContDiff Topology Real
open Metric Filter

noncomputable section

namespace SingularInstanton

/-- The radial projection of a point over the domain lies in the complement. -/
theorem normalize_mem_complement {x : ℍ[ℝ]} (hx : coordPair x ∈ twoCone) :
    ‖x‖⁻¹ • x ∈ greatHopf.complement := by
  have hx0 : x ≠ 0 := fun h => hx.1 (by rw [h, map_zero, Prod.fst_zero])
  refine mem_complement_greatHopf_iff.2 ⟨norm_smul_inv_norm hx0, ?_⟩
  rw [map_smul]
  exact smul_mem_twoCone (inv_pos.2 (norm_pos_iff.2 hx0)) hx

/-- The radial projection of a periodic curve over the domain is a loop. -/
theorem isHopfLoop_normalize {x : ℝ → ℍ[ℝ]} (hx : ContDiff ℝ 1 x)
    (hper : Function.Periodic x (2 * π)) (hmem : ∀ τ, coordPair (x τ) ∈ twoCone) :
    IsHopfLoop fun τ => ‖x τ‖⁻¹ • x τ := by
  have h0 : ∀ τ, x τ ≠ 0 := fun τ h => (hmem τ).1 (by rw [h, map_zero, Prod.fst_zero])
  exact ⟨((hx.norm ℝ h0).inv fun τ => norm_ne_zero_iff.2 (h0 τ)).smul hx,
    fun τ => by simp only [hper τ], fun τ => normalize_mem_complement (hmem τ)⟩

/-- The real part of the holonomy is the same at the two ends of a homotopy of loops. -/
theorem re_holonomyAround_eq_of_homotopy {x : ℝ × ℝ → ℍ[ℝ]} (hx : ContDiff ℝ 1 x)
    (hper : ∀ s τ, x (s, τ + 2 * π) = x (s, τ))
    (hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ τ, coordPair (x (s, τ)) ∈ twoCone) :
    (holonomyAround hopfModel fun τ => ‖x (0, τ)‖⁻¹ • x (0, τ)).re =
      (holonomyAround hopfModel fun τ => ‖x (1, τ)‖⁻¹ • x (1, τ)).re := by
  set Y := Set.Icc (0 : ℝ) 1
  let X : ℝ × ℝ → ℍ[ℝ] := fun p => ‖x p‖⁻¹ • x p
  let c : Y → ℝ → ℍ[ℝ] := fun y τ => X (y.1, τ)
  have hloop : ∀ y : Y, IsHopfLoop (c y) := fun y =>
    isHopfLoop_normalize (hx.comp (contDiff_const.prodMk contDiff_id)) (hper y.1) (hmem y.1 y.2)
  have hX : ∀ p : ℝ × Y, ContDiffAt ℝ 1 X (p.2.1, p.1) := fun p => by
    have h0 : x (p.2.1, p.1) ≠ 0 := fun h =>
      (hmem _ p.2.2 p.1).1 (by rw [h, map_zero, Prod.fst_zero])
    exact ((hx.contDiffAt.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul hx.contDiffAt
  have hι : Continuous fun p : ℝ × Y => ((p.2 : ℝ), p.1) :=
    (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  have hcc : Continuous fun p : ℝ × Y => c p.2 p.1 :=
    continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (f := fun p : ℝ × Y => ((p.2 : ℝ), p.1)) (hX p).continuousAt hι.continuousAt
  have hd : ∀ p : ℝ × Y, deriv (c p.2) p.1 = fderiv ℝ X (p.2.1, p.1) (0, 1) := fun p =>
    (((hX p).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_const p.1 (p.2.1)).prodMk (hasDerivAt_id p.1))).deriv
  have hvc : Continuous fun p : ℝ × Y => deriv (c p.2) p.1 := by
    simp only [hd]
    refine (continuous_iff_continuousAt.2 fun p => ?_).clm_apply continuous_const
    exact ContinuousAt.comp (f := fun p : ℝ × Y => ((p.2 : ℝ), p.1))
      ((hX p).fderiv_right (m := 0) (by simp)).continuousAt hι.continuousAt
  let γ : ℝ → Y → ℍ[ℝ] := fun τ y => alongCurve hopfModel (c y) τ
  have hα : ∀ T : ℍ[ℝ] →L[ℝ] ℂ × ℂ, (∀ p : ℝ × Y, T (c p.2 p.1) ∈ twoCone) →
      Continuous fun p : ℝ × Y => potentialForm (T (c p.2 p.1)) (T (deriv (c p.2) p.1)) :=
    fun T hT => (continuous_iff_continuousAt.2 fun p => ContinuousAt.comp
      (f := fun p : ℝ × Y => T (c p.2 p.1)) (contDiffAt_potentialForm (hT p)).continuousAt
        (T.continuous.comp hcc).continuousAt).clm_apply (T.continuous.comp hvc)
  have hγ : Continuous γ.uncurry := by
    rw [show γ.uncurry = fun p : ℝ × Y => alongCurve hopfModel (c p.2) p.1 from rfl]
    simp only [(hloop _).alongCurve_hopfModel]
    exact ((continuous_const.mul (hα _ fun p => ((hloop p.2).coord_mem p.1).1)).smul
      continuous_const).add
        ((continuous_const.mul (hα _ fun p => ((hloop p.2).coord_mem p.1).2)).smul continuous_const)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
    (isCompact_univ (X := Y))).exists_bound_of_continuousOn hγ.continuousOn
  have hM' : ∀ τ y, ‖γ τ y‖ ≤ M := fun τ y => by
    have hp : Function.Periodic (fun t => γ t y) (2 * π) := fun t => by
      have hpd : deriv (c y) (t + 2 * π) = deriv (c y) t := by
        conv_rhs => rw [show c y = fun t => c y (t + 2 * π) from (funext (hloop y).periodic).symm]
        rw [deriv_comp_add_const]
      simp only [γ, alongCurve, hpd, (hloop y).periodic t]
    obtain ⟨t, ht, e⟩ := hp.exists_mem_Ico₀ (by positivity) τ
    rw [show γ τ y = γ t y from e]
    exact hM (t, y) ⟨Set.Ico_subset_Icc_self ht, trivial⟩
  have hhol : ∀ y : Y, holonomyAround hopfModel (c y) = seriesTransport γ 1 (2 * π) y := fun y =>
    holonomyAround_eq_of_solution (u := fun t => seriesTransport γ 1 t y) (fun t _ => hM' t y)
      (seriesTransport_zero _ _) fun t => by
      have h := hasDerivAt_seriesTransport hγ (fun t => hM' t y) 1 t
      rwa [one_smul] at h
  have hc : Continuous fun y : Y => (holonomyAround hopfModel (c y)).re := by
    simp only [hhol]
    exact Quaternion.continuous_re.comp ((continuous_seriesTransport_one hγ hM').comp
      (continuous_const.prodMk continuous_id))
  have hpre : IsPreconnected (Set.univ : Set Y) :=
    (isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc).isPreconnected_univ
  exact hpre.constant_of_mapsTo (Set.toFinite ({0, 1, -1} : Set ℝ)).isDiscrete hc.continuousOn
    (fun y _ => re_holonomyAround_mem (hloop y)) (x := ⟨0, le_rfl, zero_le_one⟩)
    (y := ⟨1, zero_le_one, le_rfl⟩) trivial trivial

/-! ### The standard loop around the arc -/

/-- The sine of the argument does not change under positive dilations. -/
theorem sineArg_smul {k : ℝ} (hk : 0 < k) (w : ℂ) : sineArg (k • w) = sineArg w := by
  rw [sineArg, sineArg, Complex.smul_im, norm_smul, Real.norm_eq_abs, abs_of_pos hk, smul_eq_mul,
    mul_div_mul_left _ _ hk.ne']

/-- Where the sine of the argument exceeds one half in absolute value, the potential is the
step. -/
theorem potential_eq_step {p : ℂ × ℂ} (h : 1 / 2 < |sineArg p.2|) :
    potential p = if 0 ≤ p.2.im then 1 else 0 :=
  if_neg fun e => by linarith [e.2, (bandWidth_mem p.1).2]

/-- A number `1 + i y` with `2 y² ≥ 1` has argument of sine more than one half in absolute
value. -/
theorem half_lt_abs_sineArg {y : ℝ} (hy : 1 / 2 ≤ y ^ 2) : 1 / 2 < |sineArg ⟨1, y⟩| := by
  have hn : (0 : ℝ) < ‖(⟨1, y⟩ : ℂ)‖ := norm_pos_iff.2 fun h => one_ne_zero (congrArg Complex.re h)
  rw [sineArg, abs_div, abs_norm, lt_div_iff₀ hn, Complex.norm_eq_sqrt_sq_add_sq,
    show (1 / 2 : ℝ) * √((1 : ℝ) ^ 2 + y ^ 2) = √((1 / 4) * (1 ^ 2 + y ^ 2)) by
      rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- The components of the imaginary units. -/
theorem imUnit_coords :
    ((imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0) ∧
      ((imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0) ∧
        (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The curve `τ ↦ (1, cos τ, 1, σ sin τ)`. -/
def arcLoop (σ τ : ℝ) : ℍ[ℝ] :=
  (1 : ℝ) • (1 : ℍ[ℝ]) + Real.cos τ • imUnit 0 + (1 : ℝ) • imUnit 1 + (σ * Real.sin τ) • imUnit 2

/-- The coordinates of the standard curve. -/
theorem coordPair_arcLoop (σ τ : ℝ) :
    coordPair (arcLoop σ τ) = (⟨1, Real.cos τ⟩, ⟨1, σ * Real.sin τ⟩) := by
  simp [coordPair_apply, coordOne_apply, coordTwo_apply, arcLoop, imUnit_coords, re_imUnit]

/-- On an interval where the value of the model is that of one piece, a solution of the transport
equation is multiplied by the power of the increase of the lift. -/
theorem transport_step {c v : ℝ → ℍ[ℝ]} (hc : IsHopfLoop c)
    (hv : ∀ t, HasDerivAt v (-(alongCurve hopfModel c t) * v t) t) {T : ℍ[ℝ] →L[ℝ] ℂ × ℂ}
    (hT : ∀ t, T (c t) ∈ twoCone) (e : Fin 3) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, alongCurve hopfModel c t =
      (π / 2 * potentialForm (T (c t)) (T (deriv c t))) • imUnit e) :
    v b = quarterTurn (imUnit e) (potentialLift T c b - potentialLift T c a) * v a := by
  let w : ℝ → ℍ[ℝ] := fun t => quarterTurn (imUnit e) (potentialLift T c t)
  have hg : ∀ t ∈ Set.Icc a b, HasDerivAt (fun t => star (w t) * v t) 0 t := fun t ht => by
    refine ((hasDerivAt_star (hasDerivAt_quarterTurn e (hasDerivAt_potentialLift hc hT t))).mul
      (hv t)).congr_deriv ?_
    have hre : ((π / 2 * potentialForm (T (c t)) (T (deriv c t))) • imUnit e).re = 0 := by
      rw [Quaternion.re_smul, re_imUnit, smul_zero]
    rw [h t ht, star_mul, star_neg, Quaternion.star_eq_neg.2 hre, neg_neg,
      mul_assoc, neg_mul, mul_neg, add_neg_cancel]
  have hconst : star (w b) * v b = star (w a) * v a :=
    constant_of_has_deriv_right_zero (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) b ⟨hab, le_rfl⟩
  have h1 : w b * (star (w b) * v b) = v b := by
    rw [← mul_assoc, mul_eq_one_symm (star_quarterTurn_mul e _), one_mul]
  rw [← h1, hconst, ← mul_assoc]
  simp only [w, star_quarterTurn, quarterTurn_mul, sub_eq_add_neg]

/-- Around the standard loop that links the arc the holonomy has real part `-1`. -/
theorem re_holonomyAround_arcLoop {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (holonomyAround hopfModel fun τ => ‖arcLoop σ τ‖⁻¹ • arcLoop σ τ).re = -1 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hmem : ∀ τ, coordPair (arcLoop σ τ) ∈ twoCone := fun τ => by
    rw [coordPair_arcLoop]
    refine ⟨fun h => one_ne_zero (congrArg Complex.re h),
      fun h => one_ne_zero (congrArg Complex.re h), ?_⟩
    by_cases h : Real.cos τ = 0
    · refine Or.inr (Or.inr (Or.inl ?_))
      have hs : Real.sin τ ≠ 0 := fun hs => by
        have := Real.sin_sq_add_cos_sq τ
        rw [h, hs] at this
        norm_num at this
      rcases hσ with rfl | rfl <;> simpa using hs
    · exact Or.inl h
  set c : ℝ → ℍ[ℝ] := fun τ => ‖arcLoop σ τ‖⁻¹ • arcLoop σ τ with hcdef
  have hc : IsHopfLoop c := isHopfLoop_normalize (by unfold arcLoop; fun_prop)
    (fun τ => by simp only [arcLoop, Real.cos_add_two_pi, Real.sin_add_two_pi]) hmem
  have hk : ∀ τ, 0 < ‖arcLoop σ τ‖⁻¹ := fun τ =>
    inv_pos.2 (norm_pos_iff.2 fun h => (hmem τ).1 (by rw [h, map_zero, Prod.fst_zero]))
  have hcoord : ∀ τ, coordPair (c τ) = ‖arcLoop σ τ‖⁻¹ • coordPair (arcLoop σ τ) := fun τ => by
    rw [hcdef, map_smul]
  have hP1 : ∀ τ, (coordPair (c τ)).2 = ‖arcLoop σ τ‖⁻¹ • (⟨1, σ * Real.sin τ⟩ : ℂ) := fun τ => by
    rw [hcoord, coordPair_arcLoop]
    rfl
  have hP2 : ∀ τ, (coordPairSwap (c τ)).2 = ‖arcLoop σ τ‖⁻¹ • (⟨1, Real.cos τ⟩ : ℂ) := fun τ => by
    rw [show (coordPairSwap (c τ)).2 = (coordPair (c τ)).1 from rfl, hcoord, coordPair_arcLoop]
    rfl
  have hT1 := fun τ => (hc.coord_mem τ).1
  have hT2 := fun τ => (hc.coord_mem τ).2
  -- the lifts are the potentials, as both second coordinates have positive real part
  have hlift : ∀ {T : ℍ[ℝ] →L[ℝ] ℂ × ℂ}, (∀ τ, T (c τ) ∈ twoCone) → (∀ τ, 0 < (T (c τ)).2.re) →
      ∀ τ, potentialLift T c τ = potential (T (c τ)) := fun {T} hT hre τ => by
    have hd : ∀ t, HasDerivAt (fun t => potentialLift T c t - potential (T (c t))) 0 t :=
        fun t => by
      have h2 := ((contDiffAt_potential (hT t) (hre t)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t
        (T.hasFDerivAt.comp_hasDerivAt t ((hc.contDiff.differentiable (by simp)) t).hasDerivAt)
      refine ((hasDerivAt_potentialLift hc hT t).sub h2).congr_deriv ?_
      rw [potentialForm, if_pos (hre t), sub_self]
    have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) τ 0
    simpa [potentialLift, sub_eq_zero] using h
  have hre1 : ∀ τ, 0 < (coordPair (c τ)).2.re := fun τ => by
    rw [hP1, Complex.smul_re]
    simpa using hk τ
  have hre2 : ∀ τ, 0 < (coordPairSwap (c τ)).2.re := fun τ => by
    rw [hP2, Complex.smul_re]
    simpa using hk τ
  have hone : ∀ t, 0 ≤ Real.cos (2 * t) → alongCurve hopfModel c t =
      (π / 2 * potentialForm (coordPair (c t)) (coordPair (deriv c t))) • imUnit 1 := fun t ht => by
    have hoff : OffBand (coordPairSwap (c t)) := Or.inr <| by
      rw [hP2, sineArg_smul (hk t)]
      linarith [(bandWidth_mem (coordPairSwap (c t)).1).2,
        half_lt_abs_sineArg (y := Real.cos t) (by rw [Real.cos_sq]; linarith)]
    rw [hc.alongCurve_hopfModel, (hoff.eventually (hT2 t)).self_of_nhds.2]
    simp
  have htwo : ∀ t, Real.cos (2 * t) ≤ 0 → alongCurve hopfModel c t =
      (π / 2 * potentialForm (coordPairSwap (c t)) (coordPairSwap (deriv c t))) • imUnit 0 :=
    fun t ht => by
    have hoff : OffBand (coordPair (c t)) := Or.inr <| by
      rw [hP1, sineArg_smul (hk t)]
      linarith [(bandWidth_mem (coordPair (c t)).1).2, half_lt_abs_sineArg (y := σ * Real.sin t)
        (by rw [mul_pow, hσ2, Real.sin_sq_eq_half_sub]; linarith)]
    rw [hc.alongCurve_hopfModel, (hoff.eventually (hT1 t)).self_of_nhds.2]
    simp
  obtain ⟨hcont, M, hM⟩ := hc.alongCurve_bounded
  let β : ℝ → Unit → ℍ[ℝ] := fun t _ => alongCurve hopfModel c t
  let v : ℝ → ℍ[ℝ] := fun t => seriesTransport β 1 t ()
  have hv : ∀ t, HasDerivAt v (-(alongCurve hopfModel c t) * v t) t := fun t => by
    have h := hasDerivAt_seriesTransport (γ := β) (hcont.comp continuous_fst) (y := ()) hM 1 t
    rwa [one_smul] at h
  have hv0 : v 0 = 1 := seriesTransport_zero _ _
  have hhol : holonomyAround hopfModel c = v (2 * π) :=
    holonomyAround_eq_of_solution (fun t _ => hM t) hv0 hv
  have hπ := Real.pi_pos
  have hpos : ∀ (t : ℝ) (k : ℤ), |t - k * π| ≤ π / 4 → 0 ≤ Real.cos (2 * t) := fun t k ht => by
    rw [show 2 * t = 2 * (t - k * π) + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
    rw [abs_le] at ht
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hneg : ∀ (t : ℝ) (k : ℤ), |t - π / 2 - k * π| ≤ π / 4 → Real.cos (2 * t) ≤ 0 :=
      fun t k ht => by
    rw [show 2 * t = 2 * (t - k * π) + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
    rw [abs_le] at ht
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have s1 := transport_step hc hv hT1 1 (show (0 : ℝ) ≤ π / 4 by positivity) fun t ht =>
    hone t (hpos t 0 (by rw [abs_le]; push_cast; constructor <;> linarith [ht.1, ht.2]))
  have s2 := transport_step hc hv hT2 0 (show π / 4 ≤ 3 * π / 4 by linarith) fun t ht =>
    htwo t (hneg t 0 (by rw [abs_le]; push_cast; constructor <;> linarith [ht.1, ht.2]))
  have s3 := transport_step hc hv hT1 1 (show 3 * π / 4 ≤ 5 * π / 4 by linarith) fun t ht =>
    hone t (hpos t 1 (by rw [abs_le]; push_cast; constructor <;> linarith [ht.1, ht.2]))
  have s4 := transport_step hc hv hT2 0 (show 5 * π / 4 ≤ 7 * π / 4 by linarith) fun t ht =>
    htwo t (hneg t 1 (by rw [abs_le]; push_cast; constructor <;> linarith [ht.1, ht.2]))
  have s5 := transport_step hc hv hT1 1 (show 7 * π / 4 ≤ 2 * π by linarith) fun t ht =>
    hone t (hpos t 2 (by rw [abs_le]; push_cast; constructor <;> linarith [ht.1, ht.2]))
  -- the values of the lifts at the four times at which both pieces vanish
  set r : ℝ := √2 / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr2 : 1 / 2 ≤ r ^ 2 := by
    rw [hr, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hval : ∀ (t cs sn : ℝ), Real.cos t = cs → Real.sin t = sn → (cs = r ∨ cs = -r) →
      (sn = r ∨ sn = -r) → potentialLift coordPair c t = (if 0 ≤ σ * sn then 1 else 0) ∧
        potentialLift coordPairSwap c t = (if 0 ≤ cs then 1 else 0) := by
    intro t cs sn hcs hsn h1 h2
    rw [hlift hT1 hre1, hlift hT2 hre2]
    constructor
    · rw [potential_eq_step (by
          rw [hP1, sineArg_smul (hk t), hsn]
          exact half_lt_abs_sineArg
            (by rcases h2 with rfl | rfl <;> simpa [mul_pow, hσ2] using hr2)),
        hP1, hsn, Complex.smul_im, smul_eq_mul]
      simp only [mul_nonneg_iff_of_pos_left (hk t)]
    · rw [potential_eq_step (by
          rw [hP2, sineArg_smul (hk t), hcs]
          exact half_lt_abs_sineArg (by rcases h1 with rfl | rfl <;> simpa using hr2)),
        hP2, hcs, Complex.smul_im, smul_eq_mul]
      simp only [mul_nonneg_iff_of_pos_left (hk t)]
  have e3 : 3 * π / 4 = π - π / 4 := by ring
  have e5 : 5 * π / 4 = π / 4 + π := by ring
  have e7 : 7 * π / 4 = -(π / 4) + 2 * π := by ring
  obtain ⟨p1, q1⟩ := hval (π / 4) r r (by rw [Real.cos_pi_div_four]) (by rw [Real.sin_pi_div_four])
    (Or.inl rfl) (Or.inl rfl)
  obtain ⟨p3, q3⟩ := hval (3 * π / 4) (-r) r (by rw [e3, Real.cos_pi_sub, Real.cos_pi_div_four])
    (by rw [e3, Real.sin_pi_sub, Real.sin_pi_div_four]) (Or.inr rfl) (Or.inl rfl)
  obtain ⟨p5, q5⟩ := hval (5 * π / 4) (-r) (-r) (by rw [e5, Real.cos_add_pi, Real.cos_pi_div_four])
    (by rw [e5, Real.sin_add_pi, Real.sin_pi_div_four]) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨p7, q7⟩ := hval (7 * π / 4) r (-r)
    (by rw [e7, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_four])
    (by rw [e7, Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_four]) (Or.inl rfl) (Or.inr rfl)
  have hp2 : potentialLift coordPair c (2 * π) = potentialLift coordPair c 0 := by
    rw [hlift hT1 hre1, hlift hT1 hre1, hc.periodic.eq]
  rw [hhol, s5, s4, s3, s2, s1, hv0, mul_one, p1, p3, p5, p7, q1, q3, q5, q7, hp2, re_mul_comm,
    mul_assoc, mul_assoc, mul_assoc, quarterTurn_mul]
  have hrn : ¬ (0 : ℝ) ≤ -r := by linarith
  rcases hσ with rfl | rfl <;>
    simp [hr0.le, hrn, quarterTurn, Quaternion.re_mul, imUnit_coords, re_imUnit]
  all_goals ring_nf
  all_goals norm_num [show π * (-1 / 2) = -(π / 2) by ring, show π * (1 / 2) = π / 2 by ring]

end SingularInstanton
