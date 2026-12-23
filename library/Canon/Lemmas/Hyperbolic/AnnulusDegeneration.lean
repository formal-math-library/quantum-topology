/-
Annuli whose closed geodesic shrinks, converging to a cusp.
-/
import Canon.Lemmas.Hyperbolic.ConvexCore
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Annuli degenerating to a cusp

The upper half-plane modulo `z ↦ exp (2 π / N) z`, moved by `z ↦ (2 π / N) z + 1`, tends for
large `N` to the upper half-plane modulo `z ↦ z + 1`.  Here both are presented as `Circle × ℝ` so
that the projections converge uniformly on compact sets.

* `Hyperbolic.AnnulusDegeneration.funnelProj n`: the annulus with a closed geodesic of length
  `2 π / (n + 1)`; its core and the lines in its boundary.
* `Hyperbolic.AnnulusDegeneration.cuspProj`: the annulus with a cusp; horoballs are convex, so its
  closed convex non-empty subsets have no common point.
* `Hyperbolic.AnnulusDegeneration.family`: a continuous family of maps through all of these.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

namespace AnnulusDegeneration

open PlaneConvexity
open Teichmuller (dil dil_smul_coe dil_zpow trans trans_smul_coe trans_zpow)

/-- The first parameter `2 π / (n + 1)` of the `n`-th annulus. -/
def step (n : ℕ) : ℝ := 2 * Real.pi / (n + 1)

theorem step_pos (n : ℕ) : 0 < step n := by
  rw [step]; positivity

theorem tendsto_step : Filter.Tendsto step Filter.atTop (𝓝 0) :=
  (tendsto_const_nhds (x := 2 * Real.pi)).div_atTop
    (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- A projection that presents a space as a quotient of the half-plane still does so after a
Möbius transformation of the half-plane. -/
theorem isUniformization_comp_smul {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)}
    {p : ℍ → S} (h : Teichmuller.IsUniformization Δ p) (g : SL(2, ℝ)) :
    Teichmuller.IsUniformization (Δ.map (MulAut.conj g⁻¹).toMonoidHom) fun z => p (g • z) := by
  obtain ⟨hd, hq, hl, hf⟩ := h
  have hmem : ∀ x : (Δ.map (MulAut.conj g⁻¹).toMonoidHom : Subgroup SL(2, ℝ)),
      g * (x : SL(2, ℝ)) * g⁻¹ ∈ Δ := by
    rintro ⟨_, δ, hδ, rfl⟩
    simpa [mul_assoc] using hδ
  refine ⟨DiscreteTopology.of_continuous_injective (f := fun x => (⟨_, hmem x⟩ : Δ))
    (Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _)
    (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)),
    hq.comp (Homeomorph.smul g : ℍ ≃ₜ ℍ).isQuotientMap,
    hl.comp (Homeomorph.smul g : ℍ ≃ₜ ℍ).isLocalHomeomorph, fun z w => ?_⟩
  rw [hf]
  constructor
  · rintro ⟨δ, hδ, e⟩
    refine ⟨g⁻¹ * δ * g, ⟨δ, hδ, by simp [mul_assoc]⟩, ?_⟩
    rw [mul_smul, mul_smul, e, inv_smul_smul]
  · rintro ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩
    exact ⟨δ, hδ, by simp [mul_smul]⟩

/-! ### The annuli with a closed geodesic -/

/-- The homeomorphism of the line by which the slope is read on the `n`-th annulus. -/
def slopeCoord (n : ℕ) : ℝ ≃ₜ ℝ :=
  (Real.sinhHomeomorph.symm.trans (Homeomorph.neg ℝ)).trans
    (Homeomorph.addLeft (Real.log (2 / step n)))

theorem slopeCoord_apply (n : ℕ) (s : ℝ) :
    slopeCoord n s = Real.log (2 / step n) + -Real.arsinh s := rfl

/-- The height of the core circle of the `n`-th annulus. -/
def height (n : ℕ) : ℝ := Real.log (2 / step n)

theorem slopeCoord_eq_height_iff {n : ℕ} {s : ℝ} : slopeCoord n s = height n ↔ s = 0 := by
  simp [slopeCoord_apply, height]

/-- The projection onto the `n`-th annulus, before it is moved. -/
def annulus (n : ℕ) (z : ℍ) : Circle × ℝ :=
  (Circle.exp ((n + 1) * Real.log ‖(z : ℂ)‖), slopeCoord n (z.re / z.im))

/-- The projection onto the `n`-th annulus is unchanged by the integral powers of its dilation. -/
theorem annulus_smul (n : ℕ) (k : ℤ) (z : ℍ) :
    annulus n (dil (Real.pi / (n + 1)) ^ k • z) = annulus n z := by
  have e : ((dil (Real.pi / (n + 1)) ^ k • z : ℍ) : ℂ) =
      (Real.exp (2 * (k * (Real.pi / (n + 1)))) : ℂ) * z := by rw [dil_zpow, dil_smul_coe]
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨k, ?_⟩) (congrArg (slopeCoord n) ?_)
  · rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 z.ne_zero), Real.log_exp]
    field_simp
    ring
  · rw [← coe_re, ← coe_im, e, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      mul_div_mul_left _ _ (Real.exp_pos _).ne', coe_re, coe_im]

/-- The projection onto the `n`-th annulus presents it as a quotient. -/
theorem isUniformization_annulus (n : ℕ) :
    Teichmuller.IsUniformization (Subgroup.zpowers (dil (Real.pi / (n + 1)))) (annulus n) := by
  have hN : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hlh : IsLocalHomeomorph (annulus n) :=
    (show IsLocalHomeomorph fun q : ℝ × ℝ => (Circle.exp ((n + 1) * q.1), slopeCoord n q.2) from
      ((show IsLocalHomeomorph fun q : ℝ × ℝ => (Circle.exp q.1, q.2) from fun q => by
        obtain ⟨e, he, heq⟩ := isLocalHomeomorph_circleExp q.1
        exact ⟨e.prod (OpenPartialHomeomorph.refl ℝ), ⟨he, trivial⟩, funext fun x =>
          Prod.ext (congrFun heq x.1) rfl⟩).comp
        ((Homeomorph.mulLeft₀ _ hN).prodCongr (slopeCoord n)).isLocalHomeomorph)).comp
      logPolar.isLocalHomeomorph
  have hsurj : Function.Surjective (annulus n) := fun q => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective q.1
    refine ⟨logPolar.symm (t / (n + 1), (slopeCoord n).symm q.2), ?_⟩
    have e := logPolar.apply_symm_apply (t / (n + 1), (slopeCoord n).symm q.2)
    change (Circle.exp ((n + 1) * (logPolar (logPolar.symm _)).1),
      slopeCoord n (logPolar (logPolar.symm _)).2) = q
    rw [e, mul_div_cancel₀ _ hN, ht, Homeomorph.apply_symm_apply]
  refine ⟨Teichmuller.discreteTopology_of_wandering _
      (Teichmuller.dil_wandering _ (by positivity)),
    hlh.isOpenMap.isQuotientMap hlh.continuous hsurj, hlh, fun z w => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h₁.symm
    refine ⟨_, Subgroup.zpow_mem_zpowers _ k, logPolar.injective (Prod.ext ?_ ?_)⟩
    · change Real.log ‖((dil (Real.pi / (n + 1)) ^ k • z : ℍ) : ℂ)‖ = Real.log ‖(w : ℂ)‖
      rw [dil_zpow, dil_smul_coe, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 z.ne_zero), Real.log_exp]
      refine mul_left_cancel₀ hN ?_
      rw [hk]
      field_simp
      ring
    · exact ((slopeCoord n).injective
        (congrArg Prod.snd (annulus_smul n k z))).trans ((slopeCoord n).injective h₂)
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    exact (annulus_smul n k z).symm

/-- A point lies over the core circle exactly when it lies on the imaginary axis. -/
theorem annulus_snd_eq_height_iff {n : ℕ} {z : ℍ} :
    (annulus n z).2 = height n ↔ z.re = 0 := by
  simp [annulus, slopeCoord_eq_height_iff, z.im_ne_zero]

/-- The least closed, convex, non-empty subset of the `n`-th annulus is its core circle. -/
theorem sInter_convex_annulus (n : ℕ) :
    ⋂₀ {C : Set (Circle × ℝ) | IsClosed C ∧ C.Nonempty ∧ ∀ z w u : ℍ, annulus n z ∈ C →
      annulus n w ∈ C → dist z u + dist u w = dist z w → annulus n u ∈ C} =
      {q | q.2 = height n} := by
  refine Set.Subset.antisymm (Set.sInter_subset_of_mem ⟨isClosed_eq continuous_snd
    continuous_const, ⟨(1, height n), rfl⟩, fun z w u hz hw h => ?_⟩) fun q hq C hC => ?_
  · exact annulus_snd_eq_height_iff.2 (re_eq_zero_of_dist_add_dist
      (annulus_snd_eq_height_iff.1 hz) (annulus_snd_eq_height_iff.1 hw) h)
  obtain ⟨-, hq', hl, -⟩ := isUniformization_annulus n
  obtain ⟨z, rfl⟩ := hq'.surjective q
  refine axis_subset_of_dilation (hC.1.preimage hl.continuous) hC.2.2
    (hC.2.1.preimage hq'.surjective) (fun k w hw => ?_) (annulus_snd_eq_height_iff.1 hq)
  rw [Set.mem_preimage, show dil Real.pi ^ k =
    dil (Real.pi / (n + 1)) ^ ((n + 1 : ℕ) * k : ℤ) by
      rw [dil_zpow, dil_zpow]; push_cast; congr 1; field_simp, annulus_smul]
  exact hw

/-- The parametrisations of the core circle in the positive direction. -/
def up (n : ℕ) (a : ℝ) : ℝ → Circle × ℝ := fun t => (Circle.exp ((n + 1) * (t + a)), height n)

/-- The two directions of the core circle differ. -/
theorem up_ne_reverse (n : ℕ) (a b : ℝ) : up n a ≠ fun t => up n b (-t) := by
  intro h
  obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (congrFun h 0))
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1
    (congrArg Prod.fst (congrFun h (Real.pi / (2 * (n + 1)))))
  have e : Real.pi = ((j - i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp at hj
    linear_combination (1 / 2 : ℝ) * hj - hi
  have h2 : ((2 * (j - i) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    refine mul_right_cancel₀ Real.pi_ne_zero ?_
    push_cast at e
    linear_combination -e
  have := Int.cast_injective h2
  omega

/-- The lines over the core circle are its parametrisations in the two directions. -/
theorem lines_over_core (n : ℕ) :
    {γ : ℝ → Circle × ℝ | ∃ c : ℝ → ℍ, Isometry c ∧ γ = annulus n ∘ c ∧
      Set.range γ ⊆ frontier {q : Circle × ℝ | q.2 = height n}} =
      Set.range (up n) ∪ Set.range fun a t => up n a (-t) := by
  have hfr : frontier {q : Circle × ℝ | q.2 = height n} = {q | q.2 = height n} := by
    have e : {q : Circle × ℝ | q.2 = height n} = Set.univ ×ˢ {height n} := by ext; simp
    rw [e, frontier_univ_prod_eq, frontier, closure_singleton, interior_singleton, Set.sdiff_empty]
  have hax : ∀ t : ℝ, annulus n ⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩ =
      (Circle.exp ((n + 1) * t), height n) := fun t => Prod.ext (congrArg Circle.exp (by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [Real.sqrt_mul_self (Real.exp_pos t).le])) (slopeCoord_eq_height_iff.2 (zero_div _))
  ext γ
  simp only [Set.mem_ofPred_eq, hfr]
  constructor
  · rintro ⟨c, hc, rfl, hr⟩
    have h0 : ∀ t, (c t).re = 0 :=
      fun t => annulus_snd_eq_height_iff.1 (hr (Set.mem_range_self t))
    obtain ⟨ε, a, hε, hεa⟩ := exists_axis_parameter hc h0
    have e : annulus n ∘ c = fun t => up n a (ε * t) :=
      funext fun t => Prod.ext (congrArg (fun x => Circle.exp ((n + 1) * x)) (hεa t))
        (hr (Set.mem_range_self t))
    rcases hε with rfl | rfl
    · exact Or.inl ⟨a, e ▸ funext fun t => by rw [one_mul]⟩
    · exact Or.inr ⟨a, e ▸ funext fun t => by rw [neg_one_mul]⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · refine ⟨fun t => ⟨⟨0, Real.exp (t + a)⟩, Real.exp_pos _⟩,
        (isometry_vertical_line 0).comp (Isometry.of_dist_eq fun s t => dist_add_right s t a),
        funext fun t => (hax _).symm, ?_⟩
      rintro _ ⟨t, rfl⟩; rfl
    · refine ⟨fun t => ⟨⟨0, Real.exp (-t + a)⟩, Real.exp_pos _⟩,
        (isometry_vertical_line 0).comp (Isometry.of_dist_eq fun s t =>
          (dist_add_right _ _ a).trans (dist_neg_neg s t)),
        funext fun t => (hax _).symm, ?_⟩
      rintro _ ⟨t, rfl⟩; rfl

/-- The motion `z ↦ step n * z + 1` of the half-plane. -/
def moveTo (n : ℕ) : SL(2, ℝ) := trans 1 * dil (Real.log (step n) / 2)

theorem moveTo_smul_coe (n : ℕ) (z : ℍ) :
    ((moveTo n • z : ℍ) : ℂ) = (step n : ℂ) * z + 1 := by
  rw [moveTo, mul_smul, trans_smul_coe, dil_smul_coe,
    show 2 * (Real.log (step n) / 2) = Real.log (step n) by ring, Real.exp_log (step_pos n)]
  simp

/-- The projection onto the `n`-th annulus. -/
def funnelProj (n : ℕ) (z : ℍ) : Circle × ℝ := annulus n (moveTo n • z)

theorem isUniformization_funnelProj (n : ℕ) :
    ∃ Δ : Subgroup SL(2, ℝ), Teichmuller.IsUniformization Δ (funnelProj n) :=
  ⟨_, isUniformization_comp_smul (isUniformization_annulus n) (moveTo n)⟩

/-! ### The annulus with a cusp -/

/-- The projection onto the annulus with a cusp. -/
def cuspProj (z : ℍ) : Circle × ℝ := (Circle.exp (2 * Real.pi * z.re), Real.log z.im)

/-- The projection onto the annulus with a cusp is unchanged by integral translations. -/
theorem cuspProj_smul (k : ℤ) (z : ℍ) : cuspProj (trans 1 ^ k • z) = cuspProj z := by
  have e : ((trans 1 ^ k • z : ℍ) : ℂ) = (z : ℂ) + ((k : ℝ) : ℂ) := by
    rw [trans_zpow, trans_smul_coe, mul_one]
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨k, ?_⟩) (congrArg Real.log ?_)
  · rw [← coe_re, e, Complex.add_re, Complex.ofReal_re, coe_re]
    ring
  · rw [← coe_im, e, Complex.add_im, Complex.ofReal_im, add_zero, coe_im]

/-- The upper half-plane as the product of the real part and the logarithm of the imaginary
part. -/
def horoCoord : ℍ ≃ₜ ℝ × ℝ where
  toFun z := (z.re, Real.log z.im)
  invFun q := ⟨⟨q.1, Real.exp q.2⟩, Real.exp_pos _⟩
  left_inv z := UpperHalfPlane.ext_re_im rfl (Real.exp_log z.im_pos)
  right_inv _ := Prod.ext rfl (Real.log_exp _)
  continuous_toFun := continuous_re.prodMk (continuous_im.log fun z => z.im_ne_zero)
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.2
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)))

/-- The projection onto the annulus with a cusp presents it as a quotient. -/
theorem isUniformization_cuspProj :
    Teichmuller.IsUniformization (Subgroup.zpowers (trans 1)) cuspProj := by
  have h2 : 2 * Real.pi ≠ 0 := by positivity
  have hlh : IsLocalHomeomorph cuspProj :=
    (show IsLocalHomeomorph fun q : ℝ × ℝ => (Circle.exp (2 * Real.pi * q.1), q.2) from
      ((show IsLocalHomeomorph fun q : ℝ × ℝ => (Circle.exp q.1, q.2) from fun q => by
        obtain ⟨e, he, heq⟩ := isLocalHomeomorph_circleExp q.1
        exact ⟨e.prod (OpenPartialHomeomorph.refl ℝ), ⟨he, trivial⟩, funext fun x =>
          Prod.ext (congrFun heq x.1) rfl⟩).comp
        ((Homeomorph.mulLeft₀ _ h2).prodCongr (Homeomorph.refl ℝ)).isLocalHomeomorph)).comp
      horoCoord.isLocalHomeomorph
  have hsurj : Function.Surjective cuspProj := fun q => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective q.1
    refine ⟨horoCoord.symm (t / (2 * Real.pi), q.2), Prod.ext ?_ (Real.log_exp _)⟩
    change Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) = q.1
    rw [mul_div_cancel₀ _ h2, ht]
  refine ⟨Teichmuller.discreteTopology_of_wandering _ Teichmuller.trans_wandering,
    hlh.isOpenMap.isQuotientMap hlh.continuous hsurj, hlh, fun z w => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h₁.symm
    refine ⟨_, Subgroup.zpow_mem_zpowers _ k, horoCoord.injective (Prod.ext ?_ ?_)⟩
    · change (trans 1 ^ k • z).re = w.re
      rw [← coe_re, trans_zpow, trans_smul_coe, mul_one, Complex.add_re, Complex.ofReal_re, coe_re]
      refine mul_left_cancel₀ h2 ?_
      rw [hk]
      ring
    · exact (congrArg Prod.snd (cuspProj_smul k z)).trans h₂
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    exact (cuspProj_smul k z).symm

/-- Horoballs are convex: a point between two points is no lower than the lower of them. -/
theorem le_im_of_dist_add_dist {z w u : ℍ} {h : ℝ} (hz : h ≤ z.im) (hw : h ≤ w.im)
    (hd : dist z u + dist u w = dist z w) : h ≤ u.im := by
  by_contra! hlt
  have hh : 0 < h := u.im_pos.trans hlt
  set v : ℍ := ⟨⟨u.re, h⟩, hh⟩
  have key : ∀ a : ℍ, h ≤ a.im → dist a v < dist a u := by
    intro a ha
    rw [← Real.cosh_strictMonoOn.lt_iff_lt (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 dist_nonneg),
      cosh_dist', cosh_dist']
    change ((a.re - u.re) ^ 2 + a.im ^ 2 + h ^ 2) / (2 * a.im * h) <
      ((a.re - u.re) ^ 2 + a.im ^ 2 + u.im ^ 2) / (2 * a.im * u.im)
    have ha' := a.im_pos
    have hu' := u.im_pos
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos ha' (sub_pos.2 hlt)) (sub_pos.2 (show u.im * h < a.im ^ 2 by
      nlinarith)), mul_nonneg (mul_nonneg ha'.le (sub_nonneg.2 hlt.le)) (sq_nonneg (a.re - u.re))]
  have h₁ := key z hz
  have h₂ := key w hw
  rw [dist_comm u w] at hd
  linarith [dist_triangle_right z w v]

/-- The closed, convex, non-empty subsets of the annulus with a cusp have no common point. -/
theorem sInter_convex_cuspProj :
    ⋂₀ {C : Set (Circle × ℝ) | IsClosed C ∧ C.Nonempty ∧ ∀ z w u : ℍ, cuspProj z ∈ C →
      cuspProj w ∈ C → dist z u + dist u w = dist z w → cuspProj u ∈ C} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun q hq => ?_
  have h := hq {p | q.2 + 1 ≤ p.2} ⟨isClosed_le continuous_const continuous_snd,
    ⟨(1, q.2 + 1), le_refl (q.2 + 1)⟩, fun z w u hz hw hd => ?_⟩
  · exact absurd (show q.2 + 1 ≤ q.2 from h) (by linarith)
  · change q.2 + 1 ≤ Real.log u.im
    rw [Real.le_log_iff_exp_le u.im_pos]
    exact le_im_of_dist_add_dist ((Real.le_log_iff_exp_le z.im_pos).1 hz)
      ((Real.le_log_iff_exp_le w.im_pos).1 hw) hd

/-! ### The continuous family -/

/-- The square of the absolute value of `ε z + 1`. -/
def sqAbs (q : ℝ × ℍ) : ℝ := (q.1 * q.2.re + 1) ^ 2 + (q.1 * q.2.im) ^ 2

theorem sqAbs_pos (q : ℝ × ℍ) : 0 < sqAbs q := by
  rcases eq_or_ne q.1 0 with h | h
  · simp [sqAbs, h]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero h q.2.im_ne_zero))

theorem denom_pos (q : ℝ × ℍ) : 0 < q.1 * q.2.re + 1 + √(sqAbs q) := by
  rcases eq_or_ne q.1 0 with h | h
  · rw [sqAbs, h]; norm_num
  · have hlt : |q.1 * q.2.re + 1| < √(sqAbs q) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [sq_abs, sqAbs]
      linarith [sq_pos_of_ne_zero (mul_ne_zero h q.2.im_ne_zero)]
    linarith [neg_abs_le (q.1 * q.2.re + 1)]

/-- The maps to the annulus at the parameter `ε`, written so that `ε = 0` is allowed. -/
def family (q : ℝ × ℍ) : Circle × ℝ :=
  (Circle.exp (Real.pi * ((2 * q.2.re + q.1 * (q.2.re ^ 2 + q.2.im ^ 2)) *
      dslope Real.log 1 (sqAbs q))),
    Real.log (2 * q.2.im) - Real.log (q.1 * q.2.re + 1 + √(sqAbs q)))

theorem continuous_family : Continuous family := by
  have hS : Continuous sqAbs := by unfold sqAbs; fun_prop
  have hD : Continuous fun q => dslope Real.log 1 (sqAbs q) :=
    ((continuousOn_dslope (Ioi_mem_nhds one_pos)).2
      ⟨Real.continuousOn_log.mono fun x (hx : (0 : ℝ) < x) => hx.ne',
        Real.differentiableAt_log one_ne_zero⟩).comp_continuous hS sqAbs_pos
  refine Continuous.prodMk (by fun_prop) (Continuous.sub ?_ ?_)
  · exact (continuous_const.mul (continuous_im.comp continuous_snd)).log
      fun q => (mul_pos two_pos q.2.im_pos).ne'
  · exact (by fun_prop : Continuous fun q : ℝ × ℍ => q.1 * q.2.re + 1 + √(sqAbs q)).log
      fun q => (denom_pos q).ne'

theorem family_zero (z : ℍ) : family (0, z) = cuspProj z := by
  refine Prod.ext (congrArg Circle.exp ?_) ?_
  · simp [sqAbs, Real.deriv_log]
    ring
  · simp [family, cuspProj, sqAbs, Real.log_mul two_ne_zero z.im_ne_zero,
      show (1 : ℝ) + 1 = 2 by norm_num]

theorem family_step (n : ℕ) (z : ℍ) : family (step n, z) = funnelProj n z := by
  have hε := step_pos n
  have hy := z.im_pos
  have hre : (moveTo n • z).re = step n * z.re + 1 := by
    rw [← coe_re, moveTo_smul_coe]; simp
  have him : (moveTo n • z).im = step n * z.im := by
    rw [← coe_im, moveTo_smul_coe]; simp
  have hnorm : ‖((moveTo n • z : ℍ) : ℂ)‖ = √(sqAbs (step n, z)) := by
    rw [Complex.norm_def, Complex.normSq_apply, coe_re, coe_im, hre, him, sqAbs]
    ring_nf
  refine Prod.ext (congrArg Circle.exp ?_) ?_
  · rw [hnorm, Real.log_sqrt (sqAbs_pos _).le]
    have h := sub_smul_dslope Real.log 1 (sqAbs (step n, z))
    rw [Real.log_one, sub_zero, smul_eq_mul] at h
    rw [← h, sqAbs, step]
    field_simp
    ring
  · change Real.log (2 * z.im) - Real.log (step n * z.re + 1 + √(sqAbs (step n, z))) =
      Real.log (2 / step n) + -Real.log _
    have hd := denom_pos (step n, z)
    rw [hre, him, ← sub_eq_add_neg]
    have e : (step n * z.re + 1) / (step n * z.im) +
        √(1 + ((step n * z.re + 1) / (step n * z.im)) ^ 2) =
        (step n * z.re + 1 + √(sqAbs (step n, z))) / (step n * z.im) := by
      rw [show 1 + ((step n * z.re + 1) / (step n * z.im)) ^ 2 =
        sqAbs (step n, z) / (step n * z.im) ^ 2 by rw [sqAbs]; field_simp; ring,
        Real.sqrt_div (sqAbs_pos _).le, Real.sqrt_sq (by positivity), ← add_div]
    rw [e, Real.log_div hd.ne' (by positivity), Real.log_div two_ne_zero hε.ne',
      Real.log_mul two_ne_zero hy.ne', Real.log_mul hε.ne' hy.ne']
    ring

end AnnulusDegeneration

end Hyperbolic

end
