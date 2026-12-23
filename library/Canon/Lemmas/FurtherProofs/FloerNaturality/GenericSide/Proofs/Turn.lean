/-
Turning the orbits of the spines at a minimum.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.GenericSide.Proofs.Rays
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Turning the spines at a minimum

In a linear chart at a minimum the orbits are rays. A field which is changed by a shear between two
spheres around the minimum has other rays in the spines than those given.

## Main results

* `FurtherProofs.FloerNaturality.exists_turned`: the changed field.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open Canon HandleCalculus FurtherTheory.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point `y` moved along `b` by as much as `η` and the functional `ℓ` say. -/
def sheared (ℓ : E3 →L[ℝ] ℝ) (b : E3) (η : ℝ → ℝ) (s : ℝ) (y : E3) : E3 :=
  y + (s * η (ℓ y ^ 2) * ℓ y) • b

/-- The field which has to be added to the radial one for the sheared rays to be orbits. -/
def shearField (ℓ : E3 →L[ℝ] ℝ) (b : E3) (η : ℝ → ℝ) (y : E3) : E3 :=
  (2 * deriv η (ℓ y ^ 2) * ℓ y ^ 3) • b

variable {ℓ : E3 →L[ℝ] ℝ} {b : E3} {η : ℝ → ℝ}

theorem apply_sheared (hb : ℓ b = 0) (s : ℝ) (y : E3) : ℓ (sheared ℓ b η s y) = ℓ y := by
  simp [sheared, hb]

theorem continuous_sheared (hη : ContDiff ℝ ∞ η) :
    Continuous fun q : ℝ × E3 => sheared ℓ b η q.1 q.2 := by
  have := hη.continuous
  unfold sheared
  fun_prop

theorem contDiff_shearField (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (shearField ℓ b η) :=
  ((contDiff_const.mul ((contDiff_infty_iff_deriv.1 hη).2.comp (ℓ.contDiff.pow 2))).mul
    (ℓ.contDiff.pow 3)).smul contDiff_const

theorem hasDerivAt_sheared (hb : ℓ b = 0) (hη : ContDiff ℝ ∞ η) (s : ℝ) (y : E3) (t : ℝ) :
    HasDerivAt (fun t => sheared ℓ b η s (exp t • y)) (sheared ℓ b η s (exp t • y) +
      s • shearField ℓ b η (sheared ℓ b η s (exp t • y))) t := by
  have h1 : HasDerivAt (fun t => exp t * ℓ y) (exp t * ℓ y) t := (hasDerivAt_exp t).mul_const _
  have h2 : HasDerivAt η (deriv η ((exp t * ℓ y) ^ 2)) ((exp t * ℓ y) ^ 2) :=
    (hη.differentiable (by simp)).differentiableAt.hasDerivAt
  have h3 := (((h2.comp t (h1.pow 2)).const_mul s).mul h1).smul_const b
  have h4 := ((hasDerivAt_exp t).smul_const y).add h3
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => by simp [sheared])
  rw [shearField, apply_sheared hb]
  simp only [sheared, map_smul, smul_eq_mul, smul_smul, add_assoc, ← add_smul]
  congr 2
  simp
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {f : M → ℝ} {X : M → E3} {φ : ℝ → M → M} {p : M} {e : OpenPartialHomeomorph M E3} {r : ℝ}

/-- **Turning the spines at a minimum.** -/
theorem exists_turned (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X) (he : IsLinearChart X p 0 e) (hr0 : 0 < r) (hr : coordBox r ⊆ e.target)
    (hfr : ∀ y ∈ coordBox r, f (e.symm y) < 0) {D : Set E3} (hD : D.Finite)
    (hD0 : ∀ u ∈ D, u ≠ 0 ∧ u ∈ coordBox (r / 4))
    (hDφ : ∀ y ∈ coordBox r, y ≠ 0 → e.symm y ∈ spines φ f → ∃ u ∈ D, ∃ c : ℝ, y = c • u)
    {E : Set M} (hE : IsClosed E) (hpE : p ∈ E)
    (hDE : ∀ u ∈ D, ∀ c ∈ Ioc (0 : ℝ) 2, e.symm (c • u) ∉ E) :
    ∃ (X' : M → E3) (K : Set M), IsPseudoGradient f X' ∧ IsClosed K ∧ K ⊆ e.symm '' coordBox r ∧
      Disjoint K E ∧ (∀ x ∈ K, ¬IsCriticalPoint (𝓡 3) f x) ∧ (∀ x ∉ K, X' x = X x) ∧
      ∀ ψ, IsFlowOf ψ X' → ∀ᶠ y in 𝓝 (0 : E3), e.symm y ∈ spines ψ f →
        ∀ u ∈ D, ∀ c > (0 : ℝ), y ≠ c • u := by
  have hXs := hX.contMDiff_field
  -- the functional and the direction of the shear
  have : Finite D := hD
  obtain ⟨ℓ', hℓ'⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun u : D => u.1)
    fun u => (hD0 u u.2).1
  obtain ⟨b, hb', hb0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := ℓ') (by simp))
  set ℓ : E3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ'
  have hℓ : ∀ u ∈ D, ℓ u ≠ 0 := fun u hu => hℓ' ⟨u, hu⟩
  have hb : ℓ b = 0 := hb'
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ > 0, ∀ u ∈ D, κ < ℓ u ^ 2 := by
    have h : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ u ∈ D, κ < ℓ u ^ 2 := (eventually_all_finite hD).2 fun u hu =>
      nhdsWithin_le_nhds (Iio_mem_nhds (by have := hℓ u hu; positivity))
    obtain ⟨κ, h1, h2⟩ := (eventually_mem_nhdsWithin.and h).exists
    exact ⟨κ, h1, h2⟩
  have hκ2 : κ / 2 < κ := half_lt_self hκ0
  set η := MorseDynamics.ramp (κ / 2) κ
  have hη : ContDiff ℝ ∞ η := MorseDynamics.contDiff_ramp
  have hη0 : ∀ x ≤ κ / 2, η x = 0 := fun x hx => MorseDynamics.ramp_eq_zero hκ2 hx
  have hη1 : ∀ x ≥ κ, η x = 1 := fun x hx => MorseDynamics.ramp_eq_one hκ2 hx
  have hη' : ∀ y : E3, ℓ y ^ 2 ∉ Icc (κ / 2) κ → shearField ℓ b η y = 0 := fun y hy => by
    rw [shearField, MorseDynamics.deriv_ramp_eq_zero hκ2 hy, mul_zero, zero_mul, zero_smul]
  -- the rays
  set C : Set E3 := ⋃ u ∈ D, (fun c : ℝ => c • u) '' Icc 0 2
  have hC : IsCompact C := hD.isCompact_biUnion fun u _ => isCompact_Icc.image (by fun_prop)
  have hbox : IsOpen {y : E3 | ∀ l, |y l| < r} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_lt (by fun_prop) continuous_const
  have hCr : ∀ y ∈ C, ∀ l, |y l| < r := fun y hy l => by
    obtain ⟨u, hu, c, hc, rfl⟩ := by simpa only [C, mem_iUnion₂, exists_prop] using hy
    refine (smul_mem_coordBox (r := r / 2) (hD0 u hu).2 ?_ l).trans_lt (half_lt_self hr0)
    rw [abs_of_nonneg hc.1]
    nlinarith [hc.2]
  set C₀ := C ∩ {y | κ / 2 ≤ ℓ y ^ 2}
  have hC₀ : IsCompact C₀ := hC.inter_right (isClosed_le continuous_const (by fun_prop))
  set O := {y : E3 | ∀ l, |y l| < r} ∩ (e.target ∩ e.symm ⁻¹' Eᶜ)
  have hO : IsOpen O := hbox.inter (e.isOpen_inter_preimage_symm hE.isOpen_compl)
  have hC₀O : C₀ ⊆ O := fun y ⟨hy, hyℓ⟩ => by
    refine ⟨hCr y hy, hr fun l => (hCr y hy l).le, ?_⟩
    obtain ⟨u, hu, c, hc, rfl⟩ := by simpa only [C, mem_iUnion₂, exists_prop] using hy
    refine hDE u hu c ⟨lt_of_le_of_ne hc.1 fun h => ?_, hc.2⟩
    subst h
    simp at hyℓ
    linarith
  obtain ⟨L, hL, hCL, hLO⟩ := exists_compact_between hC₀ hO hC₀O
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E3)
    (n := (⊤ : ℕ∞)) isOpen_interior.isClosed_compl hC₀.isClosed
    (disjoint_left.2 fun y hy hy' => hy (hCL hy'))
  set w : E3 → E3 := fun y => χ y • shearField ℓ b η y
  set L' : Set E3 := L ∩ {y | ℓ y ^ 2 ≤ κ}
  have hL' : IsCompact L' := hL.inter_right (isClosed_le (by fun_prop) continuous_const)
  have hL'e : L' ⊆ e.target := fun y hy => (hLO hy.1).2.1
  have hw : ContDiff ℝ ∞ w := χ.contMDiff.contDiff.smul (contDiff_shearField hη)
  have hw0 : ∀ y ∉ L', w y = 0 := fun y hy => by
    by_cases h : y ∈ L
    · show χ y • _ = 0
      rw [hη' y fun h' => hy ⟨h, h'.2⟩, smul_zero]
    · show χ y • _ = (0 : E3)
      rw [hχ0.self_of_nhdsSet y fun h' => h (interior_subset h'), zero_smul]
  set P := MorseDynamics.chartPush e w
  have hP := MorseDynamics.contMDiff_chartPush he.mem_atlas hw hL'e hL' hw0
  set K := e.symm '' L'
  have hK : IsCompact K := hL'.image_of_continuousOn (e.continuousOn_symm.mono hL'e)
  have hP0 : ∀ x ∉ K, P x = 0 := fun x hx => MorseDynamics.chartPush_eq_zero hw0 hx
  have hKE : Disjoint K E := disjoint_left.2 fun x ⟨y, hy, hyx⟩ hxE => (hLO hy.1).2.2 (hyx ▸ hxE)
  have hKc : ∀ x ∈ K, ¬IsCriticalPoint (𝓡 3) f x := fun x ⟨y, hy, hyx⟩ hc =>
    disjoint_left.1 hKE ⟨y, hy, hyx⟩
      ((he.eq_zero_iff (hyx ▸ e.map_target (hL'e hy))).1 (hX.eq_zero x hc) ▸ hpE)
  -- small multiples of the change
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K, |differential (𝓡 3) 𝓘(ℝ, ℝ) f x (s • P x)| <
      differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x) :=
    hK.eventually_forall_of_forall_eventually fun x hx => by
      simp only [map_smul, smul_eq_mul]
      refine ContinuousAt.eventually_lt (continuous_fst.mul
        ((continuous_differential_apply hP hf).comp continuous_snd)).abs.continuousAt
        ((continuous_differential_apply hXs hf).comp continuous_snd).continuousAt ?_
      simpa using hX.pos x (hKc x hx)
  have hsh : ∀ y, Tendsto (fun q : ℝ × E3 => sheared ℓ b η q.1 q.2) (𝓝 (0, y)) (𝓝 y) := fun y =>
    (continuous_sheared hη).tendsto' _ _ (by simp [sheared])
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ C₀, χ (sheared ℓ b η s y) = 1 :=
    hC₀.eventually_forall_of_forall_eventually fun y hy =>
      (hsh y).eventually (eventually_nhdsSet_iff_forall.1 hχ1 y hy)
  have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ C, sheared ℓ b η s y ∈ coordBox r :=
    hC.eventually_forall_of_forall_eventually fun y hy =>
      (hsh y).eventually ((hbox.eventually_mem (hCr y hy)).mono fun z hz l => (hz l).le)
  have h4 : {s : ℝ | ∃ u ∈ D, ∃ u' ∈ D, ∃ c : ℝ, u + (s * ℓ u) • b = c • u'}.Finite := by
    refine (hD.biUnion fun u hu => hD.biUnion fun u' hu' => (Set.Subsingleton.finite
      (s := {s : ℝ | ∃ c : ℝ, u + (s * ℓ u) • b = c • u'}) ?_)).subset ?_
    · rintro s ⟨c, hs⟩ t ⟨d, ht⟩
      have hc : ℓ u = c * ℓ u' := by simpa [hb] using congrArg ℓ hs
      have hd : ℓ u = d * ℓ u' := by simpa [hb] using congrArg ℓ ht
      obtain rfl : c = d := mul_right_cancel₀ (hℓ u' hu') (hc.symm.trans hd)
      exact mul_right_cancel₀ (hℓ u hu)
        (smul_left_injective ℝ hb0 (add_left_cancel (hs.trans ht.symm)))
    · rintro s ⟨u, hu, u', hu', c, hc⟩
      exact mem_biUnion hu (mem_biUnion hu' ⟨c, hc⟩)
  obtain ⟨s, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((((h1.and h2).and h3).filter_mono nhdsWithin_le_nhds).and
    (nhdsNE_le_cofinite 0 h4.compl_mem_cofinite)).exists
  refine ⟨fun x => X x + s • P x, K, hX.add hP.const_smul_section
    (fun x hx => by rw [hP0 x hx, smul_zero]) hKc h1, hK.isClosed,
    image_mono fun y hy l => ((hLO hy.1).1 l).le, hKE, hKc, fun x hx => by simp [hP0 x hx],
    fun ψ hψ => ?_⟩
  have hsm : ∀ᶠ y in 𝓝 (0 : E3), ℓ y ^ 2 < κ / 2 := (ℓ.continuous.pow 2).continuousAt.eventually_lt
    continuousAt_const (by simpa using half_pos hκ0)
  filter_upwards [hsm] with y hy hys u hu c hc hyc
  subst hyc
  have hc1 : c < 1 := by
    by_contra! h
    rw [map_smul, smul_eq_mul, mul_pow] at hy
    nlinarith [hκ u hu, one_le_pow₀ h (n := 2), sq_nonneg (ℓ u)]
  -- the orbit through the point
  set z : E3 := u + (s * ℓ u) • b
  have hmem : ∀ {c : ℝ}, 0 ≤ c → c ≤ 2 → c • u ∈ C := fun h h' =>
    mem_biUnion hu ⟨_, ⟨h, h'⟩, rfl⟩
  have hzs : sheared ℓ b η s u = z := by
    rw [sheared, hη1 _ (hκ u hu).le, mul_one]
  have hz : z ∈ coordBox r := by
    simpa [hzs] using h3 _ (hmem zero_le_one one_le_two)
  have hzℓ : ℓ z = ℓ u := by rw [← hzs, apply_sheared hb]
  have horb : ψ (-log c) (e.symm (c • u)) = e.symm z := by
    have hlog := log_neg hc hc1
    have hl2 : 0 < log 2 := log_pos one_lt_two
    have hexp : ∀ t ∈ Ioo (-1 : ℝ) (log 2 - log c), exp t • c • u ∈ C := fun t ht => by
      rw [smul_smul]
      refine hmem (by positivity) ?_
      have h5 : exp t ≤ exp (log 2 - log c) := exp_le_exp.2 ht.2.le
      rw [exp_sub, exp_log two_pos, exp_log hc, le_div_iff₀ hc] at h5
      exact h5
    have h5 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 3) (t₀ := 0)
      (a := -1) (b := log 2 - log c) ⟨by norm_num, by linarith⟩
      ((hX.contMDiff_field.add_section hP.const_smul_section).of_le (by simp))
      ((hψ.isIntegralCurve (e.symm (c • u))).isMIntegralCurveOn _)
      (MorseDynamics.isMIntegralCurveOn_symm_comp he.mem_atlas (W := fun y => y + s • w y)
        (c := fun t => sheared ℓ b η s (exp t • c • u)) (fun t ht => hr (h3 _ (hexp t ht)))
        (fun t ht => ?_) fun t ht => ?_) ?_ (show -log c ∈ Ioo (-1) (log 2 - log c) from
          ⟨by linarith, by linarith⟩)
    · refine h5.trans (congrArg e.symm ?_)
      rw [smul_smul, exp_neg, exp_log hc, inv_mul_cancel₀ hc.ne', one_smul, hzs]
    · have hm := hr (h3 _ (hexp t ht))
      have hxe := e.map_target hm
      show differential (𝓡 3) (𝓡 3) e _ (X _ + s • P _) = _
      rw [map_add, map_smul, MorseDynamics.differential_chartPush he.mem_atlas w hxe,
        e.right_inv hm]
      congr 1
      ext l
      rw [he.differential_apply _ hxe l, e.right_inv hm]
      simp [morseSign]
    · refine ((hasDerivAt_sheared hb hη s (c • u) t).congr_deriv ?_).hasDerivWithinAt
      congr 2
      show _ = χ _ • _
      by_cases h : κ / 2 ≤ ℓ (exp t • c • u) ^ 2
      · rw [h2 _ ⟨hexp t ht, h⟩, one_smul]
      · rw [hη' _ fun h' => h (by rw [apply_sheared hb] at h'; exact h'.1), smul_zero]
    · simp only [exp_zero, one_smul]
      rw [hψ.map_zero, sheared, hη0 _ hy.le]
      simp
  -- beyond the shear the orbits are the old ones
  have hfwd : ∀ t, 0 ≤ t → ψ t (e.symm z) = φ t (e.symm z) := fun t ht => by
    obtain ⟨a, ha0, ha⟩ : ∃ a < 0, κ < (exp a * ℓ u) ^ 2 := by
      have h : ∀ᶠ a in 𝓝[<] (0 : ℝ), κ < (exp a * ℓ u) ^ 2 := nhdsWithin_le_nhds
        (ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simpa using hκ u hu))
      obtain ⟨a, h5, h6⟩ := (eventually_mem_nhdsWithin.and h).exists
      exact ⟨a, h5, h6⟩
    refine hφ.eqOn_of_forall_eq hψ (hX.contMDiff_field.add_section hP.const_smul_section) (a := a)
      (b := t + 1) ⟨ha0, by linarith⟩ (fun v hv => ?_) ⟨by linarith, by linarith⟩
    rw [hP0 _ ?_, smul_zero, add_zero]
    rintro ⟨y, hyL, hyv⟩
    have hyr : y ∈ coordBox r := fun l => ((hLO hyL.1).1 l).le
    have h5 : ℓ y ^ 2 ≤ κ := hyL.2
    rw [eq_smul_of_flow_eq he hXs hφ hr hyr hz hyv.symm, map_smul, smul_eq_mul, hzℓ] at h5
    have h6 : (exp a * ℓ u) ^ 2 ≤ (exp v * ℓ u) ^ 2 := by
      rw [mul_pow, mul_pow]
      gcongr
      exact hv.1.le
    linarith
  have hzφ : e.symm z ∈ spines φ f := fun ⟨t, ht⟩ => by
    rcases le_or_gt 0 t with h0 | h0
    · rw [← hfwd t h0, ← horb, ← hψ.map_add] at ht
      exact hys ⟨_, ht⟩
    · have h5 := exp_smul_mem_coordBox hz h0.le
      rw [flow_eq_smul he hXs hφ hr hz h5] at ht
      exact (hfr _ h5).ne ht
  obtain ⟨u', hu', c', hzc⟩ := hDφ z hz (fun h => hℓ u hu (by rw [← hzℓ, h, map_zero])) hzφ
  exact h4 ⟨u, hu, u', hu', c', hzc⟩

end FurtherProofs.FloerNaturality

end
