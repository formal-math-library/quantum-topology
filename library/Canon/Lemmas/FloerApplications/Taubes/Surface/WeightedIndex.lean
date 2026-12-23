/-
The index on functions that may grow faster at one puncture.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Gap
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndFunctions
import Canon.Lemmas.FloerApplications.Taubes.Surface.LocalSolution
import Canon.Lemmas.FloerApplications.Taubes.Surface.WeightedSpace

/-!
# The index on functions that may grow faster at one puncture

Let the loop at a puncture have a kernel of dimension one, and let it be nondegenerate after the
addition of small constants.  The functions that may grow exponentially at the puncture with a small
rate contain those that decay with this rate.  On the quotient the operator is onto, and its kernel
is the one of the loop.  So the index on the larger space is greater by one.

## Main result

* `FarFloer.Taubes.hasIndexOn_weightedSpace_add_one`
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ} {p : v.Domain}
  {a H : v.Domain → ℝ} {B : ℝ → ℂ →L[ℝ] ℂ}

/-- Fields on the cylinder are functions on the surface near a puncture. -/
theorem exists_eventually_halfCylinder [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) (hp : p ∈ v.punctures) (s : ℤˣ) :
    ∃ f : v.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧
      (∀ q ∈ v.punctures, f q = 0) ∧ (∀ q ∈ v.punctures, q ≠ p → f =ᶠ[𝓝 q] 0) ∧
        ∀ᶠ x in atTop, ∀ t, f (halfCylinder v p s x t) = u x t := by
  have hs : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have h1 (x t : ℝ) (n : ℤ) : u x (t + n) = u x t := by simpa using (hu.periodic x).int_mul n t
  obtain ⟨f, h2, h3, h4, h5⟩ := exists_eventually_eq_end
    (G := fun ζ : ℂ => u ((s : ℤ) * ζ.re) ((s : ℤ) * ζ.im))
    (hu.smooth.comp ((contDiff_const.mul reCLM.contDiff).prodMk (contDiff_const.mul
      imCLM.contDiff))) (fun ζ => by simpa [mul_add] using h1 ((s : ℤ) * ζ.re) _ s) hp s
  refine ⟨f, h2, h4, h5, ?_⟩
  obtain ⟨R, hR⟩ := exists_endCoordinate_halfCylinder v p s
  filter_upwards [(eventually_nhdsNE_iff_atTop s).1 h3, eventually_gt_atTop R] with x h6 h7 t
  obtain ⟨n, hn⟩ := hR x h7 t
  have h8 : (s : ℤ) * (((s : ℤ) : ℂ) * (x + t * I) - n * I).im = t + (-(s * n) : ℤ) := by
    simp [mul_sub, ← mul_assoc, hs]
    ring
  rw [h6, hn, h8, h1]
  simp [← mul_assoc, hs]

/-- The operator on the half-cylinder where the potential is its limit. -/
theorem eventually_cylinderOperator [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) (hB : Function.Periodic B 1)
    (hT : ∀ᶠ z in 𝓝[≠] p,
      endTurn v p (σ p) (l p) z • T z = B (endCoordinate v p (σ p) z).im)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) :
    IsEndField (fun x t => f (halfCylinder v p (σ p) x t)) ∧ ∀ᶠ x in atTop, ∀ t,
      cylinderOperator (fun _ t => ((σ p : ℤ) : ℝ) • B ((σ p : ℤ) * t))
        (fun x t => f (halfCylinder v p (σ p) x t)) x t =
          (σ p : ℤ) * (exp (2 * Real.pi * l p * ((σ p : ℤ) * t) * I) *
            surfaceOperator v X T f (halfCylinder v p (σ p) x t)) := by
  obtain ⟨R, hR⟩ := exists_cylinderOperator hX hp
  refine ⟨⟨R, (hR f hf).1, fun x _ t => congrArg f (halfCylinder_add_one x t)⟩, ?_⟩
  obtain ⟨R', hR'⟩ := exists_endCoordinate_halfCylinder v p (σ p)
  filter_upwards [(eventually_nhdsNE_iff_atTop (σ p)).1 hT, eventually_gt_atTop R,
    eventually_gt_atTop R'] with x h1 h2 h3 t
  obtain ⟨n, hn⟩ := hR' x h3 t
  have h4 := (hR f hf).2 T x h2 t
  have h5 : (endCoordinate v p (σ p) (halfCylinder v p (σ p) x t)).im = (σ p : ℤ) * t - n := by
    rw [hn]
    simp
  have h6 : endPotential v l T p (σ p) x t = ((σ p : ℤ) : ℝ) • B ((σ p : ℤ) * t) := by
    rw [endPotential, h1, h5]
    simpa using congrArg (((σ p : ℤ) : ℝ) • ·) (hB.sub_int_mul_eq n (x := (σ p : ℤ) * t))
  have h7 : endTurn v p (σ p) (l p) (halfCylinder v p (σ p) x t) =
      exp (2 * Real.pi * l p * ((σ p : ℤ) * t) * I) := by
    rw [endTurn, h5, ← mul_one (exp _), ← exp_int_mul_two_pi_mul_I (l p * n), ← exp_add]
    congr 1
    push_cast
    ring
  rw [h7] at h4
  rw [← h4, cylinderOperator, cylinderOperator, h6]

/-- A simple kernel of the loop at a puncture on the half-cylinder. -/
theorem exists_generator_units (hB : IsSymmetricLoop B)
    (hk : Module.finrank ℝ (LinearMap.ker (loopOperator hB)) = 1) (s : ℤˣ) :
    ∃ e : loops, e ≠ 0 ∧ loopOperator (isSymmetricLoop_units hB s) e = 0 ∧
      ∀ e', loopOperator (isSymmetricLoop_units hB s) e' = 0 → ∃ c : ℝ, e' = c • e := by
  have hs : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  let R (e : loops) : loops := ⟨fun t => (e : ℝ → ℂ) ((s : ℤ) * t),
    (contDiff_loop e).comp (contDiff_const.mul contDiff_id), fun t => by
      simpa [mul_add] using (periodic_loop e).int_mul s ((s : ℤ) * t)⟩
  have hR (e : loops) : R (R e) = e := Subtype.ext (funext fun t => by
    simp only [R, ← mul_assoc, hs, one_mul])
  have hRA (e : loops) (t : ℝ) : (loopOperator (isSymmetricLoop_units hB s) (R e) : ℝ → ℂ) t =
      ((s : ℤ) : ℝ) • (loopOperator hB e : ℝ → ℂ) ((s : ℤ) * t) := by
    have h1 : deriv (R e : ℝ → ℂ) t = ((s : ℤ) : ℝ) • deriv (e : ℝ → ℂ) ((s : ℤ) * t) :=
      deriv_comp_mul_left _ _ _
    rw [loopOperator_apply, loopOperator_apply, h1]
    change _ - ((s : ℤ) : ℝ) • B ((s : ℤ) * t) ((e : ℝ → ℂ) ((s : ℤ) * t)) = _
    simp only [real_smul]
    ring
  obtain ⟨⟨e, he⟩, he0, h1⟩ := finrank_eq_one_iff'.1 hk
  refine ⟨R e, fun h => he0 (Subtype.ext ?_), Subtype.ext (funext fun t => ?_), fun e' h => ?_⟩
  · exact (hR e).symm.trans (congrArg R h)
  · rw [hRA, he]
    exact smul_zero _
  · have h2 : loopOperator hB (R e') = 0 := Subtype.ext (funext fun t => by
      have h3 := hRA (R e') ((s : ℤ) * t)
      rw [hR, h, ← mul_assoc, hs, one_mul] at h3
      exact (smul_eq_zero_iff_right fun h => by simp [h] at hs).1 h3.symm)
    obtain ⟨c, hc⟩ := h1 ⟨R e', h2⟩
    have h3 : c • e = R e' := congrArg Subtype.val hc
    refine ⟨c, ?_⟩
    rw [← hR e', ← h3]
    rfl

/-- Simple kernels persist. -/
theorem exists_gt_nondegenerate {ε : ℝ} (hB : IsSymmetricLoop B)
    (hg : ∀ c : ℝ, c ≠ 0 → |c| ≤ ε → IsNondegeneratePotential fun t => B t + c • .id ℝ ℂ) :
    ∃ r > ε, ∀ c : ℝ, c ≠ 0 → |c| ≤ r →
      IsNondegeneratePotential fun t => B t + c • .id ℝ ℂ := by
  have h1 (x : ℝ) := hB.add_smul_id x
  obtain ⟨δ, hδ, h2⟩ := exists_nondegenerate_sub (h1 ε).contDiff (h1 ε).periodic (h1 ε).inner_apply
  obtain ⟨δ', hδ', h3⟩ := exists_nondegenerate_sub (h1 (-ε)).contDiff (h1 (-ε)).periodic
    (h1 (-ε)).inner_apply
  have h4 (x c : ℝ) : (fun t => B t + x • ContinuousLinearMap.id ℝ ℂ -
      (x - c) • ContinuousLinearMap.id ℝ ℂ) = fun t => B t + c • ContinuousLinearMap.id ℝ ℂ :=
    funext fun t => by
      ext1 z
      simp
      ring
  refine ⟨ε + min δ δ', by linarith [lt_min hδ hδ'], fun c hc hcr => ?_⟩
  by_cases hcε : |c| ≤ ε
  · exact hg c hc hcε
  rcases le_total 0 c with h5 | h5
  · rw [abs_of_nonneg h5] at hcr hcε
    exact h4 ε c ▸ h2 (ε - c) (by linarith) (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith [min_le_left δ δ'])
  · rw [abs_of_nonpos h5] at hcr hcε
    exact h4 (-ε) c ▸ h3 (-ε - c) (by linarith) (by
      rw [abs_of_nonneg (by linarith)]
      linarith [min_le_right δ δ'])

/-- **Functions that may grow faster at one puncture.**  If the loop there has a simple kernel, the
index is greater by one. -/
theorem hasIndexOn_weightedSpace_add_one [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) (hB : IsSymmetricLoop B)
    (hk : Module.finrank ℝ (LinearMap.ker (loopOperator hB)) = 1) {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ c : ℝ, c ≠ 0 → |c| ≤ ε → IsNondegeneratePotential fun t => B t + c • .id ℝ ℂ)
    (hT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ T v.interior)
    (hTB : ∀ᶠ z in 𝓝[≠] p,
      endTurn v p (σ p) (l p) z • T z = B (endCoordinate v p (σ p) z).im)
    {H' a' : v.Domain → ℝ} (hH : IsHeight v σ a H) (hH' : IsHeight v σ a' H')
    (ha : (σ p : ℤ) * a p = -ε) (ha' : (σ p : ℤ) * a' p = ε) (haa : ∀ q ≠ p, a' q = a q) {k : ℤ} :
    HasIndexOn (weightedSpace v σ H') (surfaceOperator v X T) (k + 1) ↔
      HasIndexOn (weightedSpace v σ H) (surfaceOperator v X T) k := by
  obtain ⟨r, hr, hn'⟩ := exists_gt_nondegenerate hB hg
  have hs1 : |((σ p : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (σ p) with h | h <;> simp [h]
  have hs0 : ((σ p : ℤ) : ℝ) ≠ 0 := fun h => by simp [h] at hs1
  have hA := isSymmetricLoop_units hB (σ p)
  have hn (c : ℝ) (hc : c ≠ 0) (hcr : |c| ≤ r) : IsNondegeneratePotential fun t =>
      ((σ p : ℤ) : ℝ) • B ((σ p : ℤ) * t) + c • .id ℝ ℂ := by
    have h1 (L : ℂ →L[ℝ] ℂ) (x : ℝ) : L - (-x) • ContinuousLinearMap.id ℝ ℂ = L + x • .id ℝ ℂ := by
      ext1 z
      simp
    have h2 := isNondegeneratePotential_units (A := B) (c := -c) (σ p) (by
      simp only [mul_neg, h1]
      exact hn' _ (mul_ne_zero hs0 hc) (by rwa [abs_mul, hs1, one_mul]))
    simpa only [h1] using h2
  have hW {f : v.Domain → ℂ} := mem_weightedSpace_iff (f := f) hH
  have hW' {f : v.Domain → ℂ} := mem_weightedSpace_iff (f := f) hH'
  have hP {f : v.Domain → ℂ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) :
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (surfaceOperator v X T f) v.interior :=
    contMDiffOn_surfaceOperator (fun _ => exists_isCoordinate hX) hT hf
  have hP0 {f : v.Domain → ℂ} {q : v.Domain} (hf : f =ᶠ[𝓝 q] 0) :
      surfaceOperator v X T f =ᶠ[𝓝[≠] q] 0 :=
    nhdsWithin_le_nhds (hf.eventuallyEq_nhds.mono fun z hz => surfaceOperator_eq_zero fun _ => hz)
  have hcyl {f : v.Domain → ℂ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) :=
    eventually_cylinderOperator hX hp hB.periodic hTB hf
  have hnorm (t : ℝ) (y : ℂ) :
      ‖((σ p : ℤ) : ℂ) * (exp (2 * Real.pi * l p * ((σ p : ℤ) * t) * I) * y)‖ = ‖y‖ := by
    have h1 := norm_exp_ofReal_mul_I (2 * Real.pi * l p * ((σ p : ℤ) * t))
    push_cast at h1
    rw [norm_mul, norm_mul, h1, norm_intCast, hs1, one_mul, one_mul]
  have hcn {f : v.Domain → ℂ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) {c : ℝ} :=
    isTame_congr (s := σ p) (a := c) ((hcyl hf).2.mono fun x hx t =>
      (congrArg norm (hx t)).trans (hnorm t _))
  obtain ⟨e, he0, he, hker⟩ := exists_generator_units hB hk (σ p)
  obtain ⟨w, hw, hw0, hwq, hwp⟩ := exists_eventually_halfCylinder (u := fun _ => (e : ℝ → ℂ))
    ⟨(contDiff_loop e).comp contDiff_snd, fun _ => periodic_loop e⟩ hp (σ p)
  refine hasIndexOn_add_one (w := w) (fun f hf => ?_)
    (isLinearMap_surfaceOperator fun f hf => (hW'.1 hf).2.1) (fun g hg => ?_) ?_ (fun h => ?_) ?_
    fun f hf hDf => ?_
  · obtain ⟨h1, h2, h3⟩ := hW.1 hf
    refine hW'.2 ⟨h1, h2, fun q hq => (h3 q hq).mono ?_⟩
    by_cases hqp : q = p
    · subst hqp
      linarith
    · rw [haa q hqp]
  · obtain ⟨hg0, hgs, hgt⟩ := hW'.1 hg
    obtain ⟨R, hR, hRp⟩ := (hcyl hgs).1
    have h1 : IsEndField fun x t => (σ p : ℤ) * (exp (2 * Real.pi * l p * ((σ p : ℤ) * t) * I) *
        g (halfCylinder v p (σ p) x t)) := by
      refine ⟨R, contDiffOn_const.mul (ContDiffOn.mul (ContDiff.contDiffOn ?_) hR),
        fun x hx t => ?_⟩
      · exact ((contDiff_const.mul (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd))).mul
          contDiff_const).cexp
      · have h1 : 2 * Real.pi * l p * ((σ p : ℤ) * ((t + 1 : ℝ) : ℂ)) * I =
            2 * Real.pi * l p * ((σ p : ℤ) * t) * I + (l p * σ p : ℤ) * (2 * Real.pi * I) := by
          push_cast
          ring
        have h2 := hRp x hx t
        dsimp only at h2 ⊢
        rw [h1, exp_add, exp_int_mul_two_pi_mul_I, mul_one, h2]
    obtain ⟨u, hu, h2, h3⟩ := IsTame.exists_solution (s := σ p) hA hn hε hr h1
      ((isTame_congr (.of_forall fun x t => hnorm t _)).2 (ha' ▸ hgt p hp))
    obtain ⟨f, hfs, hf0, hfq, hfp⟩ := exists_eventually_halfCylinder hu hp (σ p)
    have h4 : surfaceOperator v X T f =ᶠ[𝓝[≠] p] g := by
      refine (eventually_nhdsNE_iff_atTop (σ p)).2 ?_
      filter_upwards [(hcyl hfs).2, eventually_cylinderOperator_congr hfp, h3] with x h4 h5 h6 t
      exact mul_left_cancel₀ (exp_ne_zero _) (mul_left_cancel₀ (by simp)
        ((h4 t).symm.trans ((h5 t).trans (h6 t))))
    refine ⟨f, hW'.2 ⟨hf0, hfs, fun q hq => ?_⟩, hW'.2 ⟨fun q hq =>
      surfaceOperator_of_mem_punctures hq, hP hfs, fun q hq => ?_⟩, hW.2 ⟨fun q hq => ?_,
        hgs.sub (hP hfs), fun q hq => ?_⟩⟩
    · by_cases hqp : q = p
      · subst hqp
        exact ha'.symm ▸ (isTame_congr (hfp.mono fun x hx t => congrArg norm (hx t))).2 h2
      · exact (isTame_congr_nhdsNE (nhdsWithin_le_nhds (hfq q hq hqp))).2 isTame_zero
    · by_cases hqp : q = p
      · subst hqp
        exact (isTame_congr_nhdsNE h4).2 (hgt q hq)
      · exact (isTame_congr_nhdsNE (hP0 (hfq q hq hqp))).2 isTame_zero
    · rw [Pi.sub_apply, hg0 q hq, surfaceOperator_of_mem_punctures hq, sub_zero]
    · by_cases hqp : q = p
      · subst hqp
        exact (isTame_congr_nhdsNE (g := 0) (h4.mono fun z hz => by simp [hz])).2 isTame_zero
      · exact (isTame_congr_nhdsNE ((hP0 (hfq q hq hqp)).mono fun z hz => by simp [hz])).2
          (haa q hqp ▸ hgt q hq)
  · refine hW'.2 ⟨hw0, hw, fun q hq => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨K, hK⟩ := exists_norm_le_of_periodic (contDiff_loop e).continuous (periodic_loop e)
      refine (isTame_congr (hwp.mono fun x hx t => congrArg norm (hx t))).2 (HasGrowth.isTame
        ⟨K, .of_forall fun x t => ?_⟩ (hε.trans_eq ha'.symm))
      simpa using hK t
    · exact (isTame_congr_nhdsNE (nhdsWithin_le_nhds (hwq q hq hqp))).2 isTame_zero
  · obtain ⟨C, hC⟩ := ((hW.1 h).2.2 p hp).hasGrowth (b := -(ε / 2)) (by linarith)
    refine he0 (Subtype.ext (funext fun t => norm_le_zero_iff.1 ?_))
    have h1 : Tendsto (fun x => C * Real.exp (-(ε / 2) * x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.2 (half_pos hε)))).const_mul C
    exact ge_of_tendsto h1 ((hC.and hwp).mono fun x hx => hx.2 t ▸ hx.1 t)
  · refine hW.2 ⟨fun q hq => surfaceOperator_of_mem_punctures hq, hP hw, fun q hq => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      refine (hcn hw).1 ((isTame_congr (g := 0) ?_).2 isTame_zero)
      filter_upwards [eventually_cylinderOperator_congr hwp] with x hx t
      have h1 := congrFun (congrArg Subtype.val he) t
      rw [loopOperator_apply] at h1
      have h2 : -I * deriv (e : ℝ → ℂ) t -
        (((σ q : ℤ) : ℝ) • B ((σ q : ℤ) * t)) ((e : ℝ → ℂ) t) = 0 := h1
      have h3 : I * deriv (e : ℝ → ℂ) t +
        (((σ q : ℤ) : ℝ) • B ((σ q : ℤ) * t)) ((e : ℝ → ℂ) t) = 0 := by linear_combination -h2
      rw [hx, cylinderOperator, deriv_const, zero_add, h3]
      rfl
    · exact (isTame_congr_nhdsNE (hP0 (hwq q hq hqp))).2 isTame_zero
  · obtain ⟨hf0, hfs, hft⟩ := hW'.1 hf
    obtain ⟨e', he', h1⟩ := IsTame.exists_sub_kernel hA hn hε hr (hcyl hfs).1 (ha' ▸ hft p hp)
      ((hcn hfs).2 (ha ▸ (hW.1 hDf).2.2 p hp))
    obtain ⟨c, rfl⟩ := hker e' he'
    refine ⟨c, hW.2 ⟨fun q hq => by simp [hf0 q hq, hw0 q hq], hfs.sub
      ((c • ContinuousLinearMap.id ℝ ℂ).contMDiff.comp_contMDiffOn hw), fun q hq => ?_⟩⟩
    by_cases hqp : q = p
    · subst hqp
      exact ha.symm ▸ (isTame_congr (hwp.mono fun x hx t => by simp [hx])).2 h1
    · exact (isTame_congr_nhdsNE (nhdsWithin_le_nhds ((hwq q hq hqp).mono fun z hz => by
        simp [hz]))).2 (haa q hqp ▸ hft q hq)

end FarFloer.Taubes
