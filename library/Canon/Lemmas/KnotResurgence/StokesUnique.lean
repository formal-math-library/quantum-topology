import Canon.Lemmas.KnotResurgence.StokesUnique.LateralSums

/-!
# When Stokes constants are unique

The Stokes constants of a finite family express the differences of its lateral Borel sums by the
lower ones.  The family determines them exactly if it has no linear relation between series whose
exponents are congruent modulo `2πi`: such series have common singular points, and a relation
between them can be added to the constants at each of these points.

## Main results

* `Resurgence.ExponentialFamily.IsStokesData.eq_of_linearIndependent`: uniqueness.
* `Resurgence.ExponentialFamily.IsStokesData.add_relation`: a relation gives further constants.
* `Resurgence.ExponentialFamily.IsStokesData.forall_eq_iff`: the criterion.
-/

open Complex Filter Set PowerSeries
open scoped Real Topology

noncomputable section

namespace Resurgence.ExponentialFamily

open StokesUnique
open FurtherProofs.StokesIntegrality (eq_of_hasLateralLimit hasBorelSumAlong_smul)

variable {J : Type*} {F : ExponentialFamily J}

/-- Singular points with the same value lie over congruent exponents. -/
theorem singularPoint_sub {σ a b : J} {k l : ℤ}
    (h : F.singularPoint σ a k = F.singularPoint σ b l) : F.singularPoint a b (l - k) = 0 := by
  have h1 : F.singularPoint a b (l - k) = F.singularPoint σ b l - F.singularPoint σ a k := by
    simp only [singularPoint]
    push_cast
    ring
  rw [h1, h, sub_self]

/-- The singular points of a pair of indices are different. -/
theorem singularPoint_injective {σ a : J} : Function.Injective (F.singularPoint σ a) := by
  intro k l h
  have h1 : (2 * π * I : ℂ) * k = 2 * π * I * l := add_left_cancel h
  exact_mod_cast mul_left_cancel₀ two_pi_I_ne_zero h1

variable {S : J → J → ℤ → ℂ} {A B C : ℝ} [Finite J] (hA0 : 0 ≤ A)
  (hF : ∀ (σ : J) (a b : ℝ), a < b → (∀ φ ∈ Ioo a b, ∀ t : ℝ, 0 < t →
      ∀ σ' k, F.singularPoint σ σ' k ≠ t * Circle.exp φ) →
    ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
      ∀ a' b', a < a' → b' < b → ∃ C : ℝ, ∀ φ ∈ Icc a' b', ∀ t : ℝ, 0 ≤ t →
        AnalyticAt ℂ g (t * Circle.exp φ) ∧ ‖g (t * Circle.exp φ)‖ ≤ C * Real.exp (A * t))

include hA0 hF in
/-- **The constants of a half-plane are unique** for the transseries `τ^(v σ) φ_σ` if the series
`τ^(v σ) φ_σ` with congruent exponents are independent. -/
theorem eq_of_hasRayJump {v : J → ℂ} {α : ℝ} (hα : Real.sin α = 0)
    (hSb : ∀ a b k, ‖S a b k‖ ≤ C * Real.exp (B * |(k : ℝ)|))
    (hS : ∀ θ ∈ Ico α (α + π), F.HasRayJump (F.powerWeight α v S) θ) {S' : J → J → ℤ → ℂ}
    (hS' : ∀ θ ∈ Ico α (α + π), F.HasRayJump (F.powerWeight α v S') θ)
    (hind : ∀ σ, LinearIndependent ℂ fun σ' : {σ' // ∃ k, F.singularPoint σ σ' k = 0} =>
      powerCoeff (v σ') (F.series σ')) {σ σ' : J} {k : ℤ}
    (hk : F.singularPoint σ σ' k ∈ rays (Ico α (α + π))) : S' σ σ' k = S σ σ' k := by
  obtain ⟨θ, hθ, t, ht, hk⟩ := hk
  obtain ⟨s, hs, hexp⟩ := exists_hasExpansion hA0 hF hα hSb hS hθ
  have hray (p : F.onRay σ θ) : F.singularPoint σ p.1.1 p.1.2 =
      ‖F.singularPoint σ p.1.1 p.1.2‖ * Circle.exp θ := by
    obtain ⟨t, ht, h⟩ := p.2
    rw [h, norm_mul, norm_real, Real.norm_of_nonneg ht.le, Circle.norm_coe, mul_one]
  refine sub_eq_zero.1 (eq_zero_of_hasSum (P := F.onRay σ θ) (q := fun p => p.1.1)
    (ρ := fun p => ‖F.singularPoint σ p.1.1 p.1.2‖) (w := v)
    (D := fun p => S' σ p.1.1 p.1.2 - S σ p.1.1 p.1.2) ?_ hexp ?_ ?_ ⟨(σ', k), t, ht, hk⟩)
  · intro M
    have hinj : Function.Injective fun p : F.onRay σ θ => (σ, p.1.1, p.1.2) := fun p p' h => by
      simp only [Prod.mk.injEq, true_and] at h
      exact Subtype.ext (Prod.ext h.1 h.2)
    exact ((F.finite_setOf_abs_im_le M).preimage hinj.injOn).subset fun p hp =>
      (abs_im_le_norm _).trans hp
  · filter_upwards [hs, hS θ hθ, hS' θ hθ, eventually_gt_atTop 0]
      with u hu ⟨upper, lower, h1, h2⟩ ⟨upper', lower', h1', h2'⟩ hu0
    obtain rfl : lower = fun a => s a u := funext fun a => eq_of_hasLateralLimit (h1 a).2 (hu a)
    obtain rfl : lower' = fun a => s a u := funext fun a => eq_of_hasLateralLimit (h1' a).2 (hu a)
    obtain rfl : upper = upper' := funext fun a => eq_of_hasLateralLimit (h1 a).1 (h1' a).1
    have h3 := ((h2' σ).sub (h2 σ)).mul_left (rayPow θ (v σ) u)
    rw [sub_self, mul_zero] at h3
    refine h3.congr_fun fun p => ?_
    have h4 : F.singularPoint σ p.1.1 p.1.2 * (u * Circle.exp (-θ)) =
        (‖F.singularPoint σ p.1.1 p.1.2‖ * u : ℝ) := by
      rw [hray p, mul_mul_mul_comm, ← Circle.coe_mul, ← Circle.exp_add,
        add_neg_cancel, Circle.exp_zero, Circle.coe_one, mul_one]
      simp
    rw [powerWeight_ray (Ico_subset_Icc_self hθ) hu0, powerWeight_ray (Ico_subset_Icc_self hθ) hu0,
      jumpWeight, jumpWeight, h4, ← ofReal_neg, ← ofReal_exp]
    have h5 := rayPow_add θ (v σ) (v p.1.1 - v σ) u
    rw [add_sub_cancel] at h5
    rw [h5]
    ring
  · intro r
    rcases eq_empty_or_nonempty {p : F.onRay σ θ | ‖F.singularPoint σ p.1.1 p.1.2‖ = r} with he | he
    · rw [he]
      exact linearIndepOn_empty ℂ _
    obtain ⟨p₀, hp₀⟩ := he
    have hval (p : {p : F.onRay σ θ | ‖F.singularPoint σ p.1.1 p.1.2‖ = r}) :
        F.singularPoint σ p₀.1.1 p₀.1.2 = F.singularPoint σ p.1.1.1 p.1.1.2 := by
      rw [hray p₀, hray p.1, show ‖_‖ = r from hp₀, show ‖_‖ = r from p.2]
    refine (hind p₀.1.1).comp (fun p : {p : F.onRay σ θ | ‖F.singularPoint σ p.1.1 p.1.2‖ = r} =>
      ⟨p.1.1.1, _, singularPoint_sub (hval p)⟩) fun p p' h => ?_
    have h1 : p.1.1.1 = p'.1.1.1 := congrArg Subtype.val h
    have h2 := (hval p).symm.trans (hval p')
    rw [h1] at h2
    exact Subtype.ext (Subtype.ext (Prod.ext h1 (singularPoint_injective h2)))

include hA0 hF in
/-- **Stokes constants are unique** if the series with congruent exponents are independent. -/
theorem IsStokesData.eq_of_linearIndependent (hS : F.IsStokesData S)
    (hSb : ∀ a b k, ‖S a b k‖ ≤ C * Real.exp (B * |(k : ℝ)|))
    (hind : ∀ σ, LinearIndependent ℂ fun σ' : {σ' // ∃ k, F.singularPoint σ σ' k = 0} =>
      F.series σ') {S' : J → J → ℤ → ℂ} (hS' : F.IsStokesData S') : S' = S := by
  funext σ σ' k
  by_cases h0 : F.singularPoint σ σ' k = 0
  · rw [hS.2.1 σ σ' k h0, hS'.2.1 σ σ' k h0]
  set θ := (F.singularPoint σ σ' k).arg with hθ
  have hmem := Int.floor_le (θ / π)
  have hmem' := Int.lt_floor_add_one (θ / π)
  rw [le_div_iff₀ Real.pi_pos] at hmem
  rw [div_lt_iff₀ Real.pi_pos, add_one_mul] at hmem'
  have hw (T : J → J → ℤ → ℂ) (α : ℝ) : F.powerWeight α 0 T = F.jumpWeight T := by
    funext z a b k
    simp [powerWeight]
  refine eq_of_hasRayJump hA0 hF (v := 0) (Real.sin_int_mul_pi ⌊θ / π⌋) hSb
    (fun x _ => hw S _ ▸ hS.hasRayJump x) (fun x _ => hw S' _ ▸ hS'.hasRayJump x)
    (fun σ => linearIndependent_powerCoeff (hind σ) 0) ⟨θ, ⟨hmem, hmem'⟩,
      ‖F.singularPoint σ σ' k‖, norm_pos_iff.2 h0, ?_⟩
  rw [Circle.coe_exp, norm_mul_exp_arg_mul_I]

omit [Finite J] in
/-- Borel sums of combinations. -/
theorem hasBorelSumAlong_sum {ι : Type*} (t : Finset ι) {g : ι → ℂ} {f : ι → PowerSeries ℂ} {τ : ℂ}
    {θ : ℝ} {s : ι → ℂ} (h : ∀ i ∈ t, HasBorelSumAlong (f i) τ θ (s i)) (ht : t.Nonempty) :
    HasBorelSumAlong (∑ i ∈ t, g i • f i) τ θ (∑ i ∈ t, g i * s i) := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hasBorelSumAlong_smul (g i) (h i (by simp))
  | cons i t hi ht ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact AdditionalLemmas.BorelSum.add
      (hasBorelSumAlong_smul (g i) (h i (by simp)))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

omit [Finite J] in
/-- The lateral sums of dependent series are dependent. -/
theorem IsDirectionSums.sum_eq_zero {w : ℂ → J → J → ℤ → ℂ} {L : ℝ → J → ℂ → ℂ}
    (hL : F.IsDirectionSums A {x | Real.cos x ≠ 0} w L) {ι : Type*} {t : Finset ι} {j : ι → J}
    {g : ι → ℂ} (hg : ∑ i ∈ t, g i • F.series (j i) = 0)
    {θ u : ℝ} (hu : 0 < u) (hA : A < u) {lower : J → ℂ}
    (h : ∀ a, (F.series a).HasLateralLimit (u * Circle.exp (-θ))⁻¹ (𝓝[<] 0) (lower a)) :
    ∑ i ∈ t, g i * lower (j i) = 0 := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rfl
  have hcos : ∀ᶠ x in 𝓝[<] θ, Real.cos x ≠ 0 := by
    by_cases hθ : Real.cos θ = 0
    · have h1 : -Real.sin θ ≠ 0 := fun h1 => by
        have h2 := Real.sin_sq_add_cos_sq θ
        rw [hθ, neg_eq_zero.1 h1] at h2
        norm_num at h2
      exact ((Real.hasDerivAt_cos θ).eventually_ne h1).filter_mono (nhdsLT_le_nhdsNE θ)
    · exact nhdsWithin_le_nhds (Real.continuous_cos.continuousAt.eventually_ne hθ)
  have h1 (a : J) := hL.tendsto hu hA (l := 𝓝[<] 0) (l' := 𝓝[<] θ) nhdsWithin_le_nhds hcos
    (fun P hP => by
      obtain ⟨r, hr, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hP
      filter_upwards [Ioo_mem_nhdsLT (add_lt_of_neg_right θ hr)] with v hv
      filter_upwards [Ioo_mem_nhdsLT hv.1] with y hy
      exact h ⟨by linarith [hy.1], by linarith [hy.2, hv.2]⟩) (h a)
  have h2 := tendsto_finsetSum t fun i _ => (h1 (j i)).const_mul (g i)
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
  have h0 : A < (Circle.exp θ * (u * Circle.exp (-θ)) : ℂ).re := by
    rwa [re_exp_mul_ray, sub_self, Real.cos_zero, mul_one]
  filter_upwards [hcos, nhdsWithin_le_nhds (eventually_mem_halfPlane h0)] with x hx hx'
  obtain ⟨δ, hδ, -, h3, -⟩ := hL x hx
  obtain ⟨y, hy, hy'⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT (sub_lt_self x hδ))
    (nhdsWithin_le_nhds (eventually_mem_halfPlane hx')))
  have h4 := hasBorelSumAlong_sum t (g := g) (fun i _ => (h3 (j i) y hy _ hy').2) ht
  have h5 := hasBorelSumAlong_smul 0 (h3 (j ht.choose) y hy _ hy').2
  rw [hg] at h4
  rw [zero_smul, zero_mul] at h5
  exact LogLaplace.sum_unique h5 h4

include hA0 hF in
open Classical in
/-- A relation between series with congruent exponents gives further Stokes constants. -/
theorem IsStokesData.add_relation (hS : F.IsStokesData S) {σ : J} {ι : Type*} {t : Finset ι}
    {j : ι → J} {n : ι → ℤ} {g : ι → ℂ} (hg : ∑ i ∈ t, g i • F.series (j i) = 0) {z : ℂ}
    (hz : z ≠ 0) (hn : ∀ i ∈ t, F.singularPoint σ (j i) (n i) = z) :
    F.IsStokesData fun a b k => S a b k +
      if a = σ then ∑ i ∈ t, if (j i, n i) = (b, k) then g i else 0 else 0 := by
  obtain ⟨L, hL⟩ := hS.exists_isDirectionSums hA0 hF
  refine ⟨hS.1, fun a b k h => ?_, fun θ => ?_⟩
  · beta_reduce
    rw [hS.2.1 a b k h, zero_add]
    split_ifs with ha
    · subst ha
      refine Finset.sum_eq_zero fun i hi => if_neg fun h1 => hz ?_
      rw [Prod.mk.injEq] at h1
      rw [← hn i hi, h1.1, h1.2, h]
    · rfl
  obtain ⟨r, hr, h⟩ := hS.2.2 θ
  refine ⟨min r (A + 1)⁻¹, lt_min hr (by positivity), fun u hu => ?_⟩
  obtain ⟨upper, lower, h1, h2⟩ := h u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  refine ⟨upper, lower, h1, fun a => ?_⟩
  by_cases ha : a = σ
  swap
  · simpa only [if_neg ha, add_zero] using h2 a
  subst ha
  simp only [if_true, add_mul]
  rw [← add_zero (upper a - lower a)]
  refine (h2 a).add ?_
  by_cases hray : ∃ s : ℝ, 0 < s ∧ z = s * Circle.exp θ
  · have h3 (i : ι) (hi : i ∈ t) : HasSum (fun p : F.onRay a θ =>
        (if (j i, n i) = (p.1.1, p.1.2) then g i else 0) *
          cexp (-F.singularPoint a p.1.1 p.1.2 / (u * Circle.exp θ)) * lower p.1.1)
        (cexp (-z / (u * Circle.exp θ)) * (g i * lower (j i))) := by
      convert hasSum_single (⟨(j i, n i), hray.imp fun s hs => ⟨hs.1, (hn i hi).trans hs.2⟩⟩ :
        F.onRay a θ) fun p hp => ?_ using 1
      · rw [if_pos rfl]
        change _ = g i * cexp (-F.singularPoint a (j i) (n i) / (u * Circle.exp θ)) * lower (j i)
        rw [hn i hi]
        ring
      · rw [if_neg fun h => hp (Subtype.ext h.symm), zero_mul, zero_mul]
    have h4 := hL.sum_eq_zero hg (θ := θ) (u := u⁻¹) (inv_pos.2 hu.1) (lower := lower) ?_
      fun a => ?_
    · have h5 := hasSum_sum h3
      rw [← Finset.mul_sum, h4, mul_zero] at h5
      simpa only [Finset.sum_mul] using h5
    · have h5 := hu.2.trans_le (min_le_right _ _)
      rw [lt_inv_comm₀ hu.1 (by positivity)] at h5
      linarith
    · have h5 : (((u⁻¹ : ℝ) : ℂ) * Circle.exp (-θ))⁻¹ = u * Circle.exp θ := by
        rw [ray_inv, inv_inv]
      rw [h5]
      exact (h1 a).2
  · convert hasSum_zero using 2 with p
    rw [Finset.sum_eq_zero fun i hi => if_neg fun h => hray ?_, zero_mul, zero_mul]
    have h3 := p.2
    rw [← Prod.mk.eta (p := p.1), ← h] at h3
    exact h3.imp fun s hs => ⟨hs.1, (hn i hi).symm.trans hs.2⟩

include hA0 hF in
/-- **When Stokes constants are unique.**  Let the Borel transforms of a finite family have one
exponential type in all sectors without singular points, and let `S` be Stokes constants of at most
exponential growth.  They are the only ones exactly if series with congruent exponents are linearly
independent. -/
theorem IsStokesData.forall_eq_iff (hS : F.IsStokesData S)
    (hSb : ∀ a b k, ‖S a b k‖ ≤ C * Real.exp (B * |(k : ℝ)|)) :
    (∀ S', F.IsStokesData S' → S' = S) ↔
      ∀ σ, LinearIndependent ℂ fun σ' : {σ' // ∃ k, F.singularPoint σ σ' k = 0} => F.series σ' := by
  classical
  refine ⟨fun h σ => ?_, fun h S' hS' => hS.eq_of_linearIndependent hA0 hF hSb h hS'⟩
  by_contra hσ
  obtain ⟨t, g, hg, i, hi, hgi⟩ := not_linearIndependent_iff.1 hσ
  choose n hn using fun σ' : {σ' // ∃ k, F.singularPoint σ σ' k = 0} => σ'.2
  have h1 := congrFun (congrFun (congrFun (h _ (hS.add_relation hA0 hF (σ := σ) (j := Subtype.val)
    (n := fun i => n i + 1) hg two_pi_I_ne_zero fun i _ => by
      have h2 := hn i
      simp only [singularPoint] at h2 ⊢
      push_cast
      linear_combination h2)) σ) i) (n i + 1)
  rw [if_pos rfl, add_eq_left, Finset.sum_eq_single_of_mem i hi fun j _ hj => if_neg fun h2 =>
    hj (Subtype.ext (Prod.ext_iff.1 h2).1), if_pos rfl] at h1
  exact hgi h1

end Resurgence.ExponentialFamily
