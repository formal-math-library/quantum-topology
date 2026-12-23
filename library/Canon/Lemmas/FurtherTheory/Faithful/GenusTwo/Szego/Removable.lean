/-
Removable singularities, and the residue theorem up to them.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Residue
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Multiplicative

/-!
# Removable singularities

A form on the half-plane that is invariant up to a discrete set, and near each point is the sum of a
simple pole and a smooth function, satisfies the residue theorem.

## Main definitions and results

* `FurtherTheory.Faithful.regularise`: the function with its removable singularities removed;
* `FurtherTheory.Faithful.exists_representatives`: an invariant discrete set consists of finitely
  many orbits;
* `FurtherTheory.Faithful.IsCutoff.integral_dzbar_eq`: the residue theorem.
-/

open Complex MeasureTheory Set Filter Topology Metric
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-! ### Removable singularities -/

section Regularise

variable {E : Type*} [TopologicalSpace E] [T2Space E] [Nonempty E] {f g : ℂ → E} {x : ℂ}

/-- The function with its removable singularities removed: the limits at all points. -/
def regularise (f : ℂ → E) (z : ℂ) : E :=
  limUnder (𝓝[≠] z) f

/-- What holds near a point holds near all points near it. -/
theorem eventually_eventually_nhdsNE {p : ℂ → Prop} (hp : ∀ᶠ z in 𝓝[≠] x, p z) :
    ∀ᶠ z in 𝓝 x, ∀ᶠ w in 𝓝[≠] z, p w := by
  have h1 := eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 hp)
  filter_upwards [h1] with z hz
  rcases eq_or_ne z x with rfl | hzx
  · exact eventually_nhdsWithin_iff.2 hz
  · exact nhdsWithin_le_nhds ((hz.and (isOpen_ne.mem_nhds hzx)).mono fun w hw => hw.1 hw.2)

/-- The value is the limit. -/
theorem regularise_eq (hfg : ∀ᶠ z in 𝓝[≠] x, f z = g z) (hg : ContinuousAt g x) :
    regularise f x = g x :=
  ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (hfg.mono fun _ h => h.symm)).limUnder_eq

/-- A function that agrees with a continuous one off a point agrees with it everywhere after its
singularity is removed. -/
theorem regularise_eventuallyEq (hfg : ∀ᶠ z in 𝓝[≠] x, f z = g z)
    (hg : ∀ᶠ z in 𝓝 x, ContinuousAt g z) : ∀ᶠ z in 𝓝 x, regularise f z = g z := by
  filter_upwards [eventually_eventually_nhdsNE hfg, hg] with z hz hz'
  exact regularise_eq hz hz'

/-- A function that is continuous off a point does not change there. -/
theorem regularise_eventuallyEq_nhdsNE (hfg : ∀ᶠ z in 𝓝[≠] x, f z = g z)
    (hg : ∀ᶠ z in 𝓝[≠] x, ContinuousAt g z) : ∀ᶠ z in 𝓝[≠] x, regularise f z = f z := by
  filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhdsNE hfg), hg, hfg] with z hz hz' hz''
  rw [regularise_eq hz hz', hz'']

end Regularise

/-- A set of points of the plane each of which is isolated in it is countable. -/
theorem countable_of_eventually_notMem {P : Set ℂ} (hP : ∀ x ∈ P, ∀ᶠ z in 𝓝[≠] x, z ∉ P) :
    P.Countable := by
  have : DiscreteTopology P := discreteTopology_subtype_iff.2 fun x hx => by
    rw [← disjoint_iff, disjoint_principal_right]
    exact hP x hx
  exact countable_coe_iff.1 countable_of_Lindelof_of_discrete

/-- What holds near every point of a set, except at the point, holds almost everywhere in it. -/
theorem ae_of_eventually_nhdsNE {U : Set ℂ} {p : ℂ → Prop} (hp : ∀ x ∈ U, ∀ᶠ z in 𝓝[≠] x, p z) :
    ∀ᵐ z, z ∈ U → p z := by
  have hP : {z | z ∈ U ∧ ¬p z}.Countable := countable_of_eventually_notMem fun x hx =>
    (hp x hx.1).mono fun z hz hn => hn.2 hz
  filter_upwards [hP.ae_notMem volume] with z hz hzU
  exact by_contra fun hn => hz ⟨hzU, hn⟩

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ} {F : Finset ℂ}

/-- **An invariant discrete set consists of finitely many orbits.** -/
theorem exists_representatives (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {P : Set ℂ}
    (hPU : P ⊆ upperHalfPlaneSet) (hPd : ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, z ∉ P)
    (hPi : ∀ γ, ∀ z ∈ P, moebius (ι γ) z ∈ P) :
    ∃ F : Finset ℂ, (∀ x ∈ F, x ∈ P) ∧
      (∀ x ∈ F, ∀ y ∈ F, ∀ γ, moebius (ι γ) x = y → γ = 1) ∧
      ∀ z ∈ P, ∃ x ∈ F, ∃ γ, moebius (ι γ) x = z := by
  classical
  obtain ⟨K, hK, hKU, hcov⟩ := h.2
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => {z | z ≠ x → z ∉ P}) fun x hx =>
    eventually_nhdsWithin_iff.1 (hPd x (hKU hx))
  let p : Finset ℂ → Prop := fun F => (∀ x ∈ F, x ∈ P) ∧ ∀ z ∈ P, ∃ x ∈ F, ∃ γ, moebius (ι γ) x = z
  have hp : ∃ n F, p F ∧ F.card = n := by
    refine ⟨_, t.filter (· ∈ P), ⟨fun x hx => (Finset.mem_filter.1 hx).2, fun z hz => ?_⟩, rfl⟩
    obtain ⟨γ, hγ⟩ := hcov z (hPU hz)
    obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.1 (ht hγ)
    have hxz' : moebius (ι γ) z = x := by_contra fun hn => hxz hn (hPi γ z hz)
    exact ⟨x, Finset.mem_filter.2 ⟨hx, hxz' ▸ hPi γ z hz⟩, γ⁻¹, by
      rw [← hxz', map_inv, moebius_inv_moebius _ (hPU hz)]⟩
  obtain ⟨F, ⟨hF, hFc⟩, hFn⟩ := Nat.find_spec hp
  refine ⟨F, hF, fun x hx y hy γ he => ?_, hFc⟩
  have hxy : x = y := by
    by_contra hxy
    have hlt : (F.erase y).card < Nat.find hp := hFn ▸ Finset.card_erase_lt_of_mem hy
    refine Nat.find_min hp hlt ⟨_, ⟨fun z hz => hF z (Finset.mem_of_mem_erase hz), fun z hz => ?_⟩,
      rfl⟩
    obtain ⟨w, hw, γ', hγ'⟩ := hFc z hz
    by_cases hwy : w = y
    · exact ⟨x, Finset.mem_erase.2 ⟨hxy, hx⟩, γ' * γ, by
        rw [map_mul, moebius_mul _ _ (hPU (hF x hx)), he, ← hwy, hγ']⟩
    · exact ⟨w, Finset.mem_erase.2 ⟨hwy, hw⟩, γ', hγ'⟩
  exact hfree γ x (hPU (hF x hx)) (he.trans hxy.symm)

/-- The `∂̄` of a smooth function is continuous. -/
theorem continuousAt_dzbar {s : ℂ → ℂ} {x : ℂ} (hs : ContDiffAt ℝ 1 s x) :
    ContinuousAt (dzbar s) x := by
  have := (hs.fderiv_right (m := 0) (by norm_num)).continuousAt
  unfold dzbar
  fun_prop

/-- A simple pole does not contribute to `∂̄`. -/
theorem dzbar_pole_add {s : ℂ → ℂ} {x z r : ℂ} (hs : DifferentiableAt ℝ s z) (hz : z ≠ x) :
    dzbar (fun w => r / (w - x) + s w) z = dzbar s z := by
  have h1 : DifferentiableAt ℂ (fun w => r / (w - x)) z :=
    (differentiableAt_const r).div (by fun_prop) (sub_ne_zero.2 hz)
  rw [dzbar_eq_wirtingerBar, dzbar_eq_wirtingerBar, (wirtinger_add (h1.restrictScalars ℝ) hs).2,
    (wirtinger_of_differentiableAt h1).2, zero_add]

/-- Integrals over the quotient do not depend on the values on a discrete set. -/
theorem IsCutoff.smul_ae_eq (hχ : IsCutoff ι χ) {f g : ℂ → ℂ}
    (hfg : ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, f z = g z) :
    (fun z => χ z • f z) =ᵐ[volume] fun z => χ z • g z := by
  refine (ae_of_eventually_nhdsNE hfg).mono fun z hz => ?_
  by_cases hzU : z ∈ upperHalfPlaneSet
  · simp only [hz hzU]
  · have : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzU (hχ.tsupport_subset hm)
    simp only [this, zero_smul]

/-- Near a simple pole the `∂̄` is that of the smooth part, and continuous after its singularity is
removed. -/
theorem eventually_dzbar_eq {q s : ℂ → ℂ} {x r : ℂ} (hs : ContDiffAt ℝ 1 s x)
    (hq : ∀ᶠ z in 𝓝[≠] x, q z = r / (z - x) + s z) : (∀ᶠ z in 𝓝[≠] x, dzbar q z = dzbar s z) ∧
      ∀ᶠ z in 𝓝 x, regularise (dzbar q) z = dzbar s z := by
  have hse : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 s z := hs.eventually (by simp)
  have h1 : ∀ᶠ z in 𝓝[≠] x, dzbar q z = dzbar s z := by
    filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 hq, self_mem_nhdsWithin,
      nhdsWithin_le_nhds hse] with z hz hne hz'
    rw [(dz_congr hz).2, dzbar_pole_add (hz'.differentiableAt one_ne_zero) hne]
  exact ⟨h1, regularise_eventuallyEq h1 (hse.mono fun z hz => continuousAt_dzbar hz)⟩

/-- The `∂̄` of a form with simple poles is integrable over the quotient. -/
theorem IsCutoff.integrable_dzbar (hχ : IsCutoff ι χ) {q r : ℂ → ℂ}
    (hq : ∀ x ∈ upperHalfPlaneSet, ∃ s, ContDiffAt ℝ 1 s x ∧
      ∀ᶠ z in 𝓝[≠] x, q z = r x / (z - x) + s z) :
    Integrable (fun z => χ z • dzbar q z) ∧ ContinuousOn (regularise (dzbar q)) upperHalfPlaneSet ∧
      ∫ z, χ z • dzbar q z = ∫ z, χ z • regularise (dzbar q) z := by
  have hc : ContinuousOn (regularise (dzbar q)) upperHalfPlaneSet := fun x hx => by
    obtain ⟨s, hs, hsq⟩ := hq x hx
    exact ((continuousAt_dzbar hs).congr
      ((eventually_dzbar_eq hs hsq).2.mono fun z hz => hz.symm)).continuousWithinAt
  have hae : (fun z => χ z • regularise (dzbar q) z) =ᵐ[volume] fun z => χ z • dzbar q z :=
    hχ.smul_ae_eq fun x hx => by
      obtain ⟨s, hs, hsq⟩ := hq x hx
      obtain ⟨h1, h2⟩ := eventually_dzbar_eq hs hsq
      filter_upwards [h1, nhdsWithin_le_nhds h2] with z h1 h2
      exact h2.trans h1.symm
  have hi : Integrable fun z => χ z • regularise (dzbar q) z :=
    (ContinuousOn.continuous_of_tsupport_subset (hχ.contDiff.continuous.continuousOn.smul hc)
      isOpen_upperHalfPlaneSet ((tsupport_smul_subset_left _ _).trans
        hχ.tsupport_subset)).integrable_of_hasCompactSupport hχ.hasCompactSupport.smul_right
  exact ⟨hi.congr hae, hc, (integral_congr_ae hae).symm⟩

/-- **The residue theorem**: the integral over the quotient of the `∂̄` of a form of type `(1, 0)`
with simple poles, invariant up to a discrete set, is `-π` times the sum of its residues. -/
theorem IsCutoff.integral_dzbar_eq (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet)
    (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ γ, moebius (ι γ) x = y → γ = 1) {q r : ℂ → ℂ}
    (hq : ∀ x ∈ upperHalfPlaneSet, ∃ s, ContDiffAt ℝ 1 s x ∧
      ∀ᶠ z in 𝓝[≠] x, q z = r x / (z - x) + s z)
    (hr : ∀ x ∈ upperHalfPlaneSet, r x ≠ 0 → ∃ y ∈ F, ∃ γ, moebius (ι γ) y = x)
    (hinv : ∀ γ, ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x,
      q (moebius (ι γ) z) * deriv (moebius (ι γ)) z = q z) :
    ∫ z, χ z • dzbar q z = -Real.pi * ∑ x ∈ F, r x := by
  obtain ⟨-, hD, hint⟩ := hχ.integrable_dzbar hq
  have hloc : ∀ x ∈ upperHalfPlaneSet, (∀ y ∈ F, ∀ γ, moebius (ι γ) y ≠ x) →
      ∃ s, ContDiffAt ℝ 1 s x ∧ (∀ᶠ z in 𝓝[≠] x, q z = s z) ∧ (∀ᶠ z in 𝓝 x, regularise q z = s z) ∧
        regularise (dzbar q) x = dzbar s x :=
    fun x hx hxF => by
      obtain ⟨s, hs, hsq⟩ := hq x hx
      have h0 : r x = 0 := by
        by_contra h0
        obtain ⟨y, hy, γ, hγ⟩ := hr x hx h0
        exact hxF y hy γ hγ
      have h1 : ∀ᶠ z in 𝓝[≠] x, q z = s z := hsq.mono fun z hz => by rw [hz, h0, zero_div, zero_add]
      exact ⟨s, hs, h1, regularise_eventuallyEq h1
        ((hs.eventually (by simp)).mono fun z hz => hz.continuousAt),
        (eventually_dzbar_eq hs hsq).2.self_of_nhds⟩
  rw [hint]
  refine IsCutoff.integral_eq_neg_sum_residue h hχ hU hF (q := regularise q) (fun z hz hn => ?_)
    (fun γ z hz hn => ?_) (fun x hx => ?_) hD fun z hz hn => ?_
  · obtain ⟨s, hs, -, hsq, -⟩ := hloc z hz hn
    exact hs.congr_of_eventuallyEq hsq
  · obtain ⟨s, hs, hsq, hsr, -⟩ := hloc z hz hn
    obtain ⟨s', hs', hsq', hsr', -⟩ := hloc (moebius (ι γ) z) (moebius_mem _ hz) fun x hx δ he =>
      hn x hx (γ⁻¹ * δ) (by
        rw [map_mul, moebius_mul _ _ (hU x hx), he, map_inv, moebius_inv_moebius _ hz])
    have hm := tendsto_moebius_nhdsNE (ι γ) hz
    have hmc := (analyticAt_moebius (ι γ) hz).1
    have h1 : ContinuousAt (fun w => s' (moebius (ι γ) w) * deriv (moebius (ι γ)) w) z :=
      (ContinuousAt.comp (f := moebius (ι γ)) hs'.continuousAt hmc.continuousAt).mul
        hmc.deriv.continuousAt
    have h2 := ((h1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hs.continuousAt).1 (by
      filter_upwards [hinv γ z hz, hsq, hm.eventually hsq'] with w h1 h2 h3
      rw [← h3, h1, h2])).eq_of_nhds
    rw [hsr.self_of_nhds, hsr'.self_of_nhds, ← h2]
  · obtain ⟨s, hs, hsq⟩ := hq x (hU x hx)
    refine ⟨s, hs, ?_⟩
    have h1 : ∀ᶠ z in 𝓝[≠] x, ContinuousAt (fun z => r x / (z - x) + s z) z := by
      filter_upwards [nhdsWithin_le_nhds (hs.eventually (by simp)), self_mem_nhdsWithin]
        with z hz hne
      have := sub_ne_zero.2 hne
      exact (continuousAt_const.div (by fun_prop : ContinuousAt (fun w => w - x) z)
        this).add hz.continuousAt
    filter_upwards [hsq, regularise_eventuallyEq_nhdsNE hsq h1] with z hz hz'
    rw [hz', hz]
  · obtain ⟨s, hs, -, hsr, h1⟩ := hloc z hz hn
    rw [(dz_congr hsr).2, h1]

/-- **The residue theorem for meromorphic forms**, invariant up to a discrete set. -/
theorem sum_residue_eq_zero_of_eventually (h : IsProperCocompact ι)
    (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet)
    (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ γ, moebius (ι γ) x = y → γ = 1) {q r : ℂ → ℂ}
    (hq : ∀ x ∈ upperHalfPlaneSet, ∃ s, AnalyticAt ℂ s x ∧
      ∀ᶠ z in 𝓝[≠] x, q z = r x / (z - x) + s z)
    (hr : ∀ x ∈ upperHalfPlaneSet, r x ≠ 0 → ∃ y ∈ F, ∃ γ, moebius (ι γ) y = x)
    (hinv : ∀ γ, ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x,
      q (moebius (ι γ) z) * deriv (moebius (ι γ)) z = q z) : ∑ x ∈ F, r x = 0 := by
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := h.exists_cutoff
  have hχ : IsCutoff ι χ := ⟨h1, h2, h3, h4, h5⟩
  have key := hχ.integral_dzbar_eq h hU hF (fun x hx => by
    obtain ⟨s, hs, hs'⟩ := hq x hx
    exact ⟨s, hs.contDiffAt.restrict_scalars ℝ, hs'⟩) hr hinv
  rw [integral_congr_ae (hχ.smul_ae_eq (g := 0) fun x hx => ?_)] at key
  · simpa [Real.pi_ne_zero] using key
  · obtain ⟨s, hs, hsq⟩ := hq x hx
    filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 hsq, self_mem_nhdsWithin,
      nhdsWithin_le_nhds hs.eventually_analyticAt] with z hz hne hz'
    rw [(dz_congr hz).2, dzbar_pole_add (hz'.differentiableAt.restrictScalars ℝ) hne,
      dzbar_eq_wirtingerBar, (wirtinger_of_differentiableAt hz'.differentiableAt).2, Pi.zero_apply]

end FurtherTheory.Faithful
