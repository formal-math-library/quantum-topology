/-
Separating pairs of points for the spinors of a bundle on a closed surface of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.NearTheta
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Twisted.SimplePole

/-!
# Separating pairs exist

For every flat unitary bundle of rank two on a closed surface of genus two there are two points,
such that the spinors are determined by their values at one of them, and the spinors with a simple
pole there by their values at the other one.

## Main results

* `FurtherTheory.Faithful.exists_isSeparatingPair_off`
-/

open Complex Set Filter Topology Module Matrix
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {s : ℂ → Fin 2 → ℂ} {p q z : ℂ}

/-- Spinors with at most one simple pole at `q`, a point in general position, are determined by
their values at another point. -/
theorem exists_forall_order_eq_top (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h2 : finrank ℂ (differentials ι) = 2) {ω : differentials ι} (hω : VanishesAtZeros ι ρ ω.1)
    (hq : q ∈ upperHalfPlaneSet) (hωq : ω.1 q ≠ 0) {P : ℂ → Prop} (hP : ∀ᶠ w in 𝓝[≠] q, P w) :
    ∃ p ∈ upperHalfPlaneSet, ((∀ γ, moebius (ι γ) q ≠ p) ∧ P p) ∧ ∀ s, IsTwistedForm ι ρ s →
      IsSimpleAt ι q s → 1 ≤ meromorphicOrderAt s p → ∀ z ∈ upperHalfPlaneSet,
        meromorphicOrderAt s z = ⊤ := by
  have hgen : ∀ᶠ w in 𝓝[≠] q, w ∈ upperHalfPlaneSet ∧ (∀ γ, moebius (ι γ) q ≠ w) ∧ P w :=
    Eventually.and (nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hq))
      ((eventually_nhdsNE_forall_moebius_ne h hq hq).and hP)
  have hp0 : ∀ {s : ℂ → Fin 2 → ℂ} {p}, p ∈ upperHalfPlaneSet → (∀ γ, moebius (ι γ) q ≠ p) →
      IsSimpleAt ι q s → ((0 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt s p := fun hp hqp hs =>
    (hs _ hp).trans' (by rw [orbitDivisor_of_notMem (not_exists.2 hqp), neg_zero])
  by_cases hA : ∀ s t, IsTwistedForm ι ρ s → IsTwistedForm ι ρ t → IsSimpleAt ι q s →
      IsSimpleAt ι q t → ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, wedge (s w) (t w) = 0
  · by_cases hB : ∃ s, IsTwistedForm ι ρ s ∧ IsSimpleAt ι q s ∧ meromorphicOrderAt s q ≠ ⊤
    · obtain ⟨s, hs, hsq, htop⟩ := hB
      obtain ⟨p, hp1, hp, hqp⟩ := ((eventually_meromorphicOrderAt_eq_zero (hs.meromorphicOn q hq)
        htop).and hgen).exists
      refine ⟨p, hp, hqp, fun t ht htq ht1 z hz => ?_⟩
      obtain ⟨c, hc⟩ := hs.exists_eq_const_smul_of_pole ht h hfree h2 hω hq hωq hsq htq htop
        (hA s t hs ht hsq htq)
      by_cases hc0 : c = 0
      · exact meromorphicOrderAt_eq_top_iff.2 ((hc z hz).mono fun w hw => by
          rw [hw, hc0, zero_smul])
      · have h3 : s =ᶠ[𝓝[≠] p] c⁻¹ • t := (hc p hp).mono fun w hw => by
          rw [Pi.smul_apply, hw, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        have h4 := le_order_const_smul (ht.meromorphicOn p hp) ht1 c⁻¹
        rw [← meromorphicOrderAt_congr h3, hp1] at h4
        exact absurd h4 (by decide)
    · push Not at hB
      obtain ⟨p, hp, hqp⟩ := hgen.exists
      refine ⟨p, hp, hqp, fun t ht htq _ z hz => ?_⟩
      by_contra h3
      exact ht.order_ne_top hz h3 hq (hB t ht htq)
  push Not at hA
  obtain ⟨s, t, hs, ht, hsq, htq, z₀, hz₀, hne⟩ := hA
  set f : ℂ → ℂ := fun w => wedge (s w) (t w) with hf
  have hfm : MeromorphicOn f upperHalfPlaneSet := fun z hz =>
    meromorphicAt_wedge (hs.meromorphicOn z hz) (ht.meromorphicOn z hz)
  have hftop : meromorphicOrderAt f q ≠ ⊤ :=
    hfm.meromorphicOrderAt_ne_top_of_isPreconnected (convex_halfSpace_im_gt 0).isPreconnected hz₀ hq
      fun h3 => by
        obtain ⟨w, hw, hw'⟩ := (hne.and_eventually (meromorphicOrderAt_eq_top_iff.1 h3)).exists
        exact hw hw'
  obtain ⟨p, hp1, hp, hqp⟩ := ((eventually_meromorphicOrderAt_eq_zero (hfm q hq) hftop).and
    hgen).exists
  refine ⟨p, hp, hqp, fun u hu huq hu1 z hz => ?_⟩
  obtain ⟨a, ha, hau⟩ := IsTwistedForm.exists_sum_eq_zero h hfree hω hq hωq (s := ![u, s, t])
    (fun i => by fin_cases i <;> assumption) fun i => by fin_cases i <;> assumption
  simp only [Fin.sum_univ_three, Matrix.cons_val] at hau
  have key : ∀ b : ℂ, b ≠ 0 → ∀ v, MeromorphicAt v p → 0 ≤ meromorphicOrderAt v p →
      ¬∀ᶠ w in 𝓝[≠] p, b * f w = wedge (u w) (v w) := fun b hb v hv hv0 hbv => by
    have h3 : f =ᶠ[𝓝[≠] p] fun w => wedge (u w) ((b⁻¹ • v) w) := hbv.mono fun w hw => by
      change f w = wedge (u w) (b⁻¹ • v w)
      rw [← one_smul ℂ (u w), wedge_smul_smul, ← hw, one_mul, inv_mul_cancel_left₀ hb]
    have h4 := le_meromorphicOrderAt_wedge (m := 1) (n := 0) (hu.meromorphicOn p hp)
      (hv.const_smul b⁻¹) hu1 (le_order_const_smul hv hv0 _)
    rw [← meromorphicOrderAt_congr h3, hp1] at h4
    exact absurd h4 (by decide)
  have h3 : a 1 = 0 := by_contra fun h3 => key _ h3 (-a 0 • t)
    ((ht.meromorphicOn p hp).const_smul _)
    (le_order_const_smul (ht.meromorphicOn p hp) (hp0 hp hqp.1 htq) _)
    ((hau p hp).mono fun w hw => by
      have e0 := congrFun hw 0
      have e1 := congrFun hw 1
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at e0 e1
      simp only [hf, wedge, Pi.smul_apply, smul_eq_mul]
      linear_combination t w 1 * e0 - t w 0 * e1)
  have h4 : a 2 = 0 := by_contra fun h4 => key _ h4 (a 0 • s) ((hs.meromorphicOn p hp).const_smul _)
    (le_order_const_smul (hs.meromorphicOn p hp) (hp0 hp hqp.1 hsq) _)
    ((hau p hp).mono fun w hw => by
      have e0 := congrFun hw 0
      have e1 := congrFun hw 1
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at e0 e1
      simp only [hf, wedge, Pi.smul_apply, smul_eq_mul]
      linear_combination s w 0 * e1 - s w 1 * e0)
  have h5 : a 0 ≠ 0 := fun h5 => ha (funext fun i => by fin_cases i <;> assumption)
  refine meromorphicOrderAt_eq_top_iff.2 ((hau z hz).mono fun w hw => ?_)
  rw [h3, h4, zero_smul, zero_smul, add_zero, add_zero] at hw
  exact (smul_eq_zero.1 hw).resolve_left h5

/-- A spinor is a meromorphic one. -/
theorem IsSpinor.isTwistedForm (hs : IsSpinor ι ρ s) : IsTwistedForm ι ρ s where
  meromorphicOn := fun z hz =>
    (hs.differentiableOn.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).meromorphicAt
  equivariant γ z hz := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw
    exact hs.equivariant γ w hw

/-- A function that is zero near a point where it is continuous is zero there. -/
theorem eq_zero_of_order_eq_top (hs : ContinuousAt s z) (h : meromorphicOrderAt s z = ⊤) :
    s z = 0 :=
  tendsto_nhds_unique (hs.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (EventuallyEq.symm (meromorphicOrderAt_eq_top_iff.1 h)))

/-- A function that is differentiable off the translates of a point is analytic there. -/
theorem analyticAt_of_moebius_ne (h : IsProperCocompact ι) (hq : q ∈ upperHalfPlaneSet)
    (hs : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) → DifferentiableAt ℂ s z)
    (hz : z ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (ι γ) q ≠ z) : AnalyticAt ℂ s z := by
  refine analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz,
    eventually_nhdsWithin_iff.1 (eventually_nhdsNE_forall_moebius_ne h hq hz)] with w h1 h2
  by_cases hwz : w = z
  · exact hwz ▸ hs z hz hn
  · exact hs w h1 (h2 hwz)

/-- A form that is holomorphic except for a simple pole at the translates of a point is a
meromorphic spinor. -/
theorem isTwistedForm_of_pole (h : IsProperCocompact ι) (hq : q ∈ upperHalfPlaneSet)
    (hs : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) → DifferentiableAt ℂ s z ∧
      ∀ γ, s (moebius (ι γ) z) = automorphyFactor (ι γ) z • (ρ γ).1.mulVec (s z))
    (hsq : ∃ t, AnalyticAt ℂ t q ∧ ∀ᶠ z in 𝓝[≠] q, s z = (z - q)⁻¹ • t z) :
    IsTwistedForm ι ρ s ∧ IsSimpleAt ι q s := by
  have hev : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z,
      s (moebius (ι γ) w) = automorphyFactor (ι γ) w • (ρ γ).1.mulVec (s w) := fun γ z hz => by
    filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz),
      eventually_nhdsNE_forall_moebius_ne h hq hz] with w h1 h2 using (hs w h1 h2).2 γ
  have ha : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) → AnalyticAt ℂ s z := fun z =>
    analyticAt_of_moebius_ne h hq fun z hz hn => (hs z hz hn).1
  obtain ⟨t, ht, hst⟩ := hsq
  obtain ⟨h1, h2⟩ := le_order_of_analyticAt (f := s) (n := -1) ht (hst.mono fun w hw => by
    rw [hw, _root_.zpow_neg_one])
  have hm : MeromorphicOn s upperHalfPlaneSet := fun z hz => by
    by_cases hn : ∀ γ, moebius (ι γ) q ≠ z
    · exact (ha z hz hn).meromorphicAt
    push Not at hn
    obtain ⟨γ, rfl⟩ := hn
    have h3 : MeromorphicAt (fun w => automorphyFactor (ι γ) w • (ρ γ).1.mulVec (s w))
        (moebius (ι γ⁻¹) (moebius (ι γ) q)) := by
      rw [map_inv, moebius_inv_moebius _ hq]
      exact MeromorphicAt.fun_smul (by unfold automorphyFactor; fun_prop) (meromorphicOrderAt_le_clm
        (LinearMap.toContinuousLinearMap (mulVecLin (ρ γ).1)) h1).1
    refine (h3.comp_analyticAt (analyticAt_moebius (ι γ⁻¹) hz).1).congr ?_
    filter_upwards [(tendsto_moebius_nhdsNE (ι γ⁻¹) hz).eventually (hev γ _ (moebius_mem _ hz)),
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw hwU
    rw [Function.comp_apply, ← hw, map_inv, moebius_moebius_inv _ hwU]
  have hs' : IsTwistedForm ι ρ s := ⟨hm, hev⟩
  refine ⟨hs', fun z hz => ?_⟩
  by_cases hn : ∃ γ, moebius (ι γ) q = z
  · rw [orbitDivisor_of_mem hn]
    obtain ⟨γ, rfl⟩ := hn
    rwa [hs'.order_moebius γ hq]
  · rw [orbitDivisor_of_notMem hn, neg_zero]
    exact (ha z hz (not_exists.1 hn)).meromorphicOrderAt_nonneg

/-- **Separating pairs exist** for every flat unitary bundle of rank two on a closed surface of
genus two, also with points that are no translates of finitely many given ones. -/
theorem exists_isSeparatingPair_off (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h2 : finrank ℂ (differentials ι) = 2) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {σ : Type}
    [Finite σ] {x : σ → ℂ} (hx : ∀ i, x i ∈ upperHalfPlaneSet) :
    ∃ p q, IsSeparatingPair ι ρ p q ∧
      ∀ i γ, moebius (ι γ) (x i) ≠ p ∧ moebius (ι γ) (x i) ≠ q := by
  have hoff : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, ∀ i γ, moebius (ι γ) (x i) ≠ w :=
    fun z hz => eventually_all.2 fun i => eventually_nhdsNE_forall_moebius_ne h (hx i) hz
  obtain ⟨ω, hω0, hω⟩ := exists_vanishesAtZeros h hfree h2 ρ
  obtain ⟨y, hy, hωy⟩ : ∃ y ∈ upperHalfPlaneSet, ω.1 y ≠ 0 := by
    by_contra! hn
    refine hω0 (Subtype.ext (funext fun z => ?_))
    by_cases hz : z ∈ upperHalfPlaneSet
    exacts [hn z hz, ω.2.2.2 z hz]
  obtain ⟨q, ⟨hωq, hq⟩, hxq⟩ := ((((analyticAt_differentials ω hy).continuousAt.eventually_ne
    hωy).and (isOpen_upperHalfPlaneSet.eventually_mem hy)).filter_mono nhdsWithin_le_nhds |>.and
      (hoff y hy)).exists
  obtain ⟨p, hp, ⟨hqp, hxp⟩, hpq⟩ :=
    exists_forall_order_eq_top h hfree h2 hω hq hωq (hoff q hq)
  refine ⟨p, q, ⟨hp, hq, hqp, fun s hs h0 z hz => ?_, fun s hs hsq h0 z hz hn => ?_⟩,
    fun i γ => ⟨hxp i γ, hxq i γ⟩⟩
  · have ha : ∀ z ∈ upperHalfPlaneSet, AnalyticAt ℂ s z := fun z hz =>
      hs.differentiableOn.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
    refine eq_zero_of_order_eq_top (ha z hz).continuousAt (by_contra fun htop => hωq ?_)
    exact hω s hs.isTwistedForm (fun z hz => (ha z hz).meromorphicOrderAt_nonneg) q hq
      (one_le_meromorphicOrderAt (ha q hq) h0) (hs.isTwistedForm.order_ne_top hz htop hq)
  · obtain ⟨hs1, hs2⟩ := isTwistedForm_of_pole h hq hs hsq
    have ha := fun z => analyticAt_of_moebius_ne (z := z) h hq fun z hz hn => (hs z hz hn).1
    exact eq_zero_of_order_eq_top (ha z hz hn).continuousAt
      (hpq s hs1 hs2 (one_le_meromorphicOrderAt (ha p hp hqp) h0) z hz)

end FurtherTheory.Faithful
