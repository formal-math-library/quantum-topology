/-
Sections of a flat unitary bundle that are independent everywhere.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Complement
import Canon.Lemmas.FurtherProofs.LaszloGluing.GeneralPosition
import Canon.Lemmas.FurtherProofs.LaszloGluing.Generation
import Mathlib.Analysis.Meromorphic.Order

/-!
# Independent sections of a flat unitary bundle

A flat unitary bundle of rank `N` over a closed surface has `N - 1` sections with poles at one point
that are independent at every point, also at the pole when multiplied with a power of the coordinate.

## Main results

* `LaszloRoute.exists_frame`
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups ContDiff Real Matrix.Norms.L2Operator

namespace LaszloRoute

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {q z₀ : ℂ} {r : ℝ} {n k : ℕ}

/-- A function on the surface with a pole at `q` and nowhere else is not constant near any point. -/
theorem eventually_ne_of_isPolarSection (h : IsProperCocompact ι) (hq : q ∈ upperHalfPlaneSet)
    {c d : ℂ → ℂ} (hc : IsPolarSection ι (fun _ _ => 1) q r k c d) (hr : 0 < r) (hk : 0 < k)
    (hd : d 0 ≠ 0) (hz₀ : z₀ ∈ upperHalfPlaneSet) (a : ℂ) : ∀ᶠ z in 𝓝[≠] z₀, c z ≠ a := by
  have hball := Metric.ball_mem_nhds (0 : ℂ) hr
  have hd' : AnalyticAt ℂ d 0 := hc.differentiableOn.analyticAt hball
  have ht : Tendsto (fun z => z - q) (𝓝[≠] q) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
      have h1 : ContinuousAt (fun z => z - q) q := by fun_prop
      simpa [ContinuousAt] using h1), eventually_mem_nhdsWithin.mono fun z => sub_ne_zero.2⟩
  have e : ∀ᶠ z in 𝓝[≠] q, d (z - q) = (z - q) ^ k * c z := by
    filter_upwards [ht.eventually (nhdsWithin_le_nhds hball), ht.eventually self_mem_nhdsWithin]
      with z hz hz0
    rw [hc.eq_smul _ hz hz0, add_sub_cancel, smul_eq_mul]
  have h1 : MeromorphicAt c q := by
    have h2 : MeromorphicAt (fun z => ((z - q) ^ k)⁻¹ * d (z - q)) q :=
      (((MeromorphicAt.id q).sub (MeromorphicAt.const q q)).pow k).inv.mul
        (AnalyticAt.comp (g := d) (f := fun z => z - q) (by rwa [sub_self])
          (by fun_prop)).meromorphicAt
    refine h2.congr ?_
    filter_upwards [e, self_mem_nhdsWithin] with z hz hz0
    rw [hz, inv_mul_cancel_left₀ (pow_ne_zero k (sub_ne_zero.2 hz0))]
  have h2 : MeromorphicOn (fun z => c z - a) upperHalfPlaneSet := fun w hw => by
    refine MeromorphicAt.sub ?_ (MeromorphicAt.const a w)
    by_cases hw' : ∀ γ, moebius (ι γ) w ≠ q
    · exact (hc.analyticAt h hq hw hw').meromorphicAt
    · push Not at hw'
      obtain ⟨γ, hγ⟩ := hw'
      have hn := isOpen_upperHalfPlaneSet.mem_nhds hw
      refine MeromorphicAt.congr (MeromorphicAt.comp_analyticAt (f := c) (g := moebius (ι γ))
        (by rwa [hγ]) ((differentiableOn_halfPlane_moebius (ι γ)).analyticAt hn)) ?_
      filter_upwards [nhdsWithin_le_nhds hn] with z hz
      exact (one_mul _).symm.trans (hc.isAutomorphic γ z hz)
  have h3 : meromorphicOrderAt (fun z => c z - a) q ≠ ⊤ := by
    refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h2 q hq)).2 ?_
    have h4 : ContinuousAt (fun s => d s - s ^ k * a) 0 := by
      have := hd'.continuousAt
      fun_prop
    have h5 := ht.eventually (nhdsWithin_le_nhds (h4.eventually_ne (y := 0) (by simpa [hk.ne'])))
    filter_upwards [e, h5] with z hz h6 h7
    rw [hz, sub_eq_zero.1 h7, sub_self] at h6
    exact h6 rfl
  have h4 := h2.meromorphicOrderAt_ne_top_of_isPreconnected
    (convex_halfSpace_im_gt 0).isPreconnected hq hz₀ h3
  filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h2 z₀ hz₀)).1 h4] with z hz
  exact sub_ne_zero.1 hz

/-- The factor of automorphy of a flat unitary bundle. -/
def flatFactor {N : ℕ} (ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ) (γ : Γ) (_ : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  star (ρ γ).1

variable {N : ℕ} {ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ}

/-- The values of a unitary representation are inverse to the factor. -/
theorem mul_flatFactor (ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ) (γ : Γ) (z : ℂ) :
    (ρ γ).1 * flatFactor ρ γ z = 1 :=
  Matrix.mem_unitaryGroup_iff.1 (ρ γ).2

/-- It is a factor of automorphy. -/
theorem isFactor_flatFactor (ι : Γ →* SL(2, ℝ)) (ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ) :
    IsFactor ι (flatFactor ρ) where
  one_eq _ _ := by simp [flatFactor]
  mul_eq γ δ _ _ := by simp [flatFactor]

/-- The equation `∂̄ u = η` with poles at one point, for flat unitary bundles. -/
theorem exists_hasSolutions [Group.FG Γ] (h : IsProperCocompact ι)
    (ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ) (hq : q ∈ upperHalfPlaneSet)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι γ) w ∈ Metric.ball q r → γ = 1) :
    ∃ n, HasSolutions ι (flatFactor ρ) q r n := by
  obtain ⟨n, hn⟩ := exists_detecting h ρ (j := flatFactor ρ) (fun _ _ _ => rfl) hq
  exact ⟨n, hasSolutions h (isFactor_flatFactor ι ρ) (fun _ => differentiableOn_const _) hq hrU hr
    (e := fun k : Fin n × Fin N × Fin N => k.1) (fun k => k.1.2) hn⟩

/-- **Sections that are a basis at a given point** off the orbit of the pole. -/
theorem exists_eq_one [Group.FG Γ] [NeZero N] (h : IsProperCocompact ι)
    (ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ) (hq : q ∈ upperHalfPlaneSet) (hr0 : 0 < r)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι γ) w ∈ Metric.ball q r → γ = 1)
    (hz₀ : z₀ ∈ upperHalfPlaneSet) (hf : ∀ γ, moebius (ι γ) z₀ = z₀ → γ = 1)
    (hne : ∀ γ, moebius (ι γ) z₀ ≠ q) :
    ∃ n f g, IsPolarSection ι (flatFactor ρ) q r n f g ∧ f z₀ = 1 := by
  obtain ⟨m, hm⟩ := exists_hasSolutions h (1 : Γ →* Matrix.unitaryGroup (Fin N) ℂ) hq hrU hr
  obtain ⟨n, hn⟩ := exists_hasSolutions h ρ hq hrU hr
  have hconst : ∀ (ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ) (γ : Γ),
      DifferentiableOn ℂ (flatFactor ρ γ) upperHalfPlaneSet := fun _ _ => differentiableOn_const _
  obtain ⟨F, G, hF, hG⟩ := exists_leading hm h (isFactor_flatFactor ι 1) (hconst 1) hq hrU hr
    one_pos 1
  -- a scalar function with a zero at the point
  have hc : IsPolarSection ι (fun _ _ => (1 : ℂ)) q r (1 + m) (fun z => F z 0 0 - F z₀ 0 0)
      fun s => G s 0 0 - s ^ (1 + m) * F z₀ 0 0 := by
    refine ⟨fun γ z hz => ?_, fun z hz hzq => ?_, ?_, fun s hs hs0 => ?_⟩
    · have h1 := hF.isAutomorphic γ z hz
      rw [flatFactor, MonoidHom.one_apply, Matrix.UnitaryGroup.one_val, star_one, one_mul] at h1
      rw [one_mul, h1]
    · exact ((entryCLM 0 0).differentiableAt.comp z (hF.differentiableAt z hz hzq)).sub_const _
    · exact ((entryCLM 0 0).differentiable.comp_differentiableOn hF.differentiableOn).sub
        ((differentiableOn_id.pow _).mul_const _)
    · rw [hF.eq_smul s hs hs0, Matrix.smul_apply, smul_sub, smul_eq_mul, smul_eq_mul]
  obtain ⟨f, g, hfg, hf1⟩ := exists_value hn h (isFactor_flatFactor ι ρ) (hconst ρ) hq hrU hr hz₀ hf
    hne hc (sub_self _) (eventually_ne_of_isPolarSection h hq hc hr0 (by omega) (by simp [hG]) hz₀ 0)
    1
  exact ⟨_, f, g, hfg, hf1⟩

/-- A larger bound for the order of the pole of a section. -/
theorem IsPolarSection.pow {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {j : Γ → ℂ → A}
    {f g : ℂ → A} (h : IsPolarSection ι j q r n f g) (hk : n ≤ k) :
    IsPolarSection ι j q r k f fun s => s ^ (k - n) • g s where
  isAutomorphic := h.isAutomorphic
  differentiableAt := h.differentiableAt
  differentiableOn := (differentiableOn_id.pow _).smul h.differentiableOn
  eq_smul s hs h0 := by rw [h.eq_smul s hs h0, smul_smul, ← pow_add, Nat.sub_add_cancel hk]

/-- **Finitely many sections generate** a flat unitary bundle at every point, with poles of a common
order, as large as we please. -/
theorem exists_generators [Group.FG Γ] [NeZero N] (h : IsProperCocompact ι)
    (ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ) (hq : q ∈ upperHalfPlaneSet) (hr0 : 0 < r)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι γ) w ∈ Metric.ball q r → γ = 1)
    (hf : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (n₁ : ℕ) :
    ∃ n ≥ n₁, ∃ (I : Type) (_ : Fintype I) (f g : I → ℂ → Matrix (Fin N) (Fin N) ℂ),
      (∀ i, IsPolarSection ι (flatFactor ρ) q r n (f i) (g i)) ∧
      (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ q) → ∃ i, IsUnit (f i z)) ∧
      ∃ i, IsUnit (g i 0) := by
  have hj := isFactor_flatFactor ι ρ
  have hjh : ∀ γ, DifferentiableOn ℂ (flatFactor ρ γ) upperHalfPlaneSet :=
    fun _ => differentiableOn_const _
  obtain ⟨M, hM, hMU, hcov⟩ := h.2
  obtain ⟨n₂, hn₂⟩ := exists_hasSolutions h ρ hq hrU hr
  have hunit : ∀ {n f g}, IsPolarSection ι (flatFactor ρ) q r n f g → ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      IsUnit (f (moebius (ι γ) z)) → IsUnit (f z) := fun hf γ z hz hu => by
    rw [← hf.isAutomorphic γ z hz]
    exact (IsUnit.of_mul_eq_one_right _ (mul_flatFactor ρ γ z)).mul hu
  have hloc : ∀ w ∈ M, ∃ n f g, IsPolarSection ι (flatFactor ρ) q r n f g ∧
      ∀ᶠ z in 𝓝 w, (∀ γ, moebius (ι γ) z ≠ q) → IsUnit (f z) := fun w hw => by
    by_cases hwq : ∀ γ, moebius (ι γ) w ≠ q
    · obtain ⟨n, f, g, hfg, h1⟩ := exists_eq_one h ρ hq hr0 hrU hr (hMU hw) (fun γ => hf γ w (hMU hw))
        hwq
      refine ⟨n, f, g, hfg, ?_⟩
      filter_upwards [(hfg.analyticAt h hq (hMU hw) hwq).continuousAt.eventually
        (Units.isOpen.mem_nhds (h1 ▸ isUnit_one))] with z hz _ using hz
    · push Not at hwq
      obtain ⟨γ, hγ⟩ := hwq
      obtain ⟨f, g, hfg, h1⟩ := exists_leading hn₂ h hj hjh hq hrU hr one_pos 1
      refine ⟨_, f, g, hfg, ?_⟩
      have hball := Metric.ball_mem_nhds (0 : ℂ) hr0
      have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), IsUnit (g s) :=
        (hfg.differentiableOn.differentiableAt hball).continuousAt.eventually
          (Units.isOpen.mem_nhds (h1 ▸ isUnit_one))
      have h3 : Tendsto (fun z => moebius (ι γ) z - q) (𝓝 w) (𝓝 0) := by
        have h4 : Tendsto (fun z => moebius (ι γ) z - q) (𝓝 w) (𝓝 (moebius (ι γ) w - q)) :=
          (differentiableAt_moebius (ι γ) (hMU hw)).continuousAt.sub_const q
        rwa [hγ, sub_self] at h4
      filter_upwards [h3.eventually (h2.and hball), isOpen_upperHalfPlaneSet.mem_nhds (hMU hw)]
        with z hz hzU hzq
      have h4 : moebius (ι γ) z - q ≠ 0 := sub_ne_zero.2 (hzq γ)
      have h5 := hz.1
      rw [hfg.eq_smul _ hz.2 h4, add_sub_cancel] at h5
      exact hunit hfg γ z hzU ((isUnit_smul_iff (Units.mk0 _ (pow_ne_zero _ h4)) _).1 h5)
  choose! n f g hfg hloc using hloc
  obtain ⟨t, htM, ht⟩ := hM.elim_nhds_subcover _ hloc
  set m := n₁ + ∑ w ∈ t, n w + 1 with hm
  obtain ⟨F, G, hFG, hG⟩ := exists_leading hn₂ h hj hjh hq hrU hr (show 0 < m by omega) 1
  have hle : ∀ w : t, n w ≤ m + n₂ := fun w => by
    have := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) w.2
    omega
  refine ⟨m + n₂, by omega, Option t, inferInstance, fun i => i.elim F fun w => f w,
    fun i => i.elim G fun w s => s ^ (m + n₂ - n w) • g w s, ?_, fun z hz hzq => ?_,
    none, by change IsUnit (G 0); rw [hG]; exact isUnit_one⟩
  · rintro (_ | w)
    · exact hFG
    · exact (hfg w (htM w w.2)).pow (hle w)
  · obtain ⟨γ, hγ⟩ := hcov z hz
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hγ)
    refine ⟨some ⟨w, hw⟩, hunit (hfg w (htM w hw)) γ z hz (hzw fun δ hδ => hzq (δ * γ) ?_)⟩
    rw [map_mul, moebius_mul _ _ hz, hδ]

/-- **Independent sections.**  A flat unitary bundle has sections with poles of a common order, as
large as we please, that are independent at every point: the columns but one of a matrix. -/
theorem exists_frame [Group.FG Γ] [NeZero N] (h : IsProperCocompact ι)
    (ρ : Γ →* Matrix.unitaryGroup (Fin N) ℂ) (hq : q ∈ upperHalfPlaneSet) (hr0 : 0 < r)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι γ) w ∈ Metric.ball q r → γ = 1)
    (hf : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (i₀ : Fin N) (n₁ : ℕ) :
    ∃ n ≥ n₁, ∃ f g : ℂ → Matrix (Fin N) (Fin N) ℂ, IsPolarSection ι (flatFactor ρ) q r n f g ∧
      (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ q) →
        LinearIndependent ℂ fun i : {i // i ≠ i₀} => (f z).col i) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, LinearIndependent ℂ fun i : {i // i ≠ i₀} => (g s).col i := by
  obtain ⟨n, hn, I, _, F, G, hFG, hF, hG⟩ := exists_generators h ρ hq hr0 hrU hr hf n₁
  let e := Fintype.equivFin (I × Fin N)
  let U : Bool → Set ℂ := fun b =>
    if b then {z ∈ upperHalfPlaneSet | ∀ γ, moebius (ι γ) z ≠ q} else Metric.ball 0 r
  let X : Bool → ℂ → Matrix (Fin N) (Fin (Fintype.card (I × Fin N))) ℂ := fun b z =>
    Matrix.of fun i k => (if b then F else G) (e.symm k).1 z i (e.symm k).2
  have hU : ∀ b, IsOpen (U b) := by
    rintro (_ | _)
    · exact Metric.isOpen_ball
    · refine isOpen_iff_mem_nhds.2 fun z hz => ?_
      filter_upwards [eventually_nhdsWithin_iff.1 (eventually_moebius_ne h hq hz.1)] with y hy
      rcases eq_or_ne y z with rfl | h0
      · exact hz
      · exact hy h0
  have hX : ∀ b i k, DifferentiableOn ℂ (fun z => X b z i k) (U b) := by
    rintro (_ | _) i k
    · exact (entryCLM i _).differentiable.comp_differentiableOn (hFG _).differentiableOn
    · exact fun z hz => ((entryCLM i _).differentiableAt.comp z
        ((hFG _).differentiableAt z hz.1 hz.2)).differentiableWithinAt
  have hsurj : ∀ b, ∀ z ∈ U b, ∃ i, IsUnit ((if b then F else G) i z) := by
    rintro (_ | _) s hs
    · rcases eq_or_ne s 0 with rfl | h0
      · exact hG
      have hw : q + s ∈ Metric.ball q r := by
        simpa using show s ∈ Metric.ball 0 r from hs
      obtain ⟨i, hi⟩ := hF (q + s) (hrU hw) (moebius_ne_of_mem_ball hrU hr hw (by simpa using h0))
      refine ⟨i, ?_⟩
      change IsUnit (G i s)
      rw [(hFG i).eq_smul s hs h0]
      exact (isUnit_smul_iff (Units.mk0 _ (pow_ne_zero n h0)) _).2 hi
    · exact hF s hs.1 hs.2
  have hXs : ∀ b, ∀ z ∈ U b, Function.Surjective (X b z).mulVec := fun b z hz v => by
    classical
    obtain ⟨i, hi⟩ := hsurj b z hz
    set M := (if b then F else G) i z with hM
    refine ⟨fun k => if (e.symm k).1 = i then (M⁻¹.mulVec v) (e.symm k).2 else 0, ?_⟩
    have h1 : M.mulVec (M⁻¹.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hi),
        Matrix.one_mulVec]
    refine Eq.trans ?_ h1
    generalize M⁻¹.mulVec v = w
    funext a
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_prod_type,
      Finset.sum_eq_single i]
    · simp [X, Matrix.mulVec, dotProduct, hM]
    · intro j _ hj
      simp [hj]
    · simp
  obtain ⟨t, ht⟩ := exists_linearIndependent_columns U hU X hX hXs
  let d : {i // i ≠ i₀} ≃ Fin (N - 1) := Fintype.equivFinOfCardEq (by simp)
  let T : I → Matrix (Fin N) (Fin N) ℂ := fun a => Matrix.of fun c i =>
    if hi : i ≠ i₀ then t (d ⟨i, hi⟩) (e (a, c)) else 0
  have hT : ∀ b, ∀ z ∈ U b, LinearIndependent ℂ fun i : {i // i ≠ i₀} =>
      (∑ a, (if b then F else G) a z * T a).col i := fun b z hz => by
    have h1 := (ht b z hz).comp d d.injective
    have h2 : (fun i : {i // i ≠ i₀} => (∑ a, (if b then F else G) a z * T a).col i) =
        (fun i => (X b z).mulVec (t i)) ∘ d := by
      funext i c
      rw [Function.comp_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e,
        Fintype.sum_prod_type]
      simp [X, T, i.2, Matrix.sum_apply, Matrix.mul_apply]
    rwa [h2]
  have hT₁ := hT true
  have hT₂ := hT false
  simp only [if_true, Bool.false_eq_true, if_false] at hT₁ hT₂
  refine ⟨n, hn, fun z => ∑ a, F a z * T a, fun s => ∑ a, G a s * T a, ⟨fun γ z hz => ?_,
    fun z hz hzq => ?_, ?_, fun s hs h0 => ?_⟩, fun z hz hzq => hT₁ z ⟨hz, hzq⟩, hT₂⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, (hFG a).isAutomorphic γ z hz]
  · exact DifferentiableAt.fun_sum fun a _ => ((hFG a).differentiableAt z hz hzq).mul_const _
  · exact DifferentiableOn.fun_sum fun a _ => (hFG a).differentiableOn.mul_const _
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [(hFG a).eq_smul s hs h0, smul_mul_assoc]

end LaszloRoute

end
