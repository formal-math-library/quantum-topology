/-
Weak solutions of divisors on a quotient of the half-plane.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Dipole
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSum
import Canon.Lemmas.FurtherTheory.Faithful.Charts.OrbitSum
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Forms
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Multiplicative

/-!
# Weak solutions of divisors on a quotient of the half-plane

A weak solution of an invariant divisor `D` is an invariant function on the half-plane that is, next
to each point, a power of the coordinate with exponent given by `D` times a smooth function without
zeros.  For two points `a` and `b` of the half-plane there is a weak solution of the difference of
their orbits whose `∂̄`-logarithmic derivative pairs with a holomorphic one-form to `π` times the
integral of the form from `b` to `a`.

## Main definitions

* `FurtherTheory.Faithful.IsInvariantSolution`

## Main results

* `FurtherTheory.Faithful.exists_isInvariantSolution`
-/

open Complex Set Filter Topology MeasureTheory Metric LowDimensionalTopology.TwistedHodge CurveField.Complex
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

/-! ### Local solutions in the plane -/

/-- The coordinate with its zero. -/
theorem isLocalSolution_sub (a w : ℂ) :
    IsLocalSolution (if w = a then 1 else 0) (fun z => z - a) 0 w := by
  have h0 : ∀ v : ℂ, wirtingerBar (fun _ : ℂ => (1 : ℂ)) v = 0 := fun v =>
    (wirtinger_of_differentiableAt (differentiableAt_const 1)).2
  split_ifs with h
  · exact ⟨fun _ => 1, one_ne_zero, contDiffAt_const, Eventually.of_forall fun z => by simp [h0],
      Eventually.of_forall fun z => by simp [h]⟩
  · refine ⟨fun z => z - a, sub_ne_zero.2 h, contDiffAt_id.sub contDiffAt_const,
      Eventually.of_forall fun z => ?_, Eventually.of_forall fun z => by simp⟩
    rw [(wirtinger_of_differentiableAt (differentiableAt_fun_id.sub_const a)).2, Pi.zero_apply,
      zero_mul]

/-- The exponential of a smooth function has no zeros. -/
theorem isLocalSolution_exp {u : ℂ → ℂ} {w : ℂ} (hu : ContDiffAt ℝ ∞ u w) :
    IsLocalSolution 0 (fun z => exp (u z)) (wirtingerBar u) w := by
  refine ⟨fun z => exp (u z), exp_ne_zero _, (contDiff_exp (𝕜 := ℝ)).contDiffAt.comp w hu, ?_,
    Eventually.of_forall fun z => by simp⟩
  filter_upwards [eventually_differentiableAt hu] with z hz
  have h1 := (wirtinger_comp (differentiable_exp (𝕜 := ℝ) (u z)) hz).2
  have h2 := wirtinger_of_differentiableAt (differentiable_exp (𝕜 := ℂ) (u z))
  rw [h2.1, h2.2, zero_mul, add_zero, Complex.deriv_exp] at h1
  rw [mul_comm, ← h1]
  rfl

/-- Local solutions depend on the function near the point alone. -/
theorem isLocalSolution_congr {n : ℤ} {F F' s s' : ℂ → ℂ} {w : ℂ} (h : IsLocalSolution n F s w)
    (hF : F' =ᶠ[𝓝[≠] w] F) (hs : s' =ᶠ[𝓝 w] s) : IsLocalSolution n F' s' w := by
  obtain ⟨g, h1, h2, h3, h4⟩ := h
  exact ⟨g, h1, h2, (h3.and hs).mono fun z hz => by rw [hz.1, hz.2],
    (h4.and hF).mono fun z hz => by rw [← hz.1, hz.2]⟩

/-- Products of finitely many local solutions. -/
theorem isLocalSolution_prod {κ : Type*} {S : Finset κ} {F s : κ → ℂ → ℂ} {n : κ → ℤ} {w : ℂ}
    (h : ∀ i ∈ S, IsLocalSolution (n i) (F i) (s i) w) :
    IsLocalSolution (∑ i ∈ S, n i) (∏ i ∈ S, F i) (∑ i ∈ S, s i) w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine isLocalSolution_congr (isLocalSolution_exp (u := fun _ => 0) contDiffAt_const) ?_ ?_
    · exact Eventually.of_forall fun z => by simp
    · exact Eventually.of_forall fun z => by simp [wirtingerBar]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Dipoles**: two points `a` and `b` of a disc carry a local solution of `a - b` that is the
exponential of a function supported in a larger disc. -/
theorem exists_dipole_plane {a b c : ℂ} {r : ℝ} (hr : 0 < r) (ha : a ∈ ball c r)
    (hb : b ∈ ball c r) :
    ∃ l t : ℂ → ℂ, Function.support l ⊆ closedBall c (4 * r) ∧
      Function.support t ⊆ closedBall c (4 * r) ∧ ContDiff ℝ ∞ t ∧
      (∀ w, IsLocalSolution ((if w = a then 1 else 0) - if w = b then 1 else 0)
        (fun z => exp (l z)) t w) ∧
      ∀ θ H : ℂ → ℂ, (∀ z ∈ ball c (5 * r), HasDerivAt H (θ z) z) →
        ∫ z, t z * θ z = π * (H a - H b) := by
  obtain ⟨β, hβi, hβo⟩ : ∃ β : ContDiffBump c, β.rIn = 3 * r ∧ β.rOut = 4 * r :=
    ⟨⟨3 * r, 4 * r, by positivity, by linarith⟩, rfl, rfl⟩
  set β' : ℂ → ℂ := fun w => (β w : ℂ) with hβ'
  have hβs : ContDiff ℝ ∞ β' := ofRealCLM.contDiff.comp β.contDiff
  set M : ℂ → ℂ := fun z => log ((z - a) / (z - b)) with hM
  have hβ1 : ∀ w ∈ ball c (3 * r), β' =ᶠ[𝓝 w] fun _ => 1 := fun w hw => by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    simp [hβ', β.one_of_mem_closedBall (hβi ▸ ball_subset_closedBall hz)]
  have hβ0 : ∀ w ∉ closedBall c (4 * r), β' =ᶠ[𝓝 w] fun _ => 0 := fun w hw => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with z hz
    simp [hβ', β.zero_of_le_dist (hβo ▸ (not_le.1 fun h => hz (mem_closedBall.2 h)).le)]
  have hsub : ball c r ⊆ ball c (3 * r) := ball_subset_ball (by linarith)
  have hMs : ∀ w ∉ ball c r, ContDiffAt ℝ ∞ M w := fun w hw => by
    have hwb : w - b ≠ 0 := sub_ne_zero.2 fun h => hw (h ▸ hb)
    exact ((contDiffAt_log (div_mem_slitPlane ha hb hw)).comp w ((contDiffAt_id.sub
      contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const) hwb)).restrict_scalars ℝ
  have ht : ∀ w ∈ ball c (3 * r), (fun z => wirtingerBar β' z * M z) =ᶠ[𝓝 w] fun _ => 0 := by
    intro w hw
    filter_upwards [(hβ1 w hw).eventuallyEq_nhds] with z hz
    rw [(wirtinger_congr hz).2, (wirtinger_of_differentiableAt (differentiableAt_const 1)).2,
      zero_mul]
  refine ⟨fun z => β' z * M z, fun z => wirtingerBar β' z * M z, fun w hw => ?_, fun w hw => ?_,
    contDiff_iff_contDiffAt.2 fun w => ?_, fun w => ?_, fun θ H hH => ?_⟩
  · by_contra h
    exact hw (by simp only [(hβ0 w h).self_of_nhds, zero_mul])
  · by_contra h
    exact hw (by
      simp only [(wirtinger_congr (hβ0 w h)).2,
        (wirtinger_of_differentiableAt (differentiableAt_const 0)).2, zero_mul])
  · by_cases hw : w ∈ ball c r
    · exact contDiffAt_const.congr_of_eventuallyEq (ht w (hsub hw))
    · exact (contDiff_wirtinger hβs).2.contDiffAt.mul (hMs w hw)
  · by_cases hw : w ∈ ball c (3 * r)
    · have h1 := (isLocalSolution_sub a w).mul (isLocalSolution_sub b w).inv
      rw [← sub_eq_add_neg] at h1
      refine isLocalSolution_congr h1 ?_ ((ht w hw).trans (Eventually.of_forall fun z => by simp))
      have hne : ∀ e : ℂ, ∀ᶠ z in 𝓝[≠] w, z ≠ e := fun e => by
        by_cases he : w = e
        · exact he ▸ self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds he)
      filter_upwards [nhdsWithin_le_nhds (hβ1 w hw), hne a, hne b] with z hz hza hzb
      rw [hz, one_mul, exp_log (div_ne_zero (sub_ne_zero.2 hza) (sub_ne_zero.2 hzb)), Pi.mul_apply,
        Pi.inv_apply, div_eq_mul_inv]
    · have hw' : w ∉ ball c r := fun h => hw (hsub h)
      rw [if_neg fun h : w = a => hw' (h ▸ ha), if_neg fun h : w = b => hw' (h ▸ hb), sub_zero]
      refine isLocalSolution_congr (isLocalSolution_exp (hβs.contDiffAt.mul (hMs w hw')))
        (Eventually.of_forall fun z => rfl) ?_
      have hfar : ∀ᶠ z in 𝓝 w, z ∉ closedBall c r := isClosed_closedBall.isOpen_compl.mem_nhds
        fun h => hw (closedBall_subset_ball (by linarith) h)
      filter_upwards [hfar] with z hz
      have hz' : z ∉ ball c r := fun h => hz (ball_subset_closedBall h)
      have hd := hasDerivAt_log_div (div_mem_slitPlane ha hb hz')
        (sub_ne_zero.2 fun h => hz' (h ▸ ha)) (sub_ne_zero.2 fun h => hz' (h ▸ hb))
      rw [(wirtinger_mul (hβs.differentiable (by simp) z)
          (hd.differentiableAt.restrictScalars ℝ)).2,
        (wirtinger_of_differentiableAt hd.differentiableAt).2, mul_zero, add_zero]
  · exact integral_wirtingerBar_mul_log hr ha hb β hβi hβo hH

/-! ### Weak solutions on the quotient -/

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}

/-- A weak solution `f` of the divisor `D` on the quotient with its `∂̄`-logarithmic derivative `s`,
which pairs with the holomorphic one-forms to `π P`. -/
structure IsInvariantSolution (ι : Γ →* SL(2, ℝ)) (D : ℂ → ℤ) (f s : ℂ → ℂ)
    (P : differentials ι → ℂ) : Prop where
  isLocal : ∀ z ∈ upperHalfPlaneSet, IsLocalSolution (D z) f s z
  apply_moebius : ∀ γ, ∀ z ∈ upperHalfPlaneSet, f (moebius (ι γ) z) = f z
  contDiffOn : ContDiffOn ℝ ∞ s upperHalfPlaneSet
  isEquivariantForm : IsEquivariantForm ι (1 : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) fun z => conj (s z)
  integral_eq : ∀ χ, IsCutoff ι χ → ∀ q, ∫ z, χ z • (s z * q.1 z) = π * P q

/-- Holomorphic one-forms as equivariant forms. -/
theorem isEquivariantForm_differentials (q : differentials ι) :
    IsEquivariantForm ι (1 : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) q.1 := fun γ z hz => by
  rw [q.2.2.1 γ z hz, deriv_moebius_eq _ hz, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hz))]
  rfl

/-- Weak solutions multiply. -/
theorem IsInvariantSolution.mul {D D' : ℂ → ℤ} {f f' s s' : ℂ → ℂ} {P P' : differentials ι → ℂ}
    (h : IsInvariantSolution ι D f s P) (h' : IsInvariantSolution ι D' f' s' P') :
    IsInvariantSolution ι (D + D') (f * f') (s + s') (P + P') where
  isLocal z hz := (h.isLocal z hz).mul (h'.isLocal z hz)
  apply_moebius γ z hz := by
    rw [Pi.mul_apply, h.apply_moebius γ z hz, h'.apply_moebius γ z hz, Pi.mul_apply]
  contDiffOn := h.contDiffOn.add h'.contDiffOn
  isEquivariantForm γ z hz := by
    have e := h.isEquivariantForm γ z hz
    have e' := h'.isEquivariantForm γ z hz
    simp only [Pi.add_apply, map_add, smul_add, e, e']
  integral_eq χ hχ q := by
    have hi : ∀ {s : ℂ → ℂ}, ContDiffOn ℝ ∞ s upperHalfPlaneSet →
        Integrable fun z => χ z • (s z * q.1 z) := fun hs =>
      (ContinuousOn.continuous_of_tsupport_subset (hχ.contDiff.continuous.continuousOn.smul
        (hs.continuousOn.mul q.2.1.continuousOn)) isOpen_upperHalfPlaneSet
        ((tsupport_smul_subset_left _ _).trans hχ.tsupport_subset)).integrable_of_hasCompactSupport
        hχ.hasCompactSupport.smul_right
    rw [Pi.add_apply, mul_add, ← h.integral_eq χ hχ q, ← h'.integral_eq χ hχ q,
      ← integral_add (hi h.contDiffOn) (hi h'.contDiffOn)]
    simp only [Pi.add_apply, add_mul, smul_add]

/-- Two points of a small disc carry a weak solution. -/
theorem exists_isInvariantSolution_of_mem_ball (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {a b c : ℂ} {r : ℝ}
    (hr : 0 < r) (hc : ball c (5 * r) ⊆ upperHalfPlaneSet) (ha : a ∈ ball c r) (hb : b ∈ ball c r) :
    ∃ f s, IsInvariantSolution ι (orbitDivisor ι a - orbitDivisor ι b) f s
      fun q => primitive q a - primitive q b := by
  obtain ⟨l, t, hl, ht, hts, hloc, hint⟩ := exists_dipole_plane hr ha hb
  set L := closedBall c (4 * r) with hL
  have hLc : IsCompact L := isCompact_closedBall _ _
  have hLU : L ⊆ upperHalfPlaneSet := (closedBall_subset_ball (by linarith)).trans hc
  set F : ℂ → ℂ := fun z => conj (t z) with hF
  have hFL : Function.support F ⊆ L := fun z hz => ht fun h0 => hz (by simp [hF, h0])
  set s : ℂ → ℂ := fun z => conj (formSum ι (1 : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) F z) with hs
  set f : ℂ → ℂ := fun z => exp (periodize ι (fun _ => l) z) with hf
  -- the sums are finite near a point
  have hfin : ∀ z ∈ upperHalfPlaneSet, ∃ S : Finset Γ, (∀ γ, moebius (ι γ) z ∈ L → γ ∈ S) ∧
      ∀ᶠ w in 𝓝 z, f w = ∏ γ ∈ S, exp (l (moebius (ι γ) w)) ∧
        s w = ∑ γ ∈ S, t (moebius (ι γ) w) * conj (deriv (moebius (ι γ)) w) := by
    intro z hz
    obtain ⟨S, hS⟩ := exists_finset_nhds h hLc hLU hz
    refine ⟨S, hS.self_of_nhds, hS.mono fun w hw => ⟨?_, ?_⟩⟩
    · rw [hf, ← exp_sum]
      exact congrArg exp (finsum_eq_sum_of_support_subset _ fun γ hγ => hw γ (hl hγ))
    · simp only [hs, formSum]
      rw [finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => hw γ (hFL fun h0 => hγ (by
        simp only [h0, map_zero, smul_zero])), map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp [hF, mul_comm]
  have haL : a ∈ L := ball_subset_closedBall (ball_subset_ball (by linarith) ha)
  have hbL : b ∈ L := ball_subset_closedBall (ball_subset_ball (by linarith) hb)
  have hcount : ∀ p ∈ L, ∀ z ∈ upperHalfPlaneSet, ∀ S : Finset Γ,
      (∀ γ, moebius (ι γ) z ∈ L → γ ∈ S) →
        ∑ γ ∈ S, (if moebius (ι γ) z = p then (1 : ℤ) else 0) = orbitDivisor ι p z := by
    intro p hp z hz S hS
    by_cases he : ∃ γ, moebius (ι γ) p = z
    · obtain ⟨δ, hδ⟩ := exists_moebius_symm (hLU hp) he
      rw [orbitDivisor_of_mem he, Finset.sum_eq_single δ (fun γ _ hγ => if_neg fun h' => hγ ?_)
        fun hn => absurd (hS δ (hδ ▸ hp)) hn, if_pos hδ]
      refine inv_mul_eq_one.1 (hfree _ z hz ?_) |>.symm
      rw [map_mul, moebius_mul _ _ hz, h', ← hδ, map_inv, moebius_inv_moebius _ hz]
    · rw [orbitDivisor_of_notMem he]
      exact Finset.sum_eq_zero fun γ _ => if_neg fun h' => he (exists_moebius_symm hz ⟨γ, h'⟩)
  refine ⟨f, s, fun z hz => ?_, fun γ z hz => ?_, fun z hz => ?_, ?_, fun χ hχ q => ?_⟩
  · obtain ⟨S, hS, hev⟩ := hfin z hz
    have h1 := isLocalSolution_prod (S := S) fun γ _ => (hloc (moebius (ι γ) z)).comp
      (analyticAt_moebius (ι γ) hz).1 (analyticAt_moebius (ι γ) hz).2
      (F' := fun w => exp (l (moebius (ι γ) w))) (Eventually.of_forall fun w => rfl)
      (s' := fun w => t (moebius (ι γ) w) * conj (deriv (moebius (ι γ)) w))
      (Eventually.of_forall fun w => rfl)
    rw [Finset.sum_sub_distrib, hcount a haL z hz S hS, hcount b hbL z hz S hS] at h1
    exact isLocalSolution_congr h1
      (nhdsWithin_le_nhds (hev.mono fun w hw => by rw [hw.1, Finset.prod_apply]))
      (hev.mono fun w hw => by rw [hw.2, Finset.sum_apply])
  · rw [hf]
    exact congrArg exp (periodize_moebius _ γ hz)
  · obtain ⟨S, -, hev⟩ := hfin z hz
    refine (ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun γ _ => ?_)
      (hev.mono fun w hw => hw.2)).contDiffWithinAt
    have h1 := (analyticAt_moebius (ι γ) hz).1
    exact (hts.contDiffAt.comp z (h1.contDiffAt.restrict_scalars ℝ)).mul
      (conjCLE.contDiff.contDiffAt.comp z (h1.deriv.contDiffAt.restrict_scalars ℝ))
  · simpa only [hs, conj_conj] using isEquivariantForm_formSum h hLc hLU hFL
  · set ψ : ℂ → ℂ := fun z => χ z • q.1 z with hψ
    have hψU : tsupport ψ ⊆ upperHalfPlaneSet :=
      (tsupport_smul_subset_left _ _).trans hχ.tsupport_subset
    have hψc : Continuous ψ := ContinuousOn.continuous_of_tsupport_subset
      (hχ.contDiff.continuous.continuousOn.smul q.2.1.continuousOn) isOpen_upperHalfPlaneSet hψU
    have hFi : Integrable F :=
      (Complex.continuous_conj.comp hts.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hLc hFL)
    have key := integral_inner_formSum (R := (1 : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ))) h hLc hLU hFi hFL hψc
      hχ.hasCompactSupport.smul_right hψU
    have e1 : ∀ z, inner ℂ (ψ z) (formSum ι (1 : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) F z) =
        conj (χ z • (s z * q.1 z)) := fun z => by
      simp [hψ, hs, Complex.real_smul]
      ring
    have e2 : ∀ z, inner ℂ (formSum ι (1 : Γ →* (ℂ ≃ₗᵢ[ℂ] ℂ)) ψ z) (F z) =
        conj (t z * q.1 z) := fun z => by
      by_cases hz : t z = 0
      · simp [hF, hz]
      · rw [hχ.formSum_smul h (isEquivariantForm_differentials q) (hLU (ht hz))]
        simp [hF]
    simp only [e1, e2, integral_conj] at key
    rw [(starRingEnd ℂ).injective key]
    exact hint _ _ fun z hz => hasDerivAt_primitive q (hc hz)

/-- **Weak solutions** of the difference of any two orbits exist. -/
theorem exists_isInvariantSolution (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {a b : ℂ}
    (ha : a ∈ upperHalfPlaneSet) (hb : b ∈ upperHalfPlaneSet) :
    ∃ f s, IsInvariantSolution ι (orbitDivisor ι a - orbitDivisor ι b) f s
      fun q => primitive q a - primitive q b := by
  refine convex_upperHalfPlaneSet.isPreconnected.induction₂' (fun a b => ∃ f s,
    IsInvariantSolution ι (orbitDivisor ι a - orbitDivisor ι b) f s
      fun q => primitive q a - primitive q b) (fun x hx => ?_) (fun x y z _ _ _ => ?_) ha hb
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_upperHalfPlaneSet.mem_nhds hx)
    have hr : 0 < ε / 5 := by positivity
    have hc : ball x (5 * (ε / 5)) ⊆ upperHalfPlaneSet := by
      rwa [mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)]
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x hr)] with y hy
    exact ⟨exists_isInvariantSolution_of_mem_ball h hfree hr hc (mem_ball_self hr) hy,
      exists_isInvariantSolution_of_mem_ball h hfree hr hc hy (mem_ball_self hr)⟩
  · rintro ⟨f, s, h1⟩ ⟨f', s', h2⟩
    refine ⟨f * f', s + s', ?_⟩
    convert h1.mul h2 using 1
    · abel
    · exact funext fun q => (sub_add_sub_cancel _ _ _).symm

end FurtherTheory.Faithful
