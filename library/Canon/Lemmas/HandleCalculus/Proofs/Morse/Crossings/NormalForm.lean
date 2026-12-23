/-
The derivative of a link at a crossing brought to normal form by a change of the source.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Approach

/-!
# The normal form of the derivative at a crossing

Links pushed to one side of their only crossing stay joined along a family whose members meet the
normal line of the push only at the crossing.  A linear change of the source coordinates, through
linear maps with injective normal part, makes the normal derivatives at the crossing the vectors
of the axis and of the push, and keeps the cores.

## Main results

* `HandleCalculus.Cerf.eventually_isGermJoined_pushFamily`.
* `HandleCalculus.Cerf.exists_normalForm`.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology ComplexConjugate

namespace HandleCalculus.Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {m k : ℕ} {τ : Fin k → ℝ × ℂ → N}

/-- Coordinates smooth for the product models are smooth. -/
theorem contDiffAt_of_contMDiffAt_prodModels {Γ : ℝ × ℂ → ℝ × ℂ} {q : ℝ × ℂ}
    (h : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ Γ q) :
    ContDiffAt ℝ ∞ Γ q := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffAt

/-- The straight position at a crossing: the core along the real axis of the normal plane, framed
by the direction of the push and, turned by `e`, by the circle. -/
def straightMap (e : ℝ) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (e • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).prod
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight Complex.I)

/-- The straight position in formulas. -/
theorem straightMap_apply (e s : ℝ) (w : ℂ) :
    straightMap e (s, w) = (e * w.im, (s : ℂ) + w.re * Complex.I) := by
  simp [straightMap, Complex.real_smul]

/-- A real linear map of the plane is the sum of a complex linear and a conjugate linear one. -/
theorem exists_eq_mul_add_mul_conj (A : ℂ →L[ℝ] ℂ) :
    ∃ α β : ℂ, ∀ w, A w = α * w + β * conj w := by
  refine ⟨(A 1 - Complex.I * A Complex.I) / 2, (A 1 + Complex.I * A Complex.I) / 2, fun w => ?_⟩
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp [Complex.real_smul]
  have hc : conj w = (w.re : ℂ) - w.im * Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  conv_rhs => rw [hc, show w = (w.re : ℂ) + w.im * Complex.I from (Complex.re_add_im w).symm]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- An injective one has parts of different sizes. -/
theorem norm_ne_norm_of_injective {α β : ℂ} (h : Injective fun w => α * w + β * conj w) :
    ‖α‖ ≠ ‖β‖ := by
  intro he
  rcases eq_or_ne α 0 with rfl | hα
  · have hβ : β = 0 := norm_eq_zero.1 (by simpa using he.symm)
    subst hβ
    exact one_ne_zero (h (a₁ := 1) (a₂ := 0) (by simp))
  · set r := -β / α
    have hr : conj r * r = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_div, norm_neg, ← he,
        div_self (norm_ne_zero_iff.2 hα)]
      simp
    obtain ⟨w, hw0, hw⟩ : ∃ w : ℂ, w ≠ 0 ∧ w = r * conj w := by
      by_cases h1 : r = -1
      · exact ⟨Complex.I, Complex.I_ne_zero, by simp [h1]⟩
      · refine ⟨1 + r, fun h0 => h1 (eq_neg_of_add_eq_zero_right h0), ?_⟩
        rw [map_add, map_one, mul_add, mul_one, mul_comm r, hr, add_comm]
    refine hw0 (h (a₁ := w) (a₂ := 0) ?_)
    simp only [map_zero, mul_zero, add_zero]
    calc α * w + β * conj w = α * (r * conj w) + β * conj w := by rw [← hw]
      _ = 0 := by simp only [r]; field_simp; ring

variable [T2Space N]

/-- Along a family of links whose members meet the line of the push only at their one crossing,
the links pushed to a side are joined. -/
theorem eventually_isGermJoined_pushFamily (hτ : IsTubes τ) {K : ℝ → Fin m → ℝ × ℂ → N}
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ v i t w, K v i (t + 2 * π, w) = K v i (t, w))
    (hcores : ∀ v ∈ Icc (0 : ℝ) 1, IsCores (K v)) {i : Fin m} {a : Fin k}
    (honly : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j b s t, K v j (s, 0) = τ b (t, 0) →
      j = i ∧ ∃ n : ℤ, s = n * (2 * π))
    (hloc : ∀ v ∈ Icc (0 : ℝ) 1, ∀ᶠ q : ℝ × ℝ in 𝓝 (v, 0), q.1 ∈ Icc (0 : ℝ) 1 →
      ∃ ζ : ℝ × ℂ, τ a ζ = K q.1 i (q.2, 0) ∧ ‖ζ.2‖ ≤ 1 ∧ (ζ.2.re = 0 → ζ.2 = 0)) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), IsGermJoined τ (fun j p => sidePush τ u (K 0 j p))
      fun j p => sidePush τ u (K 1 j p) := by
  set F : ℝ × ℝ → Fin m → ℝ × ℂ → N := fun vu j p => sidePush τ vu.2 (K vu.1 j p)
  have hF : ∀ j, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : (ℝ × ℝ) × ℝ × ℂ => F q.1 j q.2 := fun j =>
    contMDiff_push_comp hτ isTubeCutoff_unitCutoff
      (contMDiff_const.prodMk (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
        contDiff_const).contMDiff.comp contMDiff_fst))
      ((hK j).comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  have hFper : ∀ vu j t w, F vu j (t + 2 * π, w) = F vu j (t, w) := fun vu j t w => by
    simp only [F, hper]
  have hF0 : ∀ v : ℝ, F (v, 0) = K v := fun v => by
    funext j p
    simp [F, sidePush_zero hτ]
  obtain ⟨U, hU, hSU, hUc⟩ := exists_isCores hF hFper (isCompact_Icc.prod isCompact_singleton)
    (S := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) (by
      rintro ⟨v, u⟩ ⟨hv, rfl : u = 0⟩
      rw [hF0]
      exact hcores v hv)
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU hSU
  have hoff := eventually_off_of_local hτ (fun j => (hF j).continuous) hFper (i := i)
    (fun v hv j b s t h => honly v hv j b s t (by rwa [hF0] at h)) fun v hv => by
      have hc : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2) := by fun_prop
      filter_upwards [(hc.tendsto ((v, 0), 0)).eventually (hloc v hv)] with q hq hne hv' b t he
      obtain ⟨ζ, hζ, hζ1, hζ0⟩ := hq hv'
      have he' : τ a (ζ.1, ζ.2 + q.1.2 * Complex.I) = τ b (t, 0) := by
        rw [← sidePush_apply hτ _ _ hζ1, hζ]
        exact he
      obtain ⟨-, hz, -⟩ := hτ.injective a b _ _ _ _ he'
      have h1 : ζ.2 = 0 := hζ0 (by simpa using congrArg Complex.re hz)
      rw [h1, zero_add] at hz
      exact hne (by simpa using congrArg Complex.im hz)
  filter_upwards [hoff, eventually_nhdsWithin_of_eventually_nhds (hB.mem_nhds (hB0 rfl))]
    with u hu huB
  exact isGermJoined_of_family hτ (K := fun v => F (v, u))
    (fun j => (hF j).comp (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd))
    (fun v => hFper _) (fun v hv => hUc _ (hAB (mk_mem_prod (hA hv) huB))) hu

/-- Near the crossing the core meets the normal line of the push only at the crossing. -/
theorem eventually_re_eq_zero {z : ℝ → ℂ} (hz : HasDerivAt z 1 0) (h0 : z 0 = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ‖z s‖ ≤ 1 ∧ ((z s).re = 0 → z s = 0) := by
  filter_upwards [hz.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num),
    hz.continuousAt.norm.eventually_le_const (show ‖z 0‖ < 1 by simp [h0])] with s hs hs1
  refine ⟨hs1, fun hre => ?_⟩
  have h := (Complex.abs_re_le_norm _).trans hs
  simp [h0, hre] at h
  rcases eq_or_ne s 0 with rfl | hne
  · exact h0
  · linarith [abs_pos.2 hne]

/-- By linear changes of the source a link with one crossing becomes one with straight derivative
there, and pushed to either side it stays joined. -/
theorem exists_normalForm (hτ : IsTubes τ) {G : Fin m → ℝ × ℂ → N} (hG : IsCores G) {i : Fin m}
    {a : Fin k} {Γ : ℝ × ℂ → ℝ × ℂ} (hΓ : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ Γ q) (hΓ0 : Γ 0 = 0)
    (hev : ∀ᶠ q in 𝓝 0, τ a (Γ q) = G i q) (hs : (fderiv ℝ Γ 0 (1, 0)).2 = 1)
    (honly : ∀ j b s t, G j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s = n * (2 * π)) :
    ∃ (G' : Fin m → ℝ × ℂ → N) (Γ' : ℝ × ℂ → ℝ × ℂ) (e : ℝ), (e = 1 ∨ e = -1) ∧ IsCores G' ∧
      (∀ j b s t, G' j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s = n * (2 * π)) ∧
      (∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ Γ' q) ∧ Γ' 0 = 0 ∧ (∀ᶠ q in 𝓝 0, τ a (Γ' q) = G' i q) ∧
      (∀ w, fderiv ℝ Γ' 0 (0, w) = straightMap e (0, w)) ∧ (fderiv ℝ Γ' 0 (1, 0)).2 = 1 ∧
      ∀ᶠ u in 𝓝[≠] (0 : ℝ), IsGermJoined τ (fun j p => sidePush τ u (G j p))
        fun j p => sidePush τ u (G' j p) := by
  set D := fderiv ℝ Γ 0
  have hD : Bijective D := bijective_fderiv_coord (a := a) (p := 0) hτ (hG.mfderiv_bijective i 0)
    hΓ.self_of_nhds hev
  set De : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (LinearEquiv.ofBijective D.toLinearMap hD).toContinuousLinearEquiv
  -- the maps which take the normal plane to the straight one
  set M : ℝ → ℂ →L[ℝ] ℝ × ℂ := fun e =>
    (De.symm : ℝ × ℂ →L[ℝ] ℝ × ℂ).comp ((straightMap e).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))
  have hM : ∀ e w, D (M e w) = straightMap e (0, w) := fun e w => De.apply_symm_apply _
  have hinj : Injective fun w => (M 1 w).2 := by
    intro w w' h
    refine sub_eq_zero.1 ?_
    set d := w - w'
    have hd : (M 1 d).2 = 0 := by
      rw [map_sub, Prod.snd_sub]
      exact sub_eq_zero.2 h
    have he : D (M 1 d) = (M 1 d).1 • D (1, 0) := by
      rw [← map_smul]
      congr 1
      ext <;> simp [hd]
    rw [hM, straightMap_apply] at he
    have h2 := congrArg Prod.snd he
    rw [Prod.smul_snd, hs] at h2
    have hl : (M 1 d).1 = 0 := by simpa using (congrArg Complex.re h2).symm
    rw [hl, zero_smul] at he
    simp [Prod.ext_iff, Complex.ext_iff] at he
    exact Complex.ext he.2 he.1
  obtain ⟨α₁, β₁, hαβ⟩ :=
    exists_eq_mul_add_mul_conj ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (M 1))
  have hαβ' : ∀ w, (M 1 w).2 = α₁ * w + β₁ * conj w := hαβ
  -- the orientation
  obtain ⟨e, α, β, he, hlt, hA⟩ : ∃ (e : ℝ) (α β : ℂ), (e = 1 ∨ e = -1) ∧ ‖β‖ < ‖α‖ ∧
      ∀ w, (M e w).2 = α * w + β * conj w := by
    rcases lt_or_gt_of_ne (norm_ne_norm_of_injective (α := α₁) (β := β₁)
        fun w w' h => hinj ((hαβ' w).trans (h.trans (hαβ' w').symm))) with h | h
    · refine ⟨-1, β₁, α₁, Or.inr rfl, h, fun w => ?_⟩
      have hw : straightMap (-1) (0, w) = straightMap 1 (0, conj w) := by
        simp [straightMap_apply]
      have hMe : M (-1) w = M 1 (conj w) := congrArg De.symm hw
      rw [hMe, hαβ', Complex.conj_conj, add_comm]
    · exact ⟨1, α₁, β₁, Or.inl rfl, h, hαβ'⟩
  have hα : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg β).trans_lt hlt)
  set av : ℝ → ℂ := fun v => Complex.exp (v * Complex.log α)
  set bv : ℝ → ℂ := fun v => v * (β / α) * av v
  set Ψ : ℝ → ℝ × ℂ → ℝ × ℂ := fun v p => (p.1 + v * (M e p.2).1, av v * p.2 + bv v * conj p.2)
  have hΨ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => Ψ q.1 q.2 := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2 := contDiff_snd.snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => av q.1 :=
      Complex.contDiff_exp.comp (h2.mul contDiff_const)
    exact (contDiff_snd.fst.add (contDiff_fst.mul ((M e).contDiff.comp h1).fst)).prodMk
      ((h3.mul h1).add (((h2.mul contDiff_const).mul h3).mul (Complex.conjCLE.contDiff.comp h1)))
  have hΨp : ∀ v t w, Ψ v (t + 2 * π, w) = Ψ v (t, w) + (2 * π, 0) := fun v t w => by
    simp [Ψ]
    ring
  have hΨ0 : ∀ v s, Ψ v (s, 0) = (s, 0) := fun v s => by simp [Ψ]
  set L : ℝ → ℝ × ℂ →L[ℝ] ℝ × ℂ := fun v =>
    ((ContinuousLinearMap.fst ℝ ℝ ℂ) + v • ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp
        ((M e).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))).prod
      (((av v) • ContinuousLinearMap.id ℝ ℂ + bv v • (Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hL : ∀ v p, Ψ v p = L v p := fun v p => rfl
  have hLi : ∀ v ∈ Icc (0 : ℝ) 1, Bijective (L v) := fun v hv => by
    have hi : Injective (L v) := (injective_iff_map_eq_zero _).2 fun p hp => by
      rw [← hL] at hp
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hp
      have hav : av v ≠ 0 := Complex.exp_ne_zero _
      have hw : p.2 = 0 := by
        by_contra hw
        have h3 := congrArg norm (eq_neg_of_add_eq_zero_left h2)
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj] at h3
        have h4 : ‖bv v‖ < ‖av v‖ := by
          have h5 : v * (‖β‖ / ‖α‖) < 1 := by
            refine (mul_le_of_le_one_left (by positivity) hv.2).trans_lt ?_
            rwa [div_lt_one (norm_pos_iff.2 hα)]
          simpa [bv, abs_of_nonneg hv.1] using
            mul_lt_of_lt_one_left (norm_pos_iff.2 hav) h5
        exact h4.ne' (mul_right_cancel₀ (norm_ne_zero_iff.2 hw) h3)
      rw [hw] at h1
      simp at h1
      exact Prod.ext h1 hw
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (L v).toLinearMap)).1 hi⟩
  set K : ℝ → Fin m → ℝ × ℂ → N := fun v j => G j ∘ Ψ v
  have hKc : ∀ v ∈ Icc (0 : ℝ) 1, IsCores (K v) := fun v hv =>
    isCores_comp (S := {0}) hG.contMDiff hG.periodic
      (fun j s w hw => by rw [mem_singleton_iff] at hw; rw [hw]; exact hG.mfderiv_bijective j s)
      (fun j l s t w hw w' hw' h => by
        rw [mem_singleton_iff] at hw hw'
        subst hw hw'
        exact ⟨(hG.injective j l s t h).1, rfl, (hG.injective j l s t h).2⟩)
      (fun _ => hΨ.comp (contDiff_const.prodMk contDiff_id)) (fun _ => hΨp v)
      (fun _ s t h => by simpa [hΨ0] using h)
      (fun _ s => by
        rw [show Ψ v = L v from funext (hL v), (L v).fderiv]
        exact hLi v hv)
      fun _ s => by simp [hΨ0]
  have hKonly : ∀ v j b s t, K v j (s, 0) = τ b (t, 0) → j = i ∧ ∃ n : ℤ, s = n * (2 * π) :=
    fun v j b s t h => honly j b s t (by rwa [show K v j (s, 0) = G j (Ψ v (s, 0)) from rfl,
      hΨ0] at h)
  have hL0 : ∀ v, Ψ v 0 = 0 := fun v => hΨ0 v 0
  have hfun : Ψ 1 = L 1 := funext (hL 1)
  have hcL : Tendsto (Ψ 1) (𝓝 0) (𝓝 0) := by
    simpa [hfun] using (L 1).continuous.tendsto 0
  refine ⟨K 1, Γ ∘ Ψ 1, e, he, hKc 1 (right_mem_Icc.2 zero_le_one), hKonly 1, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · filter_upwards [hcL.eventually hΓ] with q hq
    exact hq.comp q (hΨ.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  · simp [hL0, hΓ0]
  · exact hcL.eventually hev
  · intro w
    have hd : HasFDerivAt (Γ ∘ L 1) (D.comp (L 1)) 0 := by
      refine HasFDerivAt.comp 0 ?_ (L 1).hasFDerivAt
      rw [map_zero]
      exact (hΓ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [hfun, hd.fderiv, ContinuousLinearMap.comp_apply, ← hL]
    have h1 : av 1 = α := by simp [av, Complex.exp_log hα]
    have h2 : bv 1 = β := by simp [bv, h1, hα]
    rw [show Ψ 1 (0, w) = M e w from Prod.ext (by simp [Ψ]) (by simp [Ψ, h1, h2, hA]), hM]
  · have hd : HasFDerivAt (Γ ∘ L 1) (D.comp (L 1)) 0 := by
      refine HasFDerivAt.comp 0 ?_ (L 1).hasFDerivAt
      rw [map_zero]
      exact (hΓ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [hfun, hd.fderiv, ContinuousLinearMap.comp_apply, ← hL, hΨ0, hs]
  · have hloc : ∀ v ∈ Icc (0 : ℝ) 1, ∀ᶠ q : ℝ × ℝ in 𝓝 (v, 0), q.1 ∈ Icc (0 : ℝ) 1 →
        ∃ ζ : ℝ × ℂ, τ a ζ = K q.1 i (q.2, 0) ∧ ‖ζ.2‖ ≤ 1 ∧ (ζ.2.re = 0 → ζ.2 = 0) := by
      intro v _
      have hline : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (1, 0) 0 :=
        (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
      have hz : HasDerivAt (fun s : ℝ => (Γ (s, 0)).2) 1 0 := by
        have h := ((hΓ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.snd).comp_hasDerivAt
          (0 : ℝ) (f := fun s : ℝ => ((s, 0) : ℝ × ℂ)) (by simpa using hline)
        exact h.congr_deriv hs
      have hsnd : Tendsto (fun q : ℝ × ℝ => ((q.2, 0) : ℝ × ℂ)) (𝓝 (v, 0)) (𝓝 0) := by
        have h : Continuous fun q : ℝ × ℝ => ((q.2, 0) : ℝ × ℂ) := by fun_prop
        simpa [Prod.mk_zero_zero] using h.tendsto (v, 0)
      filter_upwards [hsnd.eventually hev, (continuous_snd.tendsto (v, (0 : ℝ))).eventually
        (eventually_re_eq_zero hz (by simp [Prod.mk_zero_zero, hΓ0]))] with q hq hq' _
      refine ⟨Γ (q.2, 0), ?_, hq'⟩
      rw [show K q.1 i (q.2, 0) = G i (Ψ q.1 (q.2, 0)) from rfl, hΨ0, hq]
    have hj := eventually_isGermJoined_pushFamily hτ (K := K)
      (fun j => (hG.contMDiff j).comp (contMDiff_triple_of_contDiff hΨ))
      (fun v j t w => by
        show G j (Ψ v (t + 2 * π, w)) = G j (Ψ v (t, w))
        rw [hΨp, ← Prod.mk.eta (p := Ψ v (t, w)), Prod.mk_add_mk, add_zero, hG.periodic])
      hKc (fun v _ => hKonly v) hloc
    have h0 : K 0 = G := by
      funext j p
      simp [K, Ψ, av, bv]
    simpa [h0] using hj

end HandleCalculus.Cerf

end
