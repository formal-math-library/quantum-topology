/-
An end of generalized Dehn surgery develops by the model deformation.
-/
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.CuspedEnd

/-!
# An end of generalized Dehn surgery develops by the model deformation

If the developing map of a structure sends a neighbourhood of a cusp onto a deleted neighbourhood of
a geodesic, as a covering, then the section of this covering over the universal cover of the deleted
neighbourhood describes the end.

## Main statement

* `Published2.Links.HyperbolicStructures.IsCuspFrame.exists_isModelEnd_of_isTubeEnd`
-/

open Set Topology Filter
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

noncomputable section

namespace Published2.Links.HyperbolicStructures

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {m l : S.Γ} {g k : SL(2, ℂ)}
  {a b : ℂ} {P : DevelopingPair S.homeomorph}

/-- Two lifts of one map along the developing map agree on a preconnected set if they agree at one
point. -/
theorem eqOn_of_dev_eqOn {A : Type*} [TopologicalSpace A] {s : Set A} (hs : IsPreconnected s)
    {f₁ f₂ : A → UpperHalfSpace} (h₁ : ContinuousOn f₁ s) (h₂ : ContinuousOn f₂ s)
    (h : ∀ x ∈ s, P.dev (f₁ x) = P.dev (f₂ x)) {x : A} (hx : x ∈ s) (hfx : f₁ x = f₂ x) :
    EqOn f₁ f₂ s :=
  (T2Space.isSeparatedMap P.dev).eqOn_of_comp_eqOn (isLocalHomeomorph_dev P).isLocallyInjective hs
    h₁ h₂ h hx hfx

/-- **The image of an injective change of coordinates stays away from the axis.** Near a point that
develops to the axis the developing map is injective, so the rotation about the axis by the angle
`2 π` would give two points with the same image. -/
theorem IsModelMap.depth_ne_zero {c : ℝ} {u v : ℂ} {ψ : UpperHalfSpace → UpperHalfSpace}
    (h : IsModelMap P m l k 1 c u v ψ) (hinj : InjOn ψ {p | c < p.t}) {q : UpperHalfSpace}
    (hq : q ∈ closure (ψ '' {p | c < p.t})) : depth 1 (k⁻¹ • P.dev q) ≠ 0 := by
  intro h0
  have hz : (k⁻¹ • P.dev q).z = -1 := by
    have h1 := (div_eq_zero_iff.1 h0).resolve_right (UpperHalfSpace.t_pos _).ne'
    rw [one_mul, norm_eq_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hfix : ∀ θ : ℝ, cuspHolMatrix 1 (θ * Complex.I) • k⁻¹ • P.dev q = k⁻¹ • P.dev q := by
    intro θ
    refine UpperHalfSpace.ext ?_ ?_
    · rw [cuspHolMatrix, affineMatrix_smul_z, hz]
      linear_combination mul_expSlope (1 * (θ * Complex.I))
    · rw [cuspHolMatrix, affineMatrix_smul_t]
      simp
  obtain ⟨φ, hφq, hφ⟩ := isLocalHomeomorph_dev P q
  have hsymm : ∀ x ∈ φ.source, φ.symm (P.dev x) = x := fun x hx => by
    rw [hφ]
    exact φ.left_inv hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (φ.open_target.mem_nhds (x := P.dev q) (by
    rw [hφ]
    exact φ.map_source hφq))
  obtain ⟨_, ⟨hpφ, hpε⟩, p, hp, rfl⟩ := mem_closure_iff_nhds.1 hq
    (φ.source ∩ P.dev ⁻¹' Metric.ball (P.dev q) ε) (inter_mem (φ.open_source.mem_nhds hφq)
      (P.continuous_dev.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)))
  have hp' : c < p.t := hp
  have hmem : ∀ θ : ℝ, k • cuspDev 1 (shift (θ * Complex.I) p) ∈ φ.target := fun θ => hball (by
    have hpε' : dist (k • cuspDev 1 p) (P.dev q) < ε := by
      rw [← h.dev_apply p hp]
      exact hpε
    have e : cuspDev 1 (shift (θ * Complex.I) p) =
      cuspHolMatrix 1 (θ * Complex.I) • cuspDev 1 p := cuspDev_shift 1 (θ * Complex.I) p
    rw [Metric.mem_ball]
    refine lt_of_eq_of_lt ?_ hpε'
    rw [e, ← smul_inv_smul k (P.dev q), dist_smul, dist_smul, ← hfix θ, dist_smul, hfix θ])
  have hshift : Continuous fun θ : ℝ => shift (θ * Complex.I) p :=
    isOpenEmbedding_coords.isInducing.continuous_iff.2
      ((continuous_const.add (by fun_prop)).prodMk continuous_const)
  have heq := eqOn_of_dev_eqOn (P := P) isPreconnected_univ
    (f₁ := fun θ : ℝ => φ.symm (k • cuspDev 1 (shift (θ * Complex.I) p)))
    (f₂ := fun θ : ℝ => ψ (shift (θ * Complex.I) p))
    (φ.continuousOn_symm.comp_continuous ((moebius k).continuous.comp
      ((continuous_cuspDev 1).comp hshift)) hmem).continuousOn
    (h.continuousOn.comp_continuous hshift fun _ => hp').continuousOn
    (fun θ _ => by
      rw [h.dev_apply (shift (θ * Complex.I) p) hp', hφ]
      exact φ.right_inv (hmem θ)) (mem_univ 0) (by
        have e : shift (((0 : ℝ) : ℂ) * Complex.I) p = p := UpperHalfSpace.ext (by simp [shift]) rfl
        simp only [e]
        rw [← h.dev_apply p hp, hsymm _ hpφ]) (mem_univ (2 * Real.pi))
  have hturn : cuspDev 1 (shift (((2 * Real.pi : ℝ) : ℂ) * Complex.I) p) = cuspDev 1 p := by
    have hexp : Complex.exp (1 * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [one_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
    refine (cuspDev_shift 1 _ p).trans (UpperHalfSpace.ext ?_ ?_)
    · rw [cuspHolMatrix, affineMatrix_smul_z, hexp]
      linear_combination mul_expSlope (1 * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) + hexp
    · rw [cuspHolMatrix, affineMatrix_smul_t]
      simp
  simp only [hturn] at heq
  rw [← h.dev_apply p hp, hsymm _ hpφ] at heq
  have h1 := congrArg UpperHalfSpace.z
    (hinj (x₂ := shift (((2 * Real.pi : ℝ) : ℂ) * Complex.I) p) hp hp' heq)
  simp [shift, Real.pi_ne_zero] at h1

/-- The height of a developed point in the coordinate of the axis. -/
theorem inv_smul_cuspDev_t (p : UpperHalfSpace) :
    ((affineMatrix 0 (-1 / 1))⁻¹ • cuspDev 1 p).t = Real.exp (cuspTubeLog 1 p).re * p.t := by
  have hs : Real.sinh (cuspTubeCoord 1 p).2 = 1 / p.t := by
    rw [show (cuspTubeCoord 1 p).2 = Real.arsinh (1 / (‖(1 : ℂ)‖ * p.t)) from rfl, Real.sinh_arsinh,
      norm_one, one_mul]
  rw [cuspDev_eq_smul_axial one_ne_zero, inv_smul_smul, cuspTubeLog, Complex.add_re,
    Complex.ofReal_re, Real.exp_add, hs, Real.exp_log (one_div_pos.2 p.t_pos), mul_assoc,
    one_div_mul_cancel p.t_pos.ne']
  rfl

/-- A point is determined by its height and the logarithm of the developed point. -/
theorem eq_of_cuspTubeLog_eq {p q : UpperHalfSpace} (h : cuspTubeLog 1 p = cuspTubeLog 1 q)
    (ht : p.t = q.t) : p = q := by
  have e : UpperHalfSpace.mk (p.z + (q.z - p.z)) p.t p.t_pos = q :=
    UpperHalfSpace.ext (add_sub_cancel _ _) ht
  have h1 := cuspTubeLog_mk_add 1 (q.z - p.z) p
  rw [e, h, one_mul, left_eq_add, sub_eq_zero] at h1
  exact UpperHalfSpace.ext h1.symm ht

/-- **An end of generalized Dehn surgery develops by the model deformation.** If the developing map
of a structure covers a deleted neighbourhood of a geodesic at an end, a section over the universal
cover of this neighbourhood describes the end. -/
theorem IsCuspFrame.exists_isModelEnd_of_isTubeEnd (hg : IsCuspFrame m l g a b) {L₁ L₂ : ℂ}
    (h : P.IsTubeEnd m l L₁ L₂) :
    ∃ (k : SL(2, ℂ)) (c : ℝ) (ψ : UpperHalfSpace → UpperHalfSpace),
      IsModelEnd P m l g k 1 c L₁ L₂ ψ := by
  obtain ⟨g₁, g₂, g', r, N, ζ, h2, h1, hNm, hNl, himg, hcov, hax, hζ, hζe, hζs⟩ := h
  have ha : a ≠ 0 := hg.linearIndependent.ne_zero 0
  obtain ⟨T₂, hT₂0, hT₂⟩ := exists_forall_lt_t_smul_mem_horoball ha hg.apply_fst h2 h1 hNm
  obtain ⟨T₁, hT₁0, hT₁⟩ := exists_forall_mem_lt_t ha hg.apply_fst ((horoball_nonempty g₂).mono h2)
    h1 hNm
  obtain ⟨B, hB⟩ : ∃ B : Set UpperHalfSpace,
      B = (fun p : UpperHalfSpace => g • p) '' {p | T₂ < p.t} := ⟨_, rfl⟩
  have hBN : B ⊆ N := by
    rw [hB]
    rintro _ ⟨p, hp, rfl⟩
    exact h2 (hT₂ p hp)
  obtain ⟨p₀, hp₀B⟩ : B.Nonempty := by
    rw [hB]
    exact ⟨_, UpperHalfSpace.mk 0 (T₂ + 1) (by linarith), lt_add_one T₂, rfl⟩
  -- the section over the universal cover of the deleted neighbourhood
  have hmem : ∀ p ∈ N, P.dev p ∈ Metric.thickening r ((fun p => g' • p) '' {p | p.z = 0}) \
      ((fun p => g' • p) '' {p | p.z = 0}) := fun p hp => himg ▸ mem_image_of_mem _ hp
  rw [himg] at hcov
  obtain ⟨F, hF, hFd, hF0⟩ := exists_continuous_lift_of_isCoveringMapOn_tube
    (f := N.domRestrict P.dev) (e₀ := (⟨p₀, hBN hp₀B⟩ : N)) hcov (hmem _ (hBN hp₀B))
    (ζ₀ := ζ p₀) (hζe _ (hBN hp₀B))
  have hFd' : ∀ x, (g'⁻¹ • P.dev (F x).1).z = Complex.exp x.1.1 ∧
      (g'⁻¹ • P.dev (F x).1).t = x.1.2 := hFd
  have hΦmem : ∀ p ∈ N, Real.exp (ζ p).re < Real.sinh r * (g'⁻¹ • P.dev p).t := fun p hp => by
    have h := (mem_thickening_smul_setOf_z_eq_zero_iff g' r _).1 (hmem p hp).1
    rwa [hζe p hp, Complex.norm_exp] at h
  have hr : 0 < Real.sinh r := pos_of_mul_pos_left ((Real.exp_pos _).trans (hΦmem _ (hBN hp₀B)))
    (UpperHalfSpace.t_pos _).le
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / Real.sinh r := ⟨_, rfl⟩
  have hX : ∀ p : UpperHalfSpace, c < p.t → Real.exp (cuspTubeLog 1 p).re <
      Real.sinh r * (Real.exp (cuspTubeLog 1 p).re * p.t) := fun p hp => by
    rw [hc, div_lt_iff₀' hr] at hp
    nlinarith [Real.exp_pos (cuspTubeLog 1 p).re]
  obtain ⟨ψ, hψF⟩ : ∃ ψ : UpperHalfSpace → UpperHalfSpace, ∀ (p : UpperHalfSpace) (h : c < p.t),
      ψ p = (F ⟨(cuspTubeLog 1 p, Real.exp (cuspTubeLog 1 p).re * p.t), hX p h⟩).1 :=
    ⟨fun p => if h : c < p.t then
      (F ⟨(cuspTubeLog 1 p, Real.exp (cuspTubeLog 1 p).re * p.t), hX p h⟩).1 else p,
      fun p h => dif_pos h⟩
  have hψN : ∀ p : UpperHalfSpace, c < p.t → ψ p ∈ N := fun p hp => by
    rw [hψF p hp]
    exact Subtype.prop _
  have ht : Continuous fun q : UpperHalfSpace => q.t := continuous_snd.comp continuous_coords
  have hψc : ContinuousOn ψ {p | c < p.t} := by
    have hlog : Continuous fun p : {p : UpperHalfSpace // c < p.t} => cuspTubeLog 1 p.1 :=
      (continuous_cuspTubeLog one_ne_zero).comp continuous_subtype_val
    have hX' : Continuous fun p : {p : UpperHalfSpace // c < p.t} =>
        (⟨(cuspTubeLog 1 p.1, Real.exp (cuspTubeLog 1 p.1).re * p.1.t), hX p.1 p.2⟩ :
          {x : ℂ × ℝ // Real.exp x.1.re < Real.sinh r * x.2}) :=
      Continuous.subtype_mk (hlog.prodMk ((Real.continuous_exp.comp
        (Complex.continuous_re.comp hlog)).mul (ht.comp continuous_subtype_val))) _
    refine continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp (hF.comp hX')).congr fun p => ?_)
    exact (hψF p.1 p.2).symm
  obtain ⟨k, hk⟩ : ∃ k, k = g' * (affineMatrix 0 (-1 / 1))⁻¹ := ⟨_, rfl⟩
  have hψd : ∀ p : UpperHalfSpace, c < p.t → P.dev (ψ p) = k • cuspDev 1 p := fun p hp => by
    rw [hk, mul_smul, ← inv_smul_eq_iff, hψF p hp]
    refine UpperHalfSpace.ext ?_ ?_
    · rw [(hFd' _).1, inv_smul_cuspDev_z one_ne_zero p]
    · rw [(hFd' _).2, inv_smul_cuspDev_t p]
  -- it inverts the lifted developing map on a horoball
  have hBpre : IsPreconnected B := hB ▸ isPreconnected_image_smul_setOf_lt_t g hT₂0
  have hinv : ∀ q : B,
      (F ⟨(ζ q, (g'⁻¹ • P.dev q).t), hΦmem q (hBN q.2)⟩).1 = (q : UpperHalfSpace) := by
    have : PreconnectedSpace B := Subtype.preconnectedSpace hBpre
    have hΦ : Continuous fun q : B => (⟨(ζ q, (g'⁻¹ • P.dev q).t), hΦmem q (hBN q.2)⟩ :
        {x : ℂ × ℝ // Real.exp x.1.re < Real.sinh r * x.2}) :=
      Continuous.subtype_mk (Continuous.prodMk (hζ.mono hBN).domRestrict
        (ht.comp ((moebius g'⁻¹).continuous.comp (P.continuous_dev.comp continuous_subtype_val)))) _
    exact fun q => eqOn_of_dev_eqOn (P := P) isPreconnected_univ
      (continuous_subtype_val.comp (hF.comp hΦ)).continuousOn continuous_subtype_val.continuousOn
      (fun q _ => smul_left_cancel g'⁻¹ (UpperHalfSpace.ext
        ((hFd' _).1.trans (hζe _ (hBN q.2)).symm) (hFd' _).2))
      (mem_univ (⟨p₀, hp₀B⟩ : B)) (congrArg Subtype.val (hF0 _)) (mem_univ q)
  have hsurj : ∀ q ∈ B, ∃ p : UpperHalfSpace, c < p.t ∧ ψ p = q ∧ cuspTubeLog 1 p = ζ q :=
    fun q hq => by
      have hpos : 0 < (g'⁻¹ • P.dev q).t / Real.exp (ζ q).re :=
        div_pos (UpperHalfSpace.t_pos _) (Real.exp_pos _)
      set p₁ : UpperHalfSpace := UpperHalfSpace.mk 0 _ hpos with hp₁
      set p : UpperHalfSpace := UpperHalfSpace.mk (p₁.z + (ζ q - cuspTubeLog 1 p₁)) p₁.t p₁.t_pos
      have hlog : cuspTubeLog 1 p = ζ q := by
        rw [cuspTubeLog_mk_add]
        ring
      have hp : c < p.t := by
        show c < (g'⁻¹ • P.dev q).t / Real.exp (ζ q).re
        rw [hc, div_lt_div_iff₀ hr (Real.exp_pos _), one_mul, mul_comm]
        exact hΦmem q (hBN hq)
      refine ⟨p, hp, ?_, hlog⟩
      rw [hψF p hp]
      refine Eq.trans ?_ (hinv ⟨q, hq⟩)
      congr 2
      refine Subtype.ext (Prod.ext hlog ?_)
      show Real.exp (cuspTubeLog 1 p).re * ((g'⁻¹ • P.dev q).t / Real.exp (ζ q).re) = _
      rw [hlog, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  -- it is injective
  have hpre : IsPreconnected {p : UpperHalfSpace | c < p.t} := by
    have h := isPreconnected_image_smul_setOf_lt_t 1 (hc ▸ (one_div_pos.2 hr).le : 0 ≤ c)
    simpa using h
  obtain ⟨p₁, hp₁, hψ₁, hlog₁⟩ := hsurj p₀ hp₀B
  have hζψ : ∀ p : UpperHalfSpace, c < p.t → ζ (ψ p) = cuspTubeLog 1 p := fun p hp => by
    have h := sub_eq_sub_of_exp_eq_exp hpre (hζ.comp hψc hψN)
      (continuous_cuspTubeLog one_ne_zero).continuousOn (fun q hq => (hζe _ (hψN q hq)).symm.trans
        (by rw [hψF q hq]; exact (hFd' _).1)) hp hp₁
    rwa [Function.comp_apply, Function.comp_apply, hψ₁, hlog₁, sub_self, sub_eq_zero] at h
  have hd : ∀ p : UpperHalfSpace, c < p.t → depth 1 (k⁻¹ • P.dev (ψ p)) = 1 / p.t := fun p hp => by
    rw [hψd p hp, inv_smul_smul, depth_cuspDev]
  have hψinj : InjOn ψ {p | c < p.t} := fun p hp q hq hpq => eq_of_cuspTubeLog_eq
    (by rw [← hζψ p hp, hpq, hζψ q hq]) (by
      have h := hd p hp
      rw [hpq, hd q hq, one_div, one_div] at h
      exact (inv_injective h).symm)
  -- it is equivariant
  have hequiv : ∀ {γ : S.Γ} {x L : ℂ},
      (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • shift x p) →
      (∀ p, P.hol γ (g' • p) = g' • UpperHalfSpace.axial L p) →
      (∀ p ∈ N, ζ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = ζ p + L) →
      ∀ p : UpperHalfSpace, c < p.t →
        ψ (shift L p) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p) := by
    intro γ x L hx hγ hL
    have hhol : ∀ p, P.hol γ (k • p) = k • cuspHolMatrix 1 L • p := fun p => by
      have e := cuspHolMatrix_mul_affineMatrix one_ne_zero L
      rw [one_mul] at e
      rw [hk, mul_smul, hγ, axial_eq_affineMatrix_smul, mul_smul, ← mul_smul (affineMatrix L 0),
        ← mul_smul _ (cuspHolMatrix 1 L)]
      congr 2
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, e, inv_mul_cancel_left]
    have hdev : ∀ p ∈ {p : UpperHalfSpace | c < p.t},
        P.dev (ψ (shift L p)) = P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)) := by
      intro p hp
      have e : P.dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ψ p)) = P.hol γ (P.dev (ψ p)) :=
        P.dev_apply γ (ψ p)
      rw [e, hψd p hp, hψd (shift L p) hp, hhol]
      exact congrArg (k • ·) (cuspDev_shift 1 L p)
    have hγB : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₀ ∈ B := by
      rw [hB] at hp₀B ⊢
      obtain ⟨p, hp, rfl⟩ := hp₀B
      exact ⟨shift x p, hp, (hx p).symm⟩
    obtain ⟨p₂, hp₂, hψ₂, hlog₂⟩ := hsurj _ hγB
    have e : p₂ = shift L p₁ := by
      refine eq_of_cuspTubeLog_eq ?_ ?_
      · have h := cuspTubeLog_mk_add 1 L p₁
        rw [one_mul, hlog₁, ← hL _ (hBN hp₀B), ← hlog₂] at h
        exact h.symm
      · have h := hd (shift L p₁) hp₁
        rw [hdev p₁ hp₁, hψ₁, ← hψ₂, hd p₂ hp₂, one_div, one_div] at h
        exact inv_injective h
    have hshift : Continuous (shift L) := isOpenEmbedding_coords.isInducing.continuous_iff.2
      (((continuous_fst.comp continuous_coords).add continuous_const).prodMk ht)
    exact fun p hp => eqOn_of_dev_eqOn (P := P) hpre (hψc.comp hshift.continuousOn fun p hp => hp)
      (γ.1.continuous.comp_continuousOn hψc) hdev hp₁ (by
        rw [Function.comp_apply, Function.comp_apply, hψ₁, ← hψ₂, e]) hp
  have h : IsModelMap P m l k 1 c L₁ L₂ ψ := ⟨hc ▸ one_div_pos.2 hr, hψc, hψd,
    hequiv hg.apply_fst (fun p => (hax p).1) fun p hp => (hζs p hp).1,
    hequiv hg.apply_snd (fun p => (hax p).2) fun p hp => (hζs p hp).2⟩
  obtain ⟨c', -, hc'⟩ := h.exists_isModelEnd hg hψinj hT₁0 (fun p hp => hT₁ _ (hψN p hp))
    (fun q hq => h.depth_ne_zero hψinj hq) (T₀ := T₂) fun p hp _ => by
      obtain ⟨q, hq, hqp, -⟩ := hsurj (g • p) (hB ▸ mem_image_of_mem _ hp)
      exact ⟨q, hq, hqp⟩
  exact ⟨k, c', ψ, hc'⟩

end Published2.Links.HyperbolicStructures

end
