/-
Transport of geometric finiteness by a map of a closed set of the sphere.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.BoundedParabolic

/-!
# Transport by a map of the set alone

Radial and bounded parabolic points are carried along by a continuous injective map of a closed
invariant set with three points that conjugates the action of one group on the set into that of
another; the map need not extend to the sphere.  For radial points this is the convergence
property; a parabolic element goes to one with a single fixed point, as one with two fixed points
cannot carry a third both forwards and backwards to the same of the two.

## Main results

* `Kleinian.tendsto_pow_of_isParabolic`: the powers of a parabolic element.
* `Kleinian.IsRadialPoint.mapOn`: radial points.
* `Kleinian.IsBoundedParabolicPoint.mapOn`: bounded parabolic points.
* `Kleinian.IsGeometricallyFiniteOn.mapOn`: geometric finiteness.
-/

open Filter Topology Matrix Complex Set Kleinian.Uniformisation
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian

open Hyperbolic

/-- The powers of a parabolic element carry every point to its fixed point. -/
theorem tendsto_pow_of_isParabolic {τ : SL(2, ℂ)} {x : OnePoint ℂ}
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hfix : moebiusAtInfinity τ x = x)
    (y : OnePoint ℂ) : Tendsto (fun n : ℕ => moebiusAtInfinity (τ ^ n) y) atTop (𝓝 x) := by
  obtain ⟨g, hg⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity g ∞ = x at hg
  subst hg
  obtain ⟨h0, h1, hv⟩ := parabolic_coordinates hpar hfix
  set h := g⁻¹ * τ * g
  have hpow : ∀ n : ℕ, τ ^ n = g * h ^ n * g⁻¹ := fun n => by
    rw [show τ = g * h * g⁻¹ by simp [h, mul_assoc]]
    exact conj_pow
  have hinfty : ∀ n : ℕ, moebiusAtInfinity (h ^ n) ∞ = ∞ := fun n => by
    induction n with
    | zero => rw [pow_zero, moebiusAtInfinity_one]
    | succ n ih => rw [pow_succ', moebiusAtInfinity_mul, ih, (moebiusAtInfinity_infty_iff h).2 h0]
  have key : ∀ u, Tendsto (fun n : ℕ => moebiusAtInfinity (h ^ n) u) atTop (𝓝 ∞) := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [hinfty, tendsto_const_nhds]
    | coe w =>
      have hn : ∀ n : ℕ, moebiusAtInfinity (h ^ n) (w : OnePoint ℂ) =
          ((w + n * (h 0 0 * h 0 1) : ℂ) : OnePoint ℂ) := fun n => by
        induction n with
        | zero => simp [moebiusAtInfinity_one]
        | succ n ih =>
          rw [pow_succ', moebiusAtInfinity_mul, ih, moebiusAtInfinity_coe_of_upper h0]
          congr 1
          push_cast
          linear_combination (w + n * (h 0 0 * h 0 1)) * h1
      simp only [hn]
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right atTop (-‖w‖)
        (tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hv)))
      have := norm_sub_norm_le ((n : ℂ) * (h 0 0 * h 0 1)) (-w)
      rw [norm_mul, Complex.norm_natCast, norm_neg, sub_neg_eq_add, add_comm ((n : ℂ) * _) w]
        at this
      linarith
  simp only [hpow, moebiusAtInfinity_mul]
  exact ((OnePoint.continuous_gl_smul _).tendsto _).comp (key _)

/-- A map of a closed set carries convergent sequences in it to convergent sequences. -/
theorem tendsto_map_of_mem {ψ : OnePoint ℂ → OnePoint ℂ} {Λ : Set (OnePoint ℂ)}
    (hψc : ContinuousOn ψ Λ) {u : ℕ → OnePoint ℂ} {a : OnePoint ℂ} (hΛ : IsClosed Λ)
    (hu : ∀ n, u n ∈ Λ) (h : Tendsto u atTop (𝓝 a)) :
    a ∈ Λ ∧ Tendsto (fun n => ψ (u n)) atTop (𝓝 (ψ a)) := by
  have ha := hΛ.mem_of_tendsto h (Eventually.of_forall hu)
  exact ⟨ha, (hψc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hu⟩)⟩

/-- **Radial points move along a map of the set.** -/
theorem IsRadialPoint.mapOn {Γ Γ' : Subgroup SL(2, ℂ)} {Λ : Set (OnePoint ℂ)}
    {ψ : OnePoint ℂ → OnePoint ℂ} (hψc : ContinuousOn ψ Λ) (hinj : InjOn ψ Λ)
    (hΛ : IsClosed Λ) (hinv : ∀ γ ∈ Γ, MapsTo (moebiusAtInfinity γ) Λ Λ)
    (hψ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ', ∀ y ∈ Λ, moebiusAtInfinity γ' (ψ y) = ψ (moebiusAtInfinity γ y))
    (h3 : ∀ x, ∃ y ∈ Λ, ∃ z ∈ Λ, y ≠ x ∧ z ≠ x ∧ y ≠ z) {x : OnePoint ℂ} (hx : x ∈ Λ)
    (h : IsRadialPoint Γ x) : IsRadialPoint Γ' (ψ x) := by
  obtain ⟨γ, a, b, hab, hγ, hxa, hyb⟩ := h
  choose γ' hγ' hconj using fun n => hψ (γ n) (hγ n)
  have hlim : ∀ w ∈ Λ, ∀ c, Tendsto (fun n => moebiusAtInfinity (γ n) w) atTop (𝓝 c) →
      c ∈ Λ ∧ Tendsto (fun n => moebiusAtInfinity (γ' n) (ψ w)) atTop (𝓝 (ψ c)) := by
    intro w hw c hc
    obtain ⟨hcΛ, hc'⟩ := tendsto_map_of_mem hψc hΛ (fun n => hinv _ (hγ n) hw) hc
    exact ⟨hcΛ, hc'.congr fun n => (hconj n w hw).symm⟩
  obtain ⟨haΛ, hxa'⟩ := hlim x hx a hxa
  obtain ⟨y, hy, z, hz, hyx, hzx, hyz⟩ := h3 x
  obtain ⟨hbΛ, hyb'⟩ := hlim y hy b (hyb y hyx)
  obtain ⟨-, hzb'⟩ := hlim z hz b (hyb z hzx)
  have hne : ψ a ≠ ψ b := fun e => hab (hinj haΛ hbΛ e)
  obtain ⟨φ, hφ, a', c', hcol, -⟩ :=
    exists_collapsesTo (tendsto_cocompact_of_tendsto_same (hinj.ne hy hz hyz) hyb' hzb')
  have hb' : a' = ψ b := by
    rcases eq_or_ne (ψ y) c' with e | e
    · exact tendsto_nhds_unique (hcol.tendsto_apply (fun e' => hinj.ne hy hz hyz (e.trans e'.symm)))
        (hzb'.comp hφ.tendsto_atTop)
    · exact tendsto_nhds_unique (hcol.tendsto_apply e) (hyb'.comp hφ.tendsto_atTop)
  have hc' : ψ x = c' := by
    by_contra e
    exact hne ((tendsto_nhds_unique (hxa'.comp hφ.tendsto_atTop) (hcol.tendsto_apply e)).trans hb')
  refine ⟨fun n => γ' (φ n), ψ a, ψ b, hne, fun n => hγ' _, hxa'.comp hφ.tendsto_atTop,
    fun w hw => ?_⟩
  rw [← hb']
  exact hcol.tendsto_apply (hc' ▸ hw)

/-- The image of a parabolic element fixes one point only. -/
theorem isParabolic_of_conjugates_on {Λ : Set (OnePoint ℂ)} {ψ : OnePoint ℂ → OnePoint ℂ}
    (hψc : ContinuousOn ψ Λ) (hinj : InjOn ψ Λ) (hΛ : IsClosed Λ) {τ τ' : SL(2, ℂ)}
    (hmaps : MapsTo (moebiusAtInfinity τ) Λ Λ) (hmaps' : MapsTo (moebiusAtInfinity τ⁻¹) Λ Λ)
    (hconj : ∀ y ∈ Λ, moebiusAtInfinity τ' (ψ y) = ψ (moebiusAtInfinity τ y))
    (h3 : ∀ x, ∃ y ∈ Λ, ∃ z ∈ Λ, y ≠ x ∧ z ≠ x ∧ y ≠ z) {x : OnePoint ℂ} (hx : x ∈ Λ)
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) (hfix : moebiusAtInfinity τ x = x) :
    (τ' : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ moebiusAtInfinity τ' (ψ x) = ψ x := by
  obtain ⟨⟨w₀, hw₀⟩, huniq⟩ := (isParabolic_and_fixed_iff τ x).1 ⟨hpar, hfix⟩
  have hfix' : moebiusAtInfinity τ' (ψ x) = ψ x := by rw [hconj x hx, hfix]
  obtain ⟨y, hy, z, hz, hyx, hzx, hyz⟩ := h3 x
  refine (isParabolic_and_fixed_iff τ' _).2 ⟨⟨ψ y, fun e => hyx ((huniq y).1 ?_)⟩,
    fun q => ⟨fun hq => ?_, fun e => e ▸ hfix'⟩⟩
  · exact hinj (hmaps hy) hy ((hconj y hy).symm.trans e)
  by_contra hqx
  -- coordinates with the fixed points at `∞` and `0`
  obtain ⟨g, hgI, hg0⟩ := exists_moebiusAtInfinity_eq (p := ψ x) (q := q) (Ne.symm hqx)
  set d := g⁻¹ * τ' * g
  have hd10 : d 1 0 = 0 := by
    rw [← moebiusAtInfinity_infty_iff, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hgI, hfix',
      ← hgI, moebiusAtInfinity_inv_apply]
  have hd : ∀ w : ℂ, moebiusAtInfinity d (w : OnePoint ℂ) =
      ((d 0 0 ^ 2 * w : ℂ) : OnePoint ℂ) := by
    have h0 : moebiusAtInfinity d ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, hg0, hq, ← hg0,
        moebiusAtInfinity_inv_apply]
    rw [moebiusAtInfinity_coe_of_upper hd10, OnePoint.coe_eq_coe, mul_zero, zero_add] at h0
    intro w
    rw [moebiusAtInfinity_coe_of_upper hd10, h0, add_zero]
  set κ := ‖d 0 0 ^ 2‖
  have hκ : 0 < κ := norm_pos_iff.2 (pow_ne_zero _ fun e => by
    have := diag_mul_eq_one_of_lower_left_eq_zero d hd10
    simp [e] at this)
  -- a point off both
  obtain ⟨p, hp, hpx, hpq⟩ : ∃ p ∈ Λ, p ≠ x ∧ ψ p ≠ q := by
    by_cases e : ψ y = q
    · exact ⟨z, hz, hzx, fun e' => hinj.ne hy hz hyz (e.trans e'.symm)⟩
    · exact ⟨y, hy, hyx, e⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, moebiusAtInfinity g⁻¹ (ψ p) = w := by
    generalize hu : moebiusAtInfinity g⁻¹ (ψ p) = u
    induction u using OnePoint.rec with
    | infty => exact absurd (hinj hp hx (by rw [← hgI, ← hu, moebiusAtInfinity_apply_inv])) hpx
    | coe w => exact ⟨w, rfl⟩
  have hw0 : w ≠ 0 := fun e => hpq (by rw [← hg0, ← e, ← hw, moebiusAtInfinity_apply_inv])
  have hinv : ∀ u ∈ Λ, moebiusAtInfinity τ'⁻¹ (ψ u) = ψ (moebiusAtInfinity τ⁻¹ u) := fun u hu => by
    conv_lhs => rw [← moebiusAtInfinity_apply_inv τ u, ← hconj _ (hmaps' hu),
      moebiusAtInfinity_inv_apply]
  -- powers in both directions
  have key : ∀ σ σ' : SL(2, ℂ), ∀ c : ℝ, 0 < c → MapsTo (moebiusAtInfinity σ) Λ Λ →
      (σ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic → moebiusAtInfinity σ x = x →
      (∀ u ∈ Λ, moebiusAtInfinity σ' (ψ u) = ψ (moebiusAtInfinity σ u)) →
      (∀ u : ℂ, ∃ v : ℂ, ‖v‖ = c * ‖u‖ ∧
        moebiusAtInfinity σ' (moebiusAtInfinity g u) = moebiusAtInfinity g v) →
      Tendsto (fun n : ℕ => c ^ n * ‖w‖) atTop atTop := by
    intro σ σ' c _ hm hp' hf hcσ hmul
    have hmem : ∀ n : ℕ, moebiusAtInfinity (σ ^ n) p ∈ Λ := fun n => by
      induction n with
      | zero => rwa [pow_zero, moebiusAtInfinity_one]
      | succ n ih => rw [pow_succ', moebiusAtInfinity_mul]; exact hm ih
    have hrep : ∀ n : ℕ, ∃ v : ℂ, ‖v‖ = c ^ n * ‖w‖ ∧
        moebiusAtInfinity g⁻¹ (ψ (moebiusAtInfinity (σ ^ n) p)) = v := fun n => by
      induction n with
      | zero => exact ⟨w, by simp, by rw [pow_zero, moebiusAtInfinity_one, hw]⟩
      | succ n ih =>
        obtain ⟨v, hv, hv'⟩ := ih
        obtain ⟨v', hv1, hv2⟩ := hmul v
        refine ⟨v', by rw [hv1, hv, pow_succ']; ring, ?_⟩
        rw [pow_succ', moebiusAtInfinity_mul, ← hcσ _ (hmem n),
          ← moebiusAtInfinity_apply_inv g (ψ _), hv', hv2, moebiusAtInfinity_inv_apply]
    choose v hv hv' using hrep
    have hlim := ((OnePoint.continuous_gl_smul (SpecialLinearGroup.toGL g⁻¹)).tendsto _).comp
      (tendsto_map_of_mem hψc hΛ hmem (tendsto_pow_of_isParabolic hp' hf p)).2
    change Tendsto (fun n => moebiusAtInfinity g⁻¹ (ψ (moebiusAtInfinity (σ ^ n) p))) atTop
      (𝓝 (moebiusAtInfinity g⁻¹ (ψ x))) at hlim
    rw [show moebiusAtInfinity g⁻¹ (ψ x) = ∞ by rw [← hgI, moebiusAtInfinity_inv_apply]] at hlim
    simp only [hv'] at hlim
    refine tendsto_atTop.2 fun R => ?_
    have hev := OnePoint.hasBasis_nhds_infty.tendsto_right_iff.1 hlim (Metric.closedBall (0 : ℂ) R)
      ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    refine hev.mono fun n hn => ?_
    rcases hn with ⟨u, hu, he⟩ | he
    · rw [OnePoint.coe_injective he] at hu
      simp at hu
      linarith [hv n]
    · exact absurd he (OnePoint.coe_ne_infty _)
  have hpar' := (isParabolic_and_fixed_iff τ⁻¹ x).2 ⟨⟨w₀, fun e => hw₀ (by
      conv_lhs => rw [← e, moebiusAtInfinity_apply_inv])⟩, fun u => ⟨fun e => (huniq u).1 (by
      conv_lhs => rw [← e, moebiusAtInfinity_apply_inv]), fun e => by
      conv_lhs => rw [e, ← hfix, moebiusAtInfinity_inv_apply]
      exact e.symm⟩⟩
  have h1 := key τ τ' κ hκ hmaps hpar hfix hconj fun u => ⟨d 0 0 ^ 2 * u, by rw [norm_mul], by
    rw [← hd, ← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul]
    simp [d, mul_assoc]⟩
  have h2 := key τ⁻¹ τ'⁻¹ κ⁻¹ (inv_pos.2 hκ) hmaps' hpar'.1 hpar'.2 hinv
    fun u => ⟨(d 0 0 ^ 2)⁻¹ * u, by rw [norm_mul, norm_inv], by
      conv_lhs => rw [show u = d 0 0 ^ 2 * ((d 0 0 ^ 2)⁻¹ * u) by
        rw [← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.1 hκ), one_mul], ← hd]
      rw [← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul]
      simp [d, mul_assoc]⟩
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually_gt_atTop ‖w‖).and (h2.eventually_gt_atTop ‖w‖)).exists
  rw [inv_pow] at hn2
  have hκn := pow_pos hκ n
  have := mul_lt_mul'' hn1 hn2 (norm_nonneg _) (norm_nonneg _)
  field_simp at this
  linarith [norm_pos_iff.2 hw0]

/-- **Bounded parabolic points move along a map of the set.** -/
theorem IsBoundedParabolicPoint.mapOn {Γ Γ' : Subgroup SL(2, ℂ)} {Λ : Set (OnePoint ℂ)}
    {ψ : OnePoint ℂ → OnePoint ℂ} (hψc : ContinuousOn ψ Λ) (hinj : InjOn ψ Λ)
    (hΛ : IsClosed Λ) (hinv : ∀ γ ∈ Γ, MapsTo (moebiusAtInfinity γ) Λ Λ)
    (hψ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ', ∀ y ∈ Λ, moebiusAtInfinity γ' (ψ y) = ψ (moebiusAtInfinity γ y))
    (h3 : ∀ x, ∃ y ∈ Λ, ∃ z ∈ Λ, y ≠ x ∧ z ≠ x ∧ y ≠ z) {x : OnePoint ℂ} (hx : x ∈ Λ)
    (h : IsBoundedParabolicPoint Γ Λ x) : IsBoundedParabolicPoint Γ' (ψ '' Λ) (ψ x) := by
  obtain ⟨⟨τ, hτ, hpar, hfix⟩, K, hK, hxK, hcov⟩ := h
  obtain ⟨τ', hτ', hconj⟩ := hψ τ hτ
  refine ⟨⟨τ', hτ', isParabolic_of_conjugates_on hψc hinj hΛ (hinv τ hτ)
    (hinv _ (inv_mem hτ)) hconj h3 hx hpar hfix⟩, ψ '' (K ∩ Λ),
    (hK.inter_right hΛ).image_of_continuousOn (hψc.mono inter_subset_right),
    fun hmem => ?_, ?_⟩
  · obtain ⟨k, ⟨hk, hkΛ⟩, e⟩ := hmem
    exact hxK (hinj hkΛ hx e ▸ hk)
  · rintro _ ⟨y, hy, rfl⟩ hne
    obtain ⟨δ, hδ, hfx, hmem⟩ := hcov y hy fun e => hne (congrArg ψ e)
    obtain ⟨δ', hδ', hc⟩ := hψ δ hδ
    exact ⟨δ', hδ', by rw [hc x hx, hfx],
      _, ⟨hmem, hinv δ hδ hy⟩, (hc y hy).symm⟩

/-- **Geometric finiteness moves along a map of the set.** -/
theorem IsGeometricallyFiniteOn.mapOn {Γ Γ' : Subgroup SL(2, ℂ)} {Λ X : Set (OnePoint ℂ)}
    {ψ : OnePoint ℂ → OnePoint ℂ} (hψc : ContinuousOn ψ Λ) (hinj : InjOn ψ Λ)
    (hΛ : IsClosed Λ) (hinv : ∀ γ ∈ Γ, MapsTo (moebiusAtInfinity γ) Λ Λ)
    (hψ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ', ∀ y ∈ Λ, moebiusAtInfinity γ' (ψ y) = ψ (moebiusAtInfinity γ y))
    (h3 : ∀ x, ∃ y ∈ Λ, ∃ z ∈ Λ, y ≠ x ∧ z ≠ x ∧ y ≠ z) (hX : X ⊆ Λ)
    (h : IsGeometricallyFiniteOn Γ Λ X) : IsGeometricallyFiniteOn Γ' (ψ '' Λ) (ψ '' X) := by
  refine ⟨h.finite.image ψ, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (h.isBoundedParabolicPoint x hx).mapOn hψc hinj hΛ hinv hψ h3 (hX hx)
  · rintro _ ⟨y, hy, rfl⟩
    rcases h.radial_or_cusp y hy with hr | ⟨x, hx, g, hg, rfl⟩
    · exact Or.inl (hr.mapOn hψc hinj hΛ hinv hψ h3 hy)
    · obtain ⟨g', hg', hc⟩ := hψ g hg
      exact Or.inr ⟨ψ x, ⟨x, hx, rfl⟩, g', hg', hc x (hX hx)⟩

end Kleinian
