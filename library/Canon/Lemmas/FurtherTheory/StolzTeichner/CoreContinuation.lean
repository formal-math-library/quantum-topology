import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedSpinors
import Canon.Lemmas.FurtherTheory.StolzTeichner.CompactGluing
import Canon.Lemmas.FurtherTheory.StolzTeichner.CoreCurves
import Canon.Lemmas.FurtherTheory.StolzTeichner.HarmonicSpinors
import Canon.Lemmas.FurtherTheory.StolzTeichner.PairingUnique

/-!
# Harmonic spinors near the core of a collar

## Main results

* `FurtherTheory.Collar.isZeroNear_of_core`: harmonic spinors near the core of a collar are
  determined by their values on the core.
* `FurtherTheory.Collar.exists_harmonicSpinor`: harmonic spinors near the points of the core with
  given values on the core extend to one near the core.
-/

open TopologicalSpace Set Filter Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold

theorem CSManifold.HasValue.eventually {M : CSManifold.{0}} {U : Opens M.space} {a : M.functions U}
    {x : M.space} (hx : x ∈ U) {w : ℂ} (hw : M.HasValue a x w) {p : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝 w, p z) : ∀ᶠ y in 𝓝 x, ∀ z, M.HasValue a y z → p z := by
  choose v hv using fun y : U => exists_hasValue y.2 a
  obtain rfl := (hv ⟨x, hx⟩).unique hx hw
  rw [← U.isOpenEmbedding'.map_nhds_eq ⟨x, hx⟩, eventually_map]
  filter_upwards [(continuous_value hv).continuousAt.eventually h] with y hy z hz
  exact (hv y).unique y.2 hz ▸ hy

variable {S : CSManifold.{0}} (hS : S.IsPoint) {Y : Collar S} {U : Opens Y.total.space}
  {a : Y.total.functions U}

include hS

/-- A harmonic spinor that vanishes on the core of a collar near a point is zero near this point. -/
theorem Collar.isZeroNear_of_core (ha : a ∈ harmonicSpinors Y.toEuclideanFamily U)
    {y : Y.core.space} (hy : Y.incl y ∈ U) (h : ∀ᶠ x in 𝓝 y, ∃ c ∈ Y.atlas, Y.incl x ∈ c.domain ∧
      HasCoefficient a c.coords.θ (Y.incl x) 0) : IsZeroNear a (Y.incl y) := by
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart (Y.incl y)
  obtain ⟨ζ, hζ, hz⟩ := (Y.isOpenEmbedding c hc).exists_coordinate hS
  obtain ⟨r, hr, F, hF, hFa⟩ :=
    EuclideanFamily.exists_differentiableOn ha hc hζ hz (y := ⟨_, hyc⟩) hy
  have hi : ContinuousAt Y.incl y := Y.incl.toContinuousMap.continuous.continuousAt
  have h0 : ∀ᶠ x in 𝓝 y, Y.incl x ∈ c.domain → HasCoefficient a c.coords.θ (Y.incl x) 0 := by
    filter_upwards [h] with x ⟨c', hc', hx', h0⟩ hx
    obtain ⟨b, v, hv⟩ :=
      (Y.isometricAt c' hc' c hc _ hx' hx).exists_turn_coefficient hS.1 hS.2.1
    simpa using hv.self_of_nhds.2 a 0 h0
  have hF0 : EqOn F 0 (Metric.ball (ζ ⟨_, hyc⟩) r) := by
    refine (hF.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ r).isPreconnected (Metric.mem_ball_self hr) fun hne => ?_
    obtain ⟨s, hs⟩ := Y.exists_hasValue_core hc hyc
    have e := hs.unique hyc (hz ⟨_, hyc⟩)
    rw [← e] at hne hFa
    have h₁ := hi.eventually (hs.eventually hyc ((eventually_nhdsWithin_iff.1 hne).and
      (Metric.ball_mem_nhds _ hr)))
    obtain ⟨x, ⟨s', hs', hxs⟩, hx, hx0⟩ :=
      ((Y.frequently_ne hc hyc s).and_eventually (h₁.and h0)).exists
    obtain ⟨h₂, h₃⟩ := hx s' hxs
    obtain ⟨x', hx's, -, hx'⟩ := hFa _ h₃
    obtain rfl : x' = ⟨Y.incl x, hxs.mem⟩ :=
      hζ.injective (hx's.trans (hxs.unique hxs.mem (hz ⟨_, hxs.mem⟩)))
    exact h₂ (fun e => hs' (Complex.ofReal_injective e))
      ((map_eq_zero conj).1 (EuclideanFamily.coefficient_unique hS hc hx' (hx0 hxs.mem)))
  let B : Opens Y.total.space := subImage ⟨ζ ⁻¹' Metric.ball (ζ ⟨_, hyc⟩) r,
    Metric.isOpen_ball.preimage hζ.continuous⟩
  have hB : ∀ x ∈ B, x ∈ c.domain ∧ x ∈ U ∧ HasCoefficient a c.coords.θ x 0 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', e, hx', hx''⟩ := hFa (ζ x) hx
    obtain rfl := hζ.injective e
    rw [hF0 hx, Pi.zero_apply, map_zero] at hx''
    exact ⟨x'.2, hx', hx''⟩
  exact ⟨B, fun x hx => (hB x hx).2.1, ⟨⟨_, hyc⟩, Metric.mem_ball_self hr, rfl⟩,
    EuclideanFamily.restrict_eq_zero hS hc (fun x hx => (hB x hx).1) _ fun x hx => (hB x hx).2.2⟩

/-- In a chart an antiholomorphic function is the coefficient of a harmonic spinor. -/
theorem EuclideanFamily.exists_harmonicSpinor {Y : EuclideanFamily S} {c : PlaneChart Y.total}
    (hc : c ∈ Y.atlas) {F : ℂ → ℂ} (hF : Differentiable ℂ fun w => conj (F w)) :
    ∃ a ∈ harmonicSpinors Y c.domain, ∀ x ∈ c.domain, ∀ w, Y.total.HasValue c.coords.z x w →
      HasCoefficient a c.coords.θ x (F w) := by
  obtain ⟨D, g, hg, hgc⟩ := (Y.isOpenEmbedding c hc).exists_pointModel hS
  have hF' : ContDiff ℝ ∞ F := by
    simpa [Function.comp_def] using
      Complex.conjCLE.contDiff.comp ((hF.contDiff (n := ∞)).restrict_scalars ℝ)
  let G := planeFunction 0 D (U := ⊤) (F := fun x => F x.2) (hF'.comp contDiff_snd).contDiffOn
  have hG (x : joinOpens D) : (planeDomain 0 D).HasValue G x (F (splitPlane 0 x.1).2) :=
    hasValue_planeFunction _ x trivial
  obtain ⟨f, hf⟩ := (hg.bijective_pullback le_rfl).2 ((planeDomain 0 D).restrict
    (show Opens.comap g.toContinuousMap c.domain ≤ pairOpens 0 D ⊤ from fun _ _ => trivial) G)
  have hfx : ∀ x ∈ c.domain, ∀ w, Y.total.HasValue c.coords.z x w → Y.total.HasValue f x (F w) := by
    intro x hx w hw
    obtain ⟨x, rfl⟩ := hg.isOpenEmbedding.2.symm.subset hx
    have hx' : x ∈ Opens.comap g.toContinuousMap c.domain := hx
    obtain ⟨d, hd⟩ := exists_hasValue hx f
    have h₁ := hw.pullback g
    rw [show g.pullback c.domain c.coords.z = _ from congrArg PlanePoint.z hgc] at h₁
    have h₂ := hd.pullback g
    rw [hf] at h₂
    have e₁ := h₁.unique hx' ((hasValue_zCoord x).restrict le_top hx')
    have e₂ := h₂.unique hx' ((hG x).restrict _ hx')
    rwa [e₁, ← e₂]
  have hfp : (Y.total.functions c.domain).parity f = f := by
    refine (hg.bijective_pullback le_rfl).1 ?_
    rw [(g.pullback c.domain).map_parity, hf]
    exact Subtype.ext (funext fun _ => AlgHom.commutes CliffordAlgebra.involute _)
  have hfc : ∀ x ∈ c.domain, ∀ w, Y.total.HasValue c.coords.z x w →
      HasCoefficient (f * c.coords.θ) c.coords.θ x (F w) := fun x hx w hw =>
    ⟨c.domain, le_rfl, le_rfl, f, hx, hfx x hx w hw, by
      rw [Y.total.restrict_refl, Y.total.restrict_refl]⟩
  refine ⟨f * c.coords.θ, ⟨?_, fun c' hc' x hx' hx => ?_⟩, hfc⟩
  · exact (map_mul _ _ _).trans (by rw [hfp, c.coords.parity_θ, mul_neg])
  · refine PlaneChart.IsHarmonicAt.pullback hS.1 hS.2.1 (φ := .id Y.total) (c := c)
      (Y.isometricAt c' hc' c hc x hx' hx) ⟨F, ?_⟩
    filter_upwards [c.domain.2.mem_nhds hx] with y hy
    obtain ⟨w, hw⟩ := exists_hasValue hy c.coords.z
    have hd := (hF'.differentiable (by simp) w).hasFDerivAt
    exact ⟨w, _, hw, hfc y hy w hw, hd, (dirac_eq_zero_iff hd).2 (hF w)⟩

/-- If near each point of the core of a collar there is a harmonic spinor with the coefficients
`β y` at the points `y` of the core, in given charts, then there is one near the core. -/
theorem Collar.exists_harmonicSpinor {C : Y.core.space → PlaneChart Y.total} {β : Y.core.space → ℂ}
    (hC : ∀ y, C y ∈ Y.atlas ∧ Y.incl y ∈ (C y).domain)
    (hβ : ∀ y, ∃ (U : Opens Y.total.space), ∃ a ∈ harmonicSpinors Y.toEuclideanFamily U,
      Y.incl y ∈ U ∧ ∀ᶠ x in 𝓝 y, HasCoefficient a (C x).coords.θ (Y.incl x) (β x)) :
    ∃ (U : Opens Y.total.space), ∃ a ∈ harmonicSpinors Y.toEuclideanFamily U, range Y.incl ⊆ U ∧
      ∀ y, HasCoefficient a (C y).coords.θ (Y.incl y) (β y) := by
  have hK : IsCompact (range Y.incl) := by
    have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
    have : CompactSpace Y.core.space :=
      isCompact_univ_iff.1 (Y.isProperMap_core.isCompact_preimage isCompact_univ)
    exact isCompact_range Y.incl.toContinuousMap.continuous
  refine (exists_function_near hK (M := Y.total) (P := fun {U} a x =>
    (∃ (V : Opens Y.total.space) (h : V ≤ U), x ∈ V ∧
      Y.total.restrict h a ∈ harmonicSpinors Y.toEuclideanFamily V) ∧
        ∀ᶠ x' in 𝓝 x, ∀ y, Y.incl y = x' → HasCoefficient a (C y).coords.θ x' (β y))
    (fun {U V} h a x hx => ?_) ?_ ?_).elim fun U ⟨a, hU, ha⟩ => ?_
  · refine and_congr ⟨?_, ?_⟩ (eventually_congr ?_)
    · rintro ⟨W, hW, hxW, h'⟩
      exact ⟨W, hW.trans h, hxW, Y.total.restrict_restrict _ _ a ▸ h'⟩
    · rintro ⟨W, hW, hxW, h'⟩
      refine ⟨V ⊓ W, inf_le_left, ⟨hx, hxW⟩, ?_⟩
      rw [Y.total.restrict_restrict, ← Y.total.restrict_restrict inf_le_right hW]
      exact restrict_mem_harmonicSpinors _ h'
    · filter_upwards [V.2.mem_nhds hx] with x' hx'
      refine forall₂_congr fun y _ => ⟨?_, fun h' => h'.restrict h hx'⟩
      rintro ⟨W, k, k', f, hxW, hf, e⟩
      exact ⟨W, k.trans h, k', f, hxW, hf, (Y.total.restrict_restrict _ _ _).symm.trans e⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨U, a, ha, hy, h⟩ := hβ y
    rw [Y.isEmbedding_incl.1.isInducing.nhds_eq_comap, eventually_comap] at h
    let O : Opens Y.total.space := ⟨{x | ∀ᶠ x' in 𝓝 x, ∀ y, Y.incl y = x' →
      HasCoefficient a (C y).coords.θ (Y.incl y) (β y)}, isOpen_setOfPred_eventually_nhds⟩
    refine ⟨U ⊓ O, Y.total.restrict inf_le_left a, ⟨hy, h⟩, fun x _ hx => ⟨⟨_, le_rfl, hx, ?_⟩, ?_⟩⟩
    · rw [Y.total.restrict_refl]
      exact restrict_mem_harmonicSpinors _ ha
    · filter_upwards [hx.2, (U ⊓ O).2.mem_nhds hx] with x' hx' hx'' y e
      subst e
      exact (hx' y rfl).restrict _ hx''
  · rintro U a b _ ⟨y, rfl⟩ hy ⟨⟨V, hV, hyV, ha⟩, ha'⟩ ⟨⟨W, hW, hyW, hb⟩, hb'⟩
    have hd := sub_mem (restrict_mem_harmonicSpinors (inf_le_left : V ⊓ W ≤ V) ha)
      (restrict_mem_harmonicSpinors (inf_le_right : V ⊓ W ≤ W) hb)
    rw [Y.total.restrict_restrict, Y.total.restrict_restrict, ← map_sub] at hd
    obtain ⟨O, hO, hyO, h⟩ := Y.isZeroNear_of_core hS hd ⟨hyV, hyW⟩ (by
      filter_upwards [Y.incl.toContinuousMap.continuous.continuousAt.eventually (ha'.and (hb'.and
        ((V ⊓ W).2.mem_nhds ⟨hyV, hyW⟩)))] with x ⟨h₁, h₂, h₃⟩
      refine ⟨C x, (hC x).1, (hC x).2, ?_⟩
      have h := ((h₁ x rfl).add ((h₂ x rfl).smul (-1))).restrict (inf_le_left.trans hV) h₃
      rwa [neg_one_smul, ← sub_eq_add_neg, neg_one_mul, add_neg_cancel] at h)
    refine ⟨O, hO.trans (inf_le_left.trans hV), hyO, ?_⟩
    rwa [Y.total.restrict_restrict, map_sub, sub_eq_zero] at h
  · let O : Opens Y.total.space := ⨆ V : {V : Opens Y.total.space // ∃ h : V ≤ U,
      Y.total.restrict h a ∈ harmonicSpinors Y.toEuclideanFamily V}, V.1
    have hO : O ≤ U := iSup_le fun V => V.2.1
    have hyO (y : Y.core.space) : Y.incl y ∈ O :=
      let ⟨V, hV, hyV, h⟩ := (ha _ ⟨y, rfl⟩).1
      Opens.mem_iSup.2 ⟨⟨V, hV, h⟩, hyV⟩
    refine ⟨O, Y.total.restrict hO a, mem_harmonicSpinors_iff_local.2 fun x hx => ?_,
      range_subset_iff.2 hyO, fun y => ((ha _ ⟨y, rfl⟩).2.self_of_nhds y rfl).restrict hO (hyO y)⟩
    obtain ⟨⟨V, hV, h⟩, hx⟩ := Opens.mem_iSup.1 hx
    exact ⟨V, fun y hy => Opens.mem_iSup.2 ⟨⟨V, hV, h⟩, hy⟩, hx, by rwa [Y.total.restrict_restrict]⟩

end FurtherTheory

end
