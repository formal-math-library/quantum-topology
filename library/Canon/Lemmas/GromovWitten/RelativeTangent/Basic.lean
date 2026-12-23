/-
The relative tangent line of the map that forgets the last mark.
-/
import Canon.Lemmas.GromovWitten.RelativeTangent.Frame

/-!
# The relative tangent line

The map `M̄_{g,n+1} → M̄_{g,n}` that forgets the last mark is the universal curve: the curve `C'` is
a point of its stabilisation, where the last mark is.  The tangent lines of the fibres form a line
bundle over `M̄_{g,n+1}`, the relative tangent line.  Its fibre at `C'` is the tangent line of `C'`
at the last mark, unless this lies on a sphere that is contracted to a mark of the stabilisation;
then it is the tangent line at that mark.  A frame is continuous when it is so on the velocities of
converging holomorphic discs centred at these points.

## Main definitions

* `GromovWitten.relativeTangent`: the bundle.

## Main results

* `GromovWitten.tendsto_relativeTangent_mk`: its topology.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- The frame of a line given by a number. -/
def scalarFrame {c : ℂ} (hc : c ≠ 0) : ℂ ≃ₗ[ℂ] (Unit → ℂ) :=
  .smulOfNeZero ℂ ℂ c hc ≪≫ₗ (LinearEquiv.funUnique Unit ℂ ℂ).symm

/-- A linear map read in such frames. -/
theorem scalarFrame_apply {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0) (L : ℂ ≃ₗ[ℂ] ℂ) (y : Unit → ℂ)
    (i : Unit) : scalarFrame hc' (L ((scalarFrame hc).symm y)) i = c' * L 1 / c * y i := by
  have : (scalarFrame hc).symm y = (y i / c) • 1 := by
    rw [LinearEquiv.symm_apply_eq]
    ext j
    change _ = c * ((y i / c) * 1)
    rw [mul_one, mul_div_cancel₀ _ hc]
  rw [this, map_smul]
  change c' * ((y i / c) * L 1) = _
  ring

/-- **The relative tangent line** of the map that forgets the last mark.  On the fibre over a smooth
curve it is the tangent bundle of this curve (`exists_continuous_tangentBundle`). -/
def relativeTangent (hg : 2 < 2 * g + n) : CurveBundle g (n + 1) (fun _ : Unit => 1) where
  fibre C' := TangentSpace 𝓘(ℂ) (verticalPoint C')
  addCommGroup C := inferInstanceAs (AddCommGroup ℂ)
  module C := inferInstanceAs (Module ℂ ℂ)
  dilate C t := t • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  map e _ := verticalDeriv e
  map_trans {C _ _} e e' he _ v := by
    refine (curveDeriv_comp_at (e'.mdifferentiable_toFun _) (e.mdifferentiable_toFun _) v).trans ?_
    change curveDeriv e'.toEquiv (e.toEquiv (verticalPoint C)) _ = _
    rw [apply_verticalPoint he]
    rfl
  map_dilate e he t v := (verticalDeriv e).map_smul t v
  domain F hN := (exists_isVerticalFrame hg F hN).choose
  isOpen_domain F hN := (exists_isVerticalFrame hg F hN).choose_spec.choose_spec.isOpen
  zero_mem_domain F hN := (exists_isVerticalFrame hg F hN).choose_spec.choose_spec.zero_mem
  frame F hN a := scalarFrame ((exists_isVerticalFrame hg F hN).choose_spec.choose_spec.ne_zero a)
  frame_dilate F hN a t v j := by
    rw [pow_one]
    exact congrFun ((scalarFrame _).map_smul t v) j
  tendsto_frame F hN F' hN' a ha a' ha' p p' h h' H H' e he γ hγ hl y := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have := ((exists_isVerticalFrame hg F hN).choose_spec.choose_spec.tendsto_verticalDeriv hg
      (exists_isVerticalFrame hg F' hN').choose_spec.choose_spec ha ha' H H' he hγ hl).mul_const
        (y i)
    simp only [← scalarFrame_apply ((exists_isVerticalFrame hg F hN).choose_spec.choose_spec.ne_zero
      _) ((exists_isVerticalFrame hg F' hN').choose_spec.choose_spec.ne_zero _)] at this
    exact this

/-- **The topology of the relative tangent line**: the velocities of converging discs at the
vertical points of converging curves converge. -/
theorem tendsto_relativeTangent_mk (hg : 2 < 2 * g + n) {C' : StableNodalCurve g (n + 1)}
    {D' : ℕ → StableNodalCurve g (n + 1)} {h : ∀ k, C'.carrier → (D' k).carrier}
    (H : IsNearLimit C' D' h) {ρ : ℝ} {P : ∀ k, ℂ → (D' k).carrier} {Q : ℂ → C'.carrier}
    (hQ : IsDiscLimit h ρ P Q) (hP0 : ∀ᶠ k in atTop, P k 0 = verticalPoint (D' k))
    (hQ0 : Q 0 = verticalPoint C') {t : ℕ → ℂ} {t₀ : ℂ} (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun k => CurveBundle.Total.mk (V := relativeTangent hg) (C := D' k)
      (t k * curveDeriv (P k) 0 1 : ℂ)) atTop (𝓝 (CurveBundle.Total.mk (V := relativeTangent hg)
        (C := C') (t₀ * curveDeriv Q 0 1 : ℂ))) := by
  have hg' : 2 < 2 * g + (n + 1) := by omega
  set K := curveChart hg' (.mk C')
  have h0 : (curveAtlas hg' (.mk C')).toFun 0 = .mk C' :=
    (isOrbifoldAtlas_curveAtlas hg').apply_zero _
  have hne : Nonempty (ChartLift K C') :=
    ChartLift.nonempty_iff.2 ⟨0, (curveAtlas hg' _).zero_mem, h0⟩
  refine tendsto_of_strictMono fun φ hφ => ?_
  obtain ⟨ψ, hψ, r, s, G, hr⟩ := exists_tendsToLift (H.comp hφ) hne.some
  refine ⟨ψ, hψ, ?_⟩
  have hs0 : s.point = 0 := by
    have h1 : (curveAtlas hg' (.mk C')).toFun 0 = (curveAtlas hg' (.mk C')).toFun s.point := by
      rw [h0, K.apply_eq _ s.mem_source]
      exact mk_eq_mk_iff.2 ⟨_, s.isNodalIso⟩
    obtain ⟨γ, hγ⟩ := ((curveAtlas hg' (.mk C')).eq_iff _ (curveAtlas hg' _).zero_mem _
      s.mem_source).1 h1
    rw [← hγ, map_zero]
  have ha0 : K.param s.point = 0 := by rw [hs0, K.param_zero]
  set V := relativeTangent hg
  have hF := (exists_isVerticalFrame hg K.discs K.normalises).choose_spec.choose_spec
  have hQ' := (hQ.comp hφ).comp hψ
  have hP0' := (hφ.comp hψ).tendsto_atTop.eventually hP0
  have h1 := hF.tendsto (K.param s.point) (ha0 ▸ hF.zero_mem) _ G hr.isModelLimit ρ _ _
    (hQ'.comp_iso s.isNodalIso hr.tendsToIsoBy)
    (hP0'.mono fun k hk => (congrArg _ hk).trans (apply_verticalPoint (r k).isNodalIso))
    ((congrArg _ hQ0).trans (apply_verticalPoint s.isNodalIso))
  -- the vectors in the frame of the family
  have hmk : ∀ {D : StableNodalCurve g (n + 1)} (r : ChartLift K D) (v : V.fibre D),
      CurveBundle.Total.mk v = CurveBundle.Total.ofFrame V K.discs K.normalises
        (K.param r.point, V.frame _ _ _ (V.map r.iso r.isNodalIso v)) := fun r v =>
    CurveBundle.Total.mk_eq_mk_iff.2 ⟨r.iso, r.isNodalIso, (LinearEquiv.symm_apply_apply _ _).symm⟩
  have hc : ContinuousAt (CurveBundle.Total.ofFrame V K.discs K.normalises) (K.param s.point,
      V.frame _ _ _ (V.map s.iso s.isNodalIso (t₀ * curveDeriv Q 0 1 : ℂ))) :=
    (CurveBundle.Total.continuous_iff.1 continuous_id _ K.discs K.normalises).continuousAt
      (prod_mem_nhds (((V.isOpen_domain _ _).inter (isOpen_lt K.discs.paramEquiv.continuous.norm
        continuous_const)).mem_nhds (ha0 ▸ ⟨V.zero_mem_domain _ _, by simp⟩)) univ_mem)
  have key : Tendsto (fun k => V.frame _ _ _ (V.map (r k).iso (r k).isNodalIso
      (t (φ (ψ k)) * curveDeriv (P (φ (ψ k))) 0 1 : ℂ))) atTop
      (𝓝 (V.frame _ _ _ (V.map s.iso s.isNodalIso (t₀ * curveDeriv Q 0 1 : ℂ)))) := by
    have hlin : ∀ {D D₁ : StableNodalCurve g (n + 1)} (e : Biholomorph D.carrier D₁.carrier)
        {P : ℂ → D.carrier}, IsDisc ρ P → P 0 = verticalPoint D → ∀ c t : ℂ,
          c * curveDeriv (e.toEquiv ∘ P) 0 1 * t = c * verticalDeriv e (t * curveDeriv P 0 1) :=
      fun e P hP h0 c t => by
        rw [curveDeriv_comp_disc e hQ.pos hP h0, ← mul_one (t * _), ← smul_eq_mul (t * _) 1,
          map_smul, smul_eq_mul]
        ring
    refine tendsto_pi_nhds.2 fun i => ?_
    have h2 := h1.mul (ht.comp (hφ.comp hψ).tendsto_atTop)
    rw [hlin s.iso hQ.isDisc_limit hQ0] at h2
    exact h2.congr' ((hQ'.isDisc.and hP0').mono fun k hk => hlin (r k).iso hk.1 hk.2 _ _)
  exact ((hc.tendsto.comp (hr.isModelLimit.tendsto.prodMk_nhds key)).congr
    fun k => (hmk (r k) _).symm).mono_right (le_of_eq (congrArg 𝓝 (hmk s _).symm))

end GromovWitten
