/-
Model connections which are flat near a point of the surface.
-/
import Canon.Lemmas.InstantonFloer.ChangedModel
import Canon.Lemmas.InstantonFloer.SurfaceCurves
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Straighten
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.LineMonodromy
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SegmentCurvature
import Canon.Lemmas.FurtherProofs.SingularCobordism.Holonomy

/-!
# Flat model connections

A flat connection off a submanifold of codimension two has a parallel field near each point of the
submanifold: the holonomy around it.  For a model connection over a cobordism and a point of the
surface off the sheet the field consists of imaginary unit quaternions, so the connection is
reducible there.

## Main results

* `SingularInstanton.IsSingularModelAlong.exists_isReducedOn`: flat connections are reducible.
* `SingularInstanton.IsSingularModelAlong.exists_isReducedOn_of_not_tendsto`: so are those whose
  curvature does not tend to zero at the point.
-/

open scoped Topology Quaternion ContDiff Real RealInnerProductSpace
open Filter Set Metric
open FurtherProofs FurtherProofs.PropertyP
open FurtherProofs.PropertyP.Local (formCurvature)
open FurtherProofs.InstantonKnot.Model (exists_isFrameAlong_of_starConvex
  exists_eq_mul_of_isPreconnected)

noncomputable section

namespace SingularInstanton

/-! ### Polar coordinates -/

section Polar

variable {T : Type*} [NormedAddCommGroup T] {t : T} {ε : ℝ} {x y : T × ℂ}

/-- The domain of polar coordinates over the ball of radius `ε` about `(t, 0)`. -/
private def strip (t : T) (ε : ℝ) : Set (T × ℂ) := ball t ε ×ˢ {z | z.re < Real.log ε}

/-- Polar coordinates. -/
private def polar (x : T × ℂ) : T × ℂ := (x.1, Complex.exp x.2)

/-- One turn in polar coordinates. -/
private def turn (T : Type*) [NormedAddCommGroup T] : T × ℂ := (0, 2 * π * Complex.I)

/-- The inverse of the polar coordinates. -/
private def logarithm (x : T × ℂ) : T × ℂ := (x.1, Complex.log x.2)

private theorem isOpen_strip : IsOpen (strip t ε) :=
  isOpen_ball.prod (isOpen_lt Complex.continuous_re continuous_const)

private theorem add_turn_mem : x + turn T ∈ strip t ε ↔ x ∈ strip t ε := by simp [strip, turn]

private theorem polar_add_turn : polar (x + turn T) = polar x := by
  simp [polar, turn, Complex.exp_periodic x.2]

private theorem mem_ball_iff_strip (hε : 0 < ε) :
    polar x ∈ ball (t, 0) ε ↔ x ∈ strip t ε := by
  rw [← ball_prod_same, mem_prod, mem_ball_zero_iff, polar, Complex.norm_exp,
    ← Real.lt_log_iff_exp_lt hε]
  rfl

omit [NormedAddCommGroup T] in
private theorem polar_logarithm (hy : y.2 ≠ 0) : polar (logarithm y) = y :=
  Prod.ext rfl (Complex.exp_log hy)

/-- Periodic functions in polar coordinates. -/
private theorem eq_of_polar_eq {K : T × ℂ → ℍ[ℝ]} (hK : ∀ x ∈ strip t ε, K (x + turn T) = K x)
    (hx : x ∈ strip t ε) (hy : y ∈ strip t ε) (h : polar x = polar y) : K x = K y := by
  have h1 : Function.Periodic ((strip t ε).indicator K) (turn T) := fun z => by
    by_cases hz : z ∈ strip t ε
    · rw [indicator_of_mem hz, indicator_of_mem (add_turn_mem.2 hz), hK z hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt add_turn_mem.1 hz)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.snd h)
  have h2 : x = y + k • turn T :=
    Prod.ext ((congrArg Prod.fst h).trans (by simp [turn, polar])) (by simpa [turn] using hk)
  rw [← indicator_of_mem hx K, ← indicator_of_mem hy K, h2]
  exact h1.zsmul k y

end Polar

/-! ### Flat connections off a submanifold of codimension two -/

section Field

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : V → V →L[ℝ] ℍ[ℝ]} {q : V}

/-- The constant `m` in a parallel frame is a parallel field. -/
private theorem fderiv_add_lie_eq_zero {W : Set V} {g : V → ℍ[ℝ]} (hW : IsOpen W)
    (hα : IsConnectionOn α W) (hg : IsFrameAlong (.id ℝ V) α W g) (m : ℍ[ℝ]) (hq : q ∈ W) (v : V) :
    fderiv ℝ (fun y => g y * m * star (g y)) q v + ⁅α q v, g q * m * star (g q)⁆ = 0 := by
  have h1 := ((hg.contDiffOn.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have h2 := (h1.mul_const' m).mul' (conjugation.hasFDerivAt.comp q h1)
  have h3 : fderiv ℝ g q v = -(α q v * g q) := hg.fderiv_eq q v hq
  have h4 : star (α q v) = -α q v := Quaternion.star_eq_neg.2 (hα.re q v hq)
  have h5 : fderiv ℝ (fun y => g y * m * star (g y)) q v =
      g q * m * star (fderiv ℝ g q v) + fderiv ℝ g q v * m * star (g q) :=
    congrArg (fun L : V →L[ℝ] ℍ[ℝ] => L v) h2.fderiv
  rw [h5, h3, star_neg, star_mul, h4, Ring.lie_def]
  noncomm_ring

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {Φ : OpenPartialHomeomorph V (T × ℂ)} {t : T} {ε : ℝ}

/-- **The holonomy around a submanifold of codimension two** of a flat connection is parallel. -/
private theorem exists_parallel (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦ' : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hε : 0 < ε) (hb : ball (t, 0) ε ⊆ Φ.target)
    (hα : IsConnectionOn α {q ∈ Φ.source | (Φ q).2 ≠ 0})
    (hflat : ∀ q ∈ Φ.source, (Φ q).2 ≠ 0 → ∀ v w, formCurvature α q v w = 0) :
    ∃ (n : V → ℍ[ℝ]) (r : ℝ), (∀ q ∈ Φ.source, Φ q ∈ ball (t, 0) ε → (Φ q).2 ≠ 0 →
        ContDiffAt ℝ ∞ n q ∧ ‖n q‖ = 1 ∧ (n q).re = r ∧ ∀ v, fderiv ℝ n q v + ⁅α q v, n q⁆ = 0) ∧
      ∀ (c : ℝ → V) (ρ : ℝ), 0 < ρ → Differentiable ℝ c → c (2 * π) = c 0 →
        (∀ τ : ℝ, c τ ∈ Φ.source ∧ Φ (c τ) ∈ ball (t, 0) ε ∧
          (Φ (c τ)).2 = ρ * Complex.exp (τ * Complex.I)) →
        IsImaginaryPath (fun τ => α (c τ) (deriv c τ)) →
          PropertyP.transport (fun τ => α (c τ) (deriv c τ)) (2 * π) = n (c 0) := by
  have hW : IsOpen (strip t ε) := isOpen_strip
  have hO : IsOpen {q ∈ Φ.source | (Φ q).2 ≠ 0} :=
    Φ.isOpen_inter_preimage (isOpen_ne.preimage continuous_snd)
  let F (x : T × ℂ) : V := Φ.symm (polar x)
  have hF : ContDiffOn ℝ ∞ F (strip t ε) := hΦ'.comp
    (contDiff_fst.prodMk contDiff_snd.cexp).contDiffOn fun x hx => hb ((mem_ball_iff_strip hε).2 hx)
  have hFΦ {x} (hx : x ∈ strip t ε) : F x ∈ Φ.source ∧ Φ (F x) = polar x :=
    have h := hb ((mem_ball_iff_strip hε).2 hx)
    ⟨Φ.map_target h, Φ.right_inv h⟩
  have hFO : MapsTo F (strip t ε) {q ∈ Φ.source | (Φ q).2 ≠ 0} := fun x hx =>
    ⟨(hFΦ hx).1, (hFΦ hx).2 ▸ Complex.exp_ne_zero _⟩
  have hFt (x) : F (x + turn T) = F x := congrArg Φ.symm polar_add_turn
  -- a frame in polar coordinates
  let β (x : T × ℂ) : T × ℂ →L[ℝ] ℍ[ℝ] := (α (F x)).comp (fderiv ℝ F x)
  have hβ : IsConnectionOn β (strip t ε) :=
    ⟨(hα.contDiffOn.comp hF hFO).clm_comp (hF.fderiv_of_isOpen hW (by simp)),
      fun x v hx => hα.re _ _ (hFO hx)⟩
  have hWc : Convex ℝ (strip t ε) := (convex_ball _ _).prod (convex_halfSpace_re_lt _)
  obtain ⟨g, hg⟩ := exists_isFrameAlong_of_starConvex hβ (fun x hx v w => by
      rw [formCurvature_comp ((hα.contDiffOn.contDiffAt
        (hO.mem_nhds (hFO hx))).differentiableAt (by simp)) ((hF.contDiffAt
          (hW.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)) (.of_forall fun _ => rfl)]
      exact hflat _ (hFO hx).1 (hFO hx).2 _ _) hW subset_rfl
    (hWc.starConvex (x := (t, ((Real.log ε - 1 : ℝ) : ℂ))) ⟨mem_ball_self hε, by simp⟩)
  obtain ⟨m, hm, hgm⟩ := exists_eq_mul_of_isPreconnected hβ hW hWc.isPreconnected subset_rfl hg
    (hg.comp hW hW (φ := (· + turn T)) (by fun_prop) (fun x => add_turn_mem.2) fun x _ => by
      rw [fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.comp_id]
      simp only [β, hFt, ← fderiv_comp_add_right])
  have hmm : m * star m = 1 := mul_star_of_norm_eq_one hm
  let K (x : T × ℂ) : ℍ[ℝ] := g x * m * star (g x)
  have hK : ∀ x ∈ strip t ε, K (x + turn T) = K x := fun x hx => by
    simp only [K, Function.comp_apply] at hgm ⊢
    rw [hgm x hx, star_mul, ← mul_assoc, mul_assoc (g x * m), hmm, mul_one]
  let n (q : V) : ℍ[ℝ] := K (logarithm (Φ q))
  have hn {q} (hq : Φ q ∈ ball (t, 0) ε) (hq0 : (Φ q).2 ≠ 0) {x} (hx : polar x = Φ q) :
      n q = K x :=
    eq_of_polar_eq hK ((mem_ball_iff_strip hε).1 ((polar_logarithm hq0).symm ▸ hq))
      ((mem_ball_iff_strip hε).1 (hx ▸ hq)) ((polar_logarithm hq0).trans hx.symm)
  have hK1 {x} (hx : x ∈ strip t ε) : ‖K x‖ = 1 ∧ (K x).re = m.re := by
    have h1 := hg.norm_eq_one x hx
    refine ⟨by simp only [K, norm_mul, norm_star, h1, hm, one_mul], ?_⟩
    have h2 : star (g x) * g x = 1 := star_mul_of_norm_eq_one h1
    have h3 (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by simp; ring
    rw [h3, ← mul_assoc, h2, one_mul]
  refine ⟨n, m.re, fun q hq hqb hq0 => ?_, fun c ρ hρ hc hc0 h hi => ?_⟩
  · -- a branch of the logarithm near the point
    let B : Set (T × ℂ) := {z ∈ ball (t, 0) ε | z.2 / (Φ q).2 ∈ Complex.slitPlane}
    have hB : IsOpen B := isOpen_ball.inter
      (Complex.isOpen_slitPlane.preimage (continuous_snd.div_const _))
    have hW' := Φ.isOpen_inter_preimage hB
    have hqW : q ∈ Φ.source ∩ Φ ⁻¹' B := ⟨hq, hqb, by simp [hq0]⟩
    let l (y : V) : T × ℂ := ((Φ y).1, Complex.log ((Φ y).2 / (Φ q).2) + Complex.log (Φ q).2)
    have h0 {y} (hy : y ∈ Φ.source ∩ Φ ⁻¹' B) : (Φ y).2 ≠ 0 := fun h0 => by
      simpa [h0] using hy.2.2
    have hlΦ {y} (hy : y ∈ Φ.source ∩ Φ ⁻¹' B) : polar (l y) = Φ y := Prod.ext rfl (by
      rw [polar, Complex.exp_add, Complex.exp_log (div_ne_zero (h0 hy) hq0), Complex.exp_log hq0,
        div_mul_cancel₀ _ hq0])
    have hlW {y} (hy : y ∈ Φ.source ∩ Φ ⁻¹' B) : l y ∈ strip t ε :=
      (mem_ball_iff_strip hε).1 (hlΦ hy ▸ hy.2.1)
    have hl : ContDiffOn ℝ ∞ l (Φ.source ∩ Φ ⁻¹' B) := fun y hy => by
      have h1 := hΦ.contDiffAt (Φ.open_source.mem_nhds hy.1)
      exact (h1.fst.prodMk (((Complex.contDiffAt_log hy.2.2).restrict_scalars ℝ).comp y
        (h1.snd.div_const _) |>.add contDiffAt_const)).contDiffWithinAt
    have hG : IsFrameAlong (.id ℝ V) α (Φ.source ∩ Φ ⁻¹' B) (g ∘ l) :=
      hg.comp hW hW' hl (fun y => hlW) fun y hy => by
        have h1 := ((hF.contDiffAt (hW.mem_nhds (hlW hy))).differentiableAt
          (by simp)).hasFDerivAt.comp y ((hl.contDiffAt (hW'.mem_nhds hy)).differentiableAt
            (by simp)).hasFDerivAt
        have h2 : F ∘ l =ᶠ[𝓝 y] id := by
          filter_upwards [hW'.mem_nhds hy] with z hz
          exact (congrArg Φ.symm (hlΦ hz)).trans (Φ.left_inv hz.1)
        have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_id y)
        simp only [β]
        rw [ContinuousLinearMap.comp_assoc, h3, ContinuousLinearMap.comp_id]
        exact congrArg α h2.self_of_nhds.symm
    have hnG : n =ᶠ[𝓝 q] fun y => (g ∘ l) y * m * star ((g ∘ l) y) := by
      filter_upwards [hW'.mem_nhds hqW] with y hy using hn hy.2.1 (h0 hy) (hlΦ hy)
    have hg' := hG.contDiffOn.contDiffAt (hW'.mem_nhds hqW)
    refine ⟨((hg'.mul contDiffAt_const).mul
      (conjugation.contDiff.contDiffAt.comp q hg')).congr_of_eventuallyEq hnG, ?_, ?_, fun v => ?_⟩
    · exact hnG.self_of_nhds ▸ (hK1 (hlW hqW)).1
    · exact hnG.self_of_nhds ▸ (hK1 (hlW hqW)).2
    · rw [hnG.fderiv_eq, hnG.self_of_nhds]
      exact fderiv_add_lie_eq_zero hW' ⟨hα.contDiffOn.mono fun y hy => ⟨hy.1, h0 hy⟩,
        fun y v hy => hα.re y v ⟨hy.1, h0 hy⟩⟩ hG m hqW v
  · -- the frame along the curve
    let ℓ (τ : ℝ) : T × ℂ := ((Φ (c τ)).1, Real.log ρ + τ * Complex.I)
    have hℓ (τ) : polar (ℓ τ) = Φ (c τ) := Prod.ext rfl (by
      rw [(h τ).2.2, polar, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ])
    have hℓW (τ) : ℓ τ ∈ strip t ε := (mem_ball_iff_strip hε).1 (hℓ τ ▸ (h τ).2.1)
    have hℓF (τ) : F (ℓ τ) = c τ := (congrArg Φ.symm (hℓ τ)).trans (Φ.left_inv (h τ).1)
    have hℓd (τ) : HasDerivAt ℓ (deriv ℓ τ) τ := DifferentiableAt.hasDerivAt
      ((((hΦ.contDiffAt (Φ.open_source.mem_nhds (h τ).1)).differentiableAt (by simp)).comp τ
        (hc τ)).fst.prodMk ((Complex.ofRealCLM.differentiableAt.mul_const _).const_add _))
    have hb (τ) : α (c τ) (deriv c τ) = β (ℓ τ) (deriv ℓ τ) := by
      have h1 := ((hF.contDiffAt (hW.mem_nhds (hℓW τ))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt τ (hℓd τ)
      rw [(h1.congr_of_eventuallyEq (.of_forall fun s => (hℓF s).symm)).deriv]
      exact congrArg (α · _) (hℓF τ).symm
    have h1 := hi.eq_transport_mul (u := g ∘ ℓ) (fun τ => by
      refine (((hg.contDiffOn.contDiffAt (hW.mem_nhds (hℓW τ))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt τ (hℓd τ)).congr_deriv ?_
      rw [hb]
      exact hg.fderiv_eq _ _ (hℓW τ)) (2 * π)
    have h2 : ℓ (2 * π) = ℓ 0 + turn T := by simp [ℓ, turn, hc0]
    rw [Function.comp_apply, h2] at h1
    have h3 := (hgm _ (hℓW 0)).symm.trans h1
    rw [hn (h 0).2.1 (by simp [(h 0).2.2, hρ.ne']) (hℓ 0)]
    simp only [K]
    rw [h3, Function.comp_apply, mul_assoc, mul_star_of_norm_eq_one (hg.norm_eq_one _ (hℓW 0)),
      mul_one]

end Field

/-! ### Model connections -/

/-- A disc on which a defining function is a coordinate is transverse to the surface. -/
private theorem IsSurfaceFunctionOn.surjective_fderiv_disc {S V V' : Set (ℝ × ℍ[ℝ])}
    {ζ ζ' : ℝ → ℍ[ℝ] → ℂ} {f : ℂ → ℝ × ℍ[ℝ]} (h : IsSurfaceFunctionOn S V ζ)
    (h' : IsSurfaceFunctionOn S V' ζ') (hf : ContDiffAt ℝ ∞ f 0)
    (hf1 : ∀ᶠ z in 𝓝 0, ‖(f z).2‖ = 1 ∧ ζ (f z).1 (‖(f z).2‖⁻¹ • (f z).2) = z) (hS : f 0 ∈ S)
    (hV : f 0 ∈ V) (hV' : f 0 ∈ V') :
    Function.Surjective (fderiv ℝ (fun z => ζ' (f z).1 (‖(f z).2‖⁻¹ • (f z).2)) 0) := by
  have h1 := hf1.self_of_nhds.1
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hG := (h.contDiffAt hV h1).differentiableAt (by simp)
  have hG' := (h'.contDiffAt hV' h1).differentiableAt (by simp)
  have h2 (v : ℂ) : ⟪(f 0).2, (fderiv ℝ f 0 v).2⟫ = 0 := by
    have h3 := (hasFDerivAt_snd.comp 0 hd).norm_sq.unique
      ((hasFDerivAt_const (1 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (hf1.mono fun z hz => by simp [hz.1]))
    simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h3
  have h3 := (HasFDerivAt.comp (f := f) 0 hG.hasFDerivAt hd).unique
    ((hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (hf1.mono fun z hz => hz.2))
  have h4 := (HasFDerivAt.comp (f := f) 0 hG'.hasFDerivAt hd).fderiv
  refine (LinearMap.injective_iff_surjective (f := (fderiv ℝ (fun z =>
    ζ' (f z).1 (‖(f z).2‖⁻¹ • (f z).2)) 0).toLinearMap)).1
      ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  obtain ⟨w, hw, -⟩ := exists_ofComponents_eq h1 (h2 v)
  have h5 := h'.surfaceDeriv_eq_zero h h1 hS hV' hV (c := w) (by
    rw [surfaceDeriv_eq_fderiv h1 hG', hw]
    exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h4).symm.trans hv)
  rw [surfaceDeriv_eq_fderiv h1 hG, hw] at h5
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h3).symm.trans h5

/-- **Model connections which are flat near a point** of the surface are reducible there. -/
theorem IsSingularModelAlong.exists_isReducedOn {S P : Set (ℝ × ℍ[ℝ])} {A : PairPath}
    (hS : IsSurface S) (hP : IsSheet S P) (hA : IsSingularModelAlong S P A) {p : ℝ × ℍ[ℝ]}
    (hpS : p ∈ S) (hpP : p ∉ P) (hf : ∀ᶠ q in 𝓝 p, q.2 ∈ sliceComplement S P q.1 → ∀ k,
      curvatureElectric A q.1 k q.2 = 0 ∧ curvatureForm (A q.1).2 k q.2 = 0) :
    ∃ U n, IsOpen U ∧ p ∈ U ∧ IsReducedOn S P U A n := by
  have h1 := hS.1 p hpS
  obtain ⟨V, ζ, hV, h⟩ : ∃ V ζ, p ∈ V ∧ IsSurfaceFunctionOn S V ζ := hS.2 p.1 p.2 h1
  obtain ⟨O, hO, hOo, hpO⟩ := _root_.eventually_nhds_iff.1 hf
  -- coordinates
  let G (q : ℝ × ℍ[ℝ]) : ℂ := ζ q.1 (‖q.2‖⁻¹ • q.2)
  have hU : IsOpen (overCylinder (V ∩ Pᶜ ∩ O)) :=
    isOpen_overCylinder ((h.1.inter hP.1.isOpen_compl).inter hOo)
  have hpU : p ∈ overCylinder (V ∩ Pᶜ ∩ O) :=
    ⟨fun h0 => by simp [h0] at h1, (toCylinder_of_norm_eq_one h1).symm ▸ ⟨⟨hV, hpP⟩, hpO⟩⟩
  have hG : ContDiffOn ℝ ∞ G (overCylinder (V ∩ Pᶜ ∩ O)) :=
    h.2.1.mono fun q hq => ⟨hq.1, hq.2.1.1⟩
  have hGS {q} (hq : q ∈ overCylinder (V ∩ Pᶜ ∩ O)) : G q = 0 ↔ toCylinder q ∈ S :=
    h.2.2.1 _ _ (norm_toCylinder hq.1) hq.2.1.1
  have hGd := (hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  obtain ⟨π', hπ'⟩ := Lasagna.GlTwo.exists_complement (F := EuclideanSpace ℝ (Fin 3))
    (fderiv ℝ G p) (fun z => by
      obtain ⟨w, hw⟩ := h.2.2.2 p ⟨hpS, hV⟩ z
      exact ⟨_, (surfaceDeriv_eq_fderiv h1 hGd w).symm.trans hw⟩)
    (by simp [Quaternion.finrank_eq_four])
  obtain ⟨Φ, hpΦ, hΦU, hΦ, hΦ', -⟩ :=
    Lasagna.GlTwo.exists_straightening_of_equation hU hG hpU π' hπ'
  have hΦs : ContDiffOn ℝ ∞ Φ Φ.source :=
    (π'.contDiff.contDiffOn.prodMk (hG.mono hΦU)).congr hΦ
  have hΦp : Φ p = (π' p, 0) := (hΦ p hpΦ).trans
    (Prod.ext rfl ((hGS hpU).2 ((toCylinder_of_norm_eq_one h1).symm ▸ hpS)))
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 Φ.open_target _ (hΦp ▸ Φ.map_source hpΦ)
  have hpU' : p ∈ Φ.source ∩ Φ ⁻¹' ball (π' p, 0) ε :=
    ⟨hpΦ, by rw [mem_preimage, hΦp]; exact mem_ball_self hε⟩
  -- the holonomy
  have hW : IsOpen {q ∈ Φ.source | (Φ q).2 ≠ 0} :=
    Φ.isOpen_inter_preimage (isOpen_ne.preimage continuous_snd)
  have hWS : ∀ q ∈ {q ∈ Φ.source | (Φ q).2 ≠ 0},
      q.2 ≠ 0 ∧ ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1 := fun q hq =>
    have h2 := hΦU hq.1
    ⟨h2.1, norm_toCylinder h2.1, fun h3 => hq.2
      ((congrArg Prod.snd (hΦ q hq.1)).trans ((hGS h2).2 h3)), h2.2.1.2⟩
  have hAs := Orbifold.isSmoothOver_component hA.1
  have hα := InstantonKnot.isConnectionOn_cylinderForm hAs hW hWS
    fun μ t x hx => Orbifold.re_component hA.1 μ hx
  obtain ⟨n, r, hn, hol⟩ := exists_parallel hΦs hΦ' hε hb hα fun q hq hq0 =>
    InstantonKnot.formCurvature_cylinderForm hAs hW hWS (fun q hq =>
      hO (toCylinder q) (hΦU hq.1).2.2 (hWS q hq).2) ⟨hq, hq0⟩
  -- a disc across the surface
  let f (z : ℂ) : ℝ × ℍ[ℝ] := toCylinder (Φ.symm (π' p, z))
  have hf0 : f 0 = p := by
    simp only [f, ← hΦp, Φ.left_inv hpΦ, toCylinder_of_norm_eq_one h1]
  have hfb {z : ℂ} (hz : ‖z‖ < ε) : ContDiffAt ℝ ∞ f z ∧ ‖(f z).2‖ = 1 ∧ G (f z) = z ∧
      f z ∈ overCylinder (V ∩ Pᶜ ∩ O) := by
    have h2 : (π' p, z) ∈ Φ.target := hb (by
      rw [← ball_prod_same]
      exact ⟨mem_ball_self hε, mem_ball_zero_iff.2 hz⟩)
    have h3 := Φ.map_target h2
    have h4 := hΦU h3
    have h5 : ContDiffAt ℝ ∞ (fun z => Φ.symm (π' p, z)) z :=
      (hΦ'.contDiffAt (Φ.open_target.mem_nhds h2)).comp z (contDiffAt_const.prodMk contDiffAt_id)
    refine ⟨ContDiffAt.comp (g := toCylinder) z (contDiffOn_toCylinder.contDiffAt
      ((isOpen_ne.preimage continuous_snd).mem_nhds h4.1)) h5, norm_toCylinder h4.1, ?_,
      toCylinder_mem h4⟩
    refine Eq.trans ?_ (congrArg Prod.snd ((hΦ _ h3).symm.trans (Φ.right_inv h2)))
    exact congrArg (fun q : ℝ × ℍ[ℝ] => ζ q.1 q.2)
      (toCylinder_of_norm_eq_one (norm_toCylinder h4.1))
  have hfε : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < ε := by
    filter_upwards [ball_mem_nhds 0 hε] with z hz using mem_ball_zero_iff.1 hz
  have hfS {z : ℂ} (hz : ‖z‖ < ε) : f z ∈ S ↔ z = 0 := by
    have h2 := hfb hz
    have h3 := hGS h2.2.2.2
    rwa [h2.2.2.1, toCylinder_of_norm_eq_one h2.2.1, iff_comm] at h3
  obtain rfl : r = 0 := by
    have h2 := Orbifold.tendsto_re_holonomyCylinder hA (f := f) (hfε.mono fun z hz => (hfb hz).1)
      (hfε.mono fun z hz => ⟨(hfb hz).2.1, fun hz0 => not_or_intro (mt (hfS hz).1 hz0)
        (toCylinder_of_norm_eq_one (hfb hz).2.1 ▸ (hfb hz).2.2.2.2.1.2)⟩) (hf0.symm ▸ hpS)
      fun V' ζ' hV' hζ' => h.surjective_fderiv_disc hζ' (hfb (z := 0) (by simpa using hε)).1
        (hfε.mono fun z hz => ⟨(hfb hz).2.1, (hfb hz).2.2.1⟩) (hf0.symm ▸ hpS) (hf0.symm ▸ hV) hV'
    have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < ε ∧ f z ∈ Φ.source ∩ Φ ⁻¹' ball (π' p, 0) ε :=
      hfε.and ((hfb (z := 0) (by simpa using hε)).1.continuousAt.eventually
        ((Φ.isOpen_inter_preimage isOpen_ball).mem_nhds (hf0.symm ▸ hpU')))
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2
    filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
    let z (τ : ℝ) : ℂ := ρ * Complex.exp (τ * Complex.I)
    have hz (τ) : z τ ∈ ball 0 δ := by simp [z, Complex.norm_exp, abs_of_pos hρ.1, hρ.2]
    have hz0 (τ) : z τ ≠ 0 := by simp [z, hρ.1.ne']
    have hzs : ContDiff ℝ ∞ z :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    have hc : ContDiff ℝ ∞ fun τ => f (z τ) := contDiff_iff_contDiffAt.2 fun τ =>
      (hfb (h4 _ (hz τ)).1).1.comp τ hzs.contDiffAt
    have hcΦ (τ) : (Φ (f (z τ))).2 = z τ :=
      (congrArg Prod.snd (hΦ _ (h4 _ (hz τ)).2.1)).trans (hfb (h4 _ (hz τ)).1).2.2.1
    have hi : IsImaginaryPath fun τ =>
        InstantonKnot.cylinderForm A (f (z τ)) (deriv (fun τ => f (z τ)) τ) :=
      have h5 (τ) : f (z τ) ∈ {q ∈ Φ.source | (Φ q).2 ≠ 0} :=
        ⟨(h4 _ (hz τ)).2.1, (hcΦ τ).symm ▸ hz0 τ⟩
      ⟨(hα.contDiffOn.continuousOn.comp_continuous hc.continuous h5).clm_apply
        (hc.continuous_deriv (by simp)), fun τ => hα.re _ _ (h5 τ)⟩
    rw [InstantonKnot.holonomyCylinder_eq (hc.differentiable (by simp))
      (fun τ => (hfb (h4 _ (hz τ)).1).2.1) hi, hol _ ρ hρ.1 (hc.differentiable (by simp))
        (by simp [z]) (fun τ => ⟨(h4 _ (hz τ)).2.1, (h4 _ (hz τ)).2.2, hcΦ τ⟩) hi]
    exact (hn _ (h4 _ (hz 0)).2.1 (h4 _ (hz 0)).2.2 ((hcΦ 0).symm ▸ hz0 0)).2.2.1.symm
  have hn' {t x} (hx : x ∈ sliceComplement S P t)
      (hU' : (t, x) ∈ Φ.source ∩ Φ ⁻¹' ball (π' p, 0) ε) := hn (t, x) hU'.1 hU'.2 fun h2 =>
    hx.2.1 (by
      have h3 := (hGS (hΦU hU'.1)).1 ((congrArg Prod.snd (hΦ _ hU'.1)).symm.trans h2)
      rwa [toCylinder_of_norm_eq_one (p := (t, x)) hx.1] at h3)
  refine ⟨_, fun t x => n (t, x), Φ.isOpen_inter_preimage isOpen_ball, hpU', fun q hq => ?_, 0, 0,
    fun k => ⟨contDiffOn_const, contDiffOn_const⟩, fun t x hx hU' => ?_⟩
  · have h2 : q.2 ≠ 0 := fun h2 => by simpa [h2] using hq.2.1
    exact (ContDiffAt.comp (g := n) (f := toCylinder) q (hn' hq.2 hq.1).1
      (contDiffOn_toCylinder.contDiffAt ((isOpen_ne.preimage continuous_snd).mem_nhds
        h2))).contDiffWithinAt
  · obtain ⟨h2, h3, h4, h5⟩ := hn' hx hU'
    have h6 := (h2.differentiableAt (by simp)).hasFDerivAt
    refine ⟨h4, h3, fun k => ?_, ?_, fun k => ?_⟩
    · simpa using hO (t, x) (toCylinder_of_norm_eq_one (p := (t, x)) hx.1 ▸ (hΦU hU'.1).2.2) hx k
    · have h7 : HasDerivAt (fun s => n (s, x)) _ t := HasFDerivAt.comp_hasDerivAt t h6
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
      simpa [h7.deriv, InstantonKnot.cylinderForm_apply, hx.1] using h5 (1, 0)
    · have h7 := HasFDerivAt.comp (g := n) x h6 (hasFDerivAt_prodMk_right t x)
      refine (congrArg (· + ⁅(A t).2 k x, n (t, x)⁆) (frameDeriv_eq_of_hasFDerivAt k h7)).trans ?_
      simpa [InstantonKnot.cylinderForm_apply, GaugeAnalysis.HopfFlat.radialForm_frame _ k hx.1]
        using h5 (0, x * imUnit k)

/-- **Model connections whose curvature does not tend to zero** at a point of the surface are
reducible there. -/
theorem IsSingularModelAlong.exists_isReducedOn_of_not_tendsto {S P : Set (ℝ × ℍ[ℝ])} {A : PairPath}
    (hS : IsSurface S) (hA : IsSingularModelAlong S P A) {p : ℝ × ℍ[ℝ]} (hp : p ∈ S) {k : Fin 3}
    (h : ¬Tendsto (fun q => (curvatureElectric A q.1 k q.2, curvatureForm (A q.1).2 k q.2))
      (𝓝[{q | q.2 ∈ sliceComplement S P q.1}] p) (𝓝 0)) :
    ∃ U n, IsOpen U ∧ p ∈ U ∧ IsReducedOn S P U A n := by
  obtain ⟨U, n, E, β, hU, hpU, hn, hEβ, hF⟩ := hA.2.1 p (.inl hp)
  have h1 {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : ‖x‖⁻¹ • x = x := by rw [hx, inv_one, one_smul]
  let O : Set (ℝ × ℍ[ℝ]) := {q | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U}
  let G (q : ℝ × ℍ[ℝ]) : ℝ × ℝ := (E k q.1 (‖q.2‖⁻¹ • q.2), β k q.1 (‖q.2‖⁻¹ • q.2))
  have hO : IsOpen O := InstantonKnot.isOpen_normalize_preimage hU
  have hpO : p ∈ O :=
    ⟨norm_ne_zero_iff.1 ((hS.1 p hp).trans_ne one_ne_zero), (h1 (hS.1 p hp)).symm ▸ hpU⟩
  have hG : ContinuousOn G O := (hEβ k).1.continuousOn.prodMk (hEβ k).2.continuousOn
  have hGp : G p ≠ 0 := fun h0 => h <| by
    have h2 := (hG.continuousAt (hO.mem_nhds hpO)).norm.tendsto
    rw [h0, norm_zero] at h2
    refine squeeze_zero_norm' (eventually_nhdsWithin_iff.2 ?_) (h2.mono_left nhdsWithin_le_nhds)
    filter_upwards [hU.mem_nhds hpU] with q hq hqS
    obtain ⟨-, h3, h4, -⟩ := hF q.1 q.2 hqS hq
    simp [G, h1 hqS.1, (h4 k).1, (h4 k).2, norm_smul, h3, Prod.norm_def]
  refine ⟨U ∩ (O ∩ G ⁻¹' {0}ᶜ), n,
    hU.inter (hG.isOpen_inter_preimage hO isOpen_compl_singleton), ⟨hpU, hpO, hGp⟩,
    hn.mono fun q hq => ⟨hq.1.1, hq.2⟩, E, β, fun k => ⟨(hEβ k).1.mono fun q hq => ⟨hq.1, hq.2.1⟩,
      (hEβ k).2.mono fun q hq => ⟨hq.1, hq.2.1⟩⟩, fun t x hx hxU => ?_⟩
  obtain ⟨h2, h3, h4, h5⟩ := hF t x hx hxU.1
  refine ⟨h2, h3, h4, h5 ⟨k, ?_⟩⟩
  have h6 : G (t, x) ≠ 0 := hxU.2.2
  simpa [G, h1 hx.1, imp_iff_not_or] using h6

end SingularInstanton
