/-
Circles round the edge of a spanning surface in its charts.
-/
import Canon.Lemmas.GordonLitherland.AngleSum
import Canon.Lemmas.GordonLitherland.ComplementRing
import Canon.Lemmas.GordonLitherland.QuadrantJump
import Canon.Lemmas.Knot.GordonLitherland.InwardPush

/-!
# Chart circles round a link

In a chart in which a link is the axis `y₀ = y₁ = 0`, every circle round the axis in a small ball
about a point of the axis has linking integrals with the components whose sum is `± 4π`: it is
deformed to a short circle round the point, that one to an ellipse in the plane spanned by the
images of the first two axes, and this links its own component once and no other one.

## Main results

* `Knot.GordonLitherland.exists_ball_abs_sum_linkingIntegral_eq`.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

namespace Knot.GordonLitherland

/-- The direction at angle `θ` in the plane of the first two axes, from the second axis on. -/
def axisDir (θ : ℝ) : E3 :=
  Real.cos θ • EuclideanSpace.single 1 1 + Real.sin θ • EuclideanSpace.single 0 1

/-- The circle of the chart round the axis with centre `c` and radius `a`. -/
def axisCircle (φ : OpenPartialHomeomorph E3 E3) (c : E3) (a θ : ℝ) : E3 :=
  φ.symm (c + a • axisDir θ)

/-- The coordinates of a direction across the axis. -/
theorem axisDir_apply (θ : ℝ) :
    axisDir θ 0 = Real.sin θ ∧ axisDir θ 1 = Real.cos θ ∧ axisDir θ 2 = 0 := by
  simp [axisDir]

/-- A direction across the axis is a unit vector. -/
theorem norm_axisDir (θ : ℝ) : ‖axisDir θ‖ = 1 := by
  obtain ⟨h0, h1, h2⟩ := axisDir_apply θ
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, h0, h1, h2]
  simp [Real.sin_sq_add_cos_sq]

/-- The circles are closed. -/
theorem periodic_axisCircle (φ : OpenPartialHomeomorph E3 E3) (c : E3) (a : ℝ) :
    Function.Periodic (axisCircle φ c a) (2 * Real.pi) := fun θ => by
  simp [axisCircle, axisDir]

/-- The directions are smooth. -/
theorem contDiff_axisDir : ContDiff ℝ ∞ axisDir :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- A family of chart circles in the target is smooth. -/
theorem contDiff_axisCircle {φ : OpenPartialHomeomorph E3 E3}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {c : P → E3} {a θ : P → ℝ} (hc : ContDiff ℝ ∞ c) (ha : ContDiff ℝ ∞ a)
    (hθ : ContDiff ℝ ∞ θ) (hmem : ∀ u, c u + a u • axisDir (θ u) ∈ φ.target) :
    ContDiff ℝ ∞ fun u => axisCircle φ (c u) (a u) (θ u) :=
  (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)).comp_contDiff
    (hc.add (ha.smul (contDiff_axisDir.comp hθ))) hmem

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {φ : OpenPartialHomeomorph E3 E3}

/-- A short chart circle round a point of a component has linking integral `± 4π` with it. -/
theorem eventually_abs_linkingIntegral_axisCircle
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {j : Fin n} {t₀ : ℝ}
    (hp : L j t₀ ∈ φ.source)
    (hflat : ∀ x ∈ φ.source ∩ L.carrier, φ x 0 = 0 ∧ φ x 1 = 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      |linkingIntegral (L j) (axisCircle φ (φ (L j t₀)) ρ)| = 4 * Real.pi := by
  set d : ℝ → E3 := fun s => L j (s + t₀) with hd
  have hds : ContDiff ℝ ∞ d := (L.contDiff j).comp (contDiff_id.add contDiff_const)
  have hdp : Function.Periodic d (2 * Real.pi) := fun s => by
    simp only [hd]
    rw [add_right_comm, L.periodic j]
  have hdinj : ∀ s t, d s = d t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t h => by
    obtain ⟨k, hk⟩ := (L.injective h).2
    exact ⟨k, by linarith⟩
  set p := L j t₀ with hp'
  set q := φ p with hq
  set D := fderiv ℝ φ.symm q
  set T := deriv d 0 with hTdef
  have hT : T = deriv (L j) t₀ := by rw [hTdef, hd, deriv_comp_add_const, zero_add]
  have hd0 : d 0 = p := by simp [hd, hp']
  have hcoord : ∀ k : Fin 3, k = 0 ∨ k = 1 → fderiv ℝ φ p T k = 0 := by
    intro k hk
    rw [hT]
    refine fderiv_chart_apply_eq_zero_of_mem_tangentConeAt hφ hp (fun x hx => ?_)
      (BallCurve.hasDerivAt_mem_tangentConeAt
        ((L.contDiff j).differentiable (by simp) t₀).hasDerivAt fun s => L.apply_mem_carrier j s)
    have h0 := hflat p ⟨hp, L.apply_mem_carrier j t₀⟩
    have hx' := hflat x hx
    rcases hk with rfl | rfl
    · rw [hx'.1, h0.1]
    · rw [hx'.2, h0.2]
  set a := D (EuclideanSpace.single 1 1) with ha
  set b := D (EuclideanSpace.single 0 1) with hb
  have hab : ∀ x y z : ℝ, x • T + y • a + z • b = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro x y z he
    have he' := congrArg (fderiv ℝ φ p) he
    simp only [map_add, map_smul, map_zero, ha, hb, D, hq,
      fderiv_chart_comp_symm hφ hp] at he'
    have e0 := congrArg (fun v : E3 => v 0) he'
    have e1 := congrArg (fun v : E3 => v 1) he'
    simp [hcoord 0 (.inl rfl)] at e0
    simp [hcoord 1 (.inr rfl)] at e1
    subst e0 e1
    refine ⟨?_, rfl, rfl⟩
    simp only [zero_smul, add_zero] at he
    exact (smul_eq_zero.1 he).resolve_right (hT ▸ L.deriv_ne_zero j t₀)
  -- a compact cone round the ellipse that avoids the tangent line
  set lin : ℝ → E3 := fun θ => Real.cos θ • a + Real.sin θ • b with hlin
  have hlinc : Continuous lin := by simp only [hlin]; fun_prop
  have hK : IsCompact (lin '' Icc 0 (2 * Real.pi)) := isCompact_Icc.image hlinc
  have hline : IsClosed ((ℝ ∙ T : Submodule ℝ E3) : Set E3) :=
    Submodule.closed_of_finiteDimensional _
  have hdisj : Disjoint (lin '' Icc 0 (2 * Real.pi)) ((ℝ ∙ T : Submodule ℝ E3) : Set E3) := by
    rw [disjoint_left]
    rintro _ ⟨θ, -, rfl⟩ hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    obtain ⟨-, h1, h2⟩ := hab (-r) (Real.cos θ) (Real.sin θ) (by
      rw [neg_smul, hr, hlin]
      simp only
      abel)
    simpa [h1, h2] using Real.sin_sq_add_cos_sq θ
  obtain ⟨η, hη, hηd⟩ := hdisj.exists_cthickenings hK hline
  have hoff : ∀ c ∈ cthickening η (lin '' Icc 0 (2 * Real.pi)), ∀ r : ℝ, c ≠ r • T :=
    fun c hc r he => disjoint_left.1 hηd hc (self_subset_cthickening _ (he ▸
      Submodule.smul_mem _ r (Submodule.mem_span_singleton_self T)))
  obtain ⟨ε₀, hε₀, hmiss⟩ := exists_pos_forall_add_smul_eq (t₀ := 0) (hds.of_le ENat.LEInfty.out)
    hdp hdinj (by rw [← hTdef, hT]; exact L.deriv_ne_zero j t₀) (hK.cthickening (r := η))
    (fun c hc r he => absurd he (hoff c hc r))
    fun _ _ _ => .inr fun h0 => hoff 0 h0 0 (zero_smul ℝ T).symm
  have hψ : ContDiffOn ℝ ∞ φ.symm φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  have hqt : q ∈ φ.target := φ.map_source hp
  have hsmall := Metric.eventually_nhds_iff.1 (((hψ.differentiableOn (by simp)).differentiableAt
    (φ.open_target.mem_nhds hqt)).hasFDerivAt.isLittleO.def hη)
  obtain ⟨δ, hδ, hsmall⟩ := hsmall
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 φ.open_target q hqt
  have hell := eventually_abs_linkingIntegral_ellipse (a := a) (b := b) hds hdp hdinj hab
  filter_upwards [hell, Ioo_mem_nhdsGT hε₀, Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT hr]
    with ρ hρell hρ hρδ hρr
  have hmemt : ∀ θ, q + ρ • axisDir θ ∈ φ.target := fun θ => hrt (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_axisDir, mul_one,
      Real.norm_eq_abs, abs_of_pos hρ.1]
    exact hρr.2)
  set γ := axisCircle φ q ρ with hγ
  have hγs : ContDiff ℝ ∞ γ :=
    contDiff_axisCircle hφ contDiff_const contDiff_const contDiff_id hmemt
  -- the straight deformation to the ellipse misses the curve
  set G : ℝ → ℝ → E3 := fun s θ =>
    (d 0 + ρ • lin θ) + Real.smoothTransition s • (γ θ - (d 0 + ρ • lin θ)) with hG
  have hGp : ∀ s, Function.Periodic (G s) (2 * Real.pi) := fun s θ => by
    simp only [hG, hγ, periodic_axisCircle φ q ρ θ, hlin, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hne : ∀ s t θ, d t ≠ G s θ := by
    intro s t θ he
    obtain ⟨θ', hθ', e⟩ := (hGp s).exists_mem_Ico₀ Real.two_pi_pos θ
    rw [e] at he
    have herr : ‖γ θ' - (d 0 + ρ • lin θ')‖ ≤ η * ρ := by
      have := hsmall (show dist (q + ρ • axisDir θ') q < δ by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_axisDir, mul_one,
          Real.norm_eq_abs, abs_of_pos hρ.1]
        exact hρδ.2)
      have hDlin : fderiv ℝ φ.symm q (ρ • axisDir θ') = ρ • lin θ' := by
        simp [axisDir, hlin, ha, hb, D]
      rw [add_sub_cancel_left, hDlin, φ.left_inv hp, norm_smul, norm_axisDir, mul_one,
        Real.norm_eq_abs, abs_of_pos hρ.1, sub_sub] at this
      rwa [hd0]
    set c := lin θ' + ρ⁻¹ • Real.smoothTransition s • (γ θ' - (d 0 + ρ • lin θ')) with hc
    have hcC : c ∈ cthickening η (lin '' Icc 0 (2 * Real.pi)) := by
      refine mem_cthickening_of_dist_le _ (lin θ') _ _ (mem_image_of_mem _
        (Ico_subset_Icc_self hθ')) ?_
      rw [dist_eq_norm, hc, add_sub_cancel_left, norm_smul, norm_smul, norm_inv,
        Real.norm_of_nonneg hρ.1.le, Real.norm_of_nonneg (Real.smoothTransition.nonneg s),
        inv_mul_le_iff₀ hρ.1, mul_comm ρ η]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one s)).trans herr
    obtain ⟨h0, -⟩ := hmiss ρ hρ.1 hρ.2 t c hcC (by
      rw [he, hc, smul_add, smul_inv_smul₀ hρ.1.ne']
      simp only [hG]
      rw [add_assoc])
    exact hoff c hcC 0 (by rw [h0, zero_smul])
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => d) (g₂ := G)
    ((hds.comp contDiff_snd).of_le ENat.LEInfty.out)
    (ContDiff.of_le (by
      have h1 : ContDiff ℝ ∞ fun u : ℝ × ℝ => γ u.2 := hγs.comp contDiff_snd
      have h2 : ContDiff ℝ ∞ fun u : ℝ × ℝ => Real.smoothTransition u.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      simp only [hG, hlin]
      fun_prop) ENat.LEInfty.out)
    (fun _ => hdp) hGp hne 0 1
  simp only [hG, Real.smoothTransition.zero, Real.smoothTransition.one, zero_smul, add_zero,
    one_smul, add_sub_cancel] at key
  have hshift : linkingIntegral (L j) γ = linkingIntegral d γ := by
    have hγp : Function.Periodic γ (2 * Real.pi) := periodic_axisCircle φ q ρ
    have := linkingIntegral_comp_add (L.periodic j) hγp t₀ 0
    simpa [hd] using this.symm
  rw [hshift, ← key, hd0]
  rw [hd0] at hρell
  exact hρell

/-- The chart circles round the axis in a ball. -/
theorem exists_ball_abs_sum_linkingIntegral_eq (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3)
    {p : E3} (hp : p ∈ φ.source) (hpL : p ∈ L.carrier)
    (hL : φ '' (φ.source ∩ L.carrier) = φ.target ∩ {y : E3 | y 0 = 0 ∧ y 1 = 0}) :
    ∃ r, 0 < r ∧ ball (φ p) r ⊆ φ.target ∧ ∀ (c : E3) (a : ℝ), c 0 = 0 → c 1 = 0 → 0 < a →
      (∀ θ, c + a • axisDir θ ∈ ball (φ p) r) →
        |∑ i, linkingIntegral (L i) (axisCircle φ c a)| = 4 * Real.pi ∧
          ∀ θ, axisCircle φ c a θ ∉ L.carrier := by
  obtain ⟨j, t₀, rfl⟩ : ∃ j t, L j t = p := by simpa [Link.carrier] using hpL
  have hflat : ∀ x ∈ φ.source ∩ L.carrier, φ x 0 = 0 ∧ φ x 1 = 0 := fun x hx =>
    (hL.subset (mem_image_of_mem φ hx)).2
  set X : Set E3 := ⋃ i ∈ {i | i ≠ j}, range (L i) with hX
  have hXc : IsClosed X := (Set.toFinite _).isClosed_biUnion fun i _ =>
    ((L.periodic i).compact_of_continuous Real.two_pi_pos.ne' (L.contDiff i).continuous).isClosed
  set q := φ (L j t₀) with hq
  have hqt : q ∈ φ.target := φ.map_source hp
  have hpX : L j t₀ ∉ X := by
    simp only [hX, mem_iUnion, mem_ofPred_eq]
    rintro ⟨i, hi, s, hs⟩
    exact hi (L.injective hs).1
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds hqt)
    (φ.tendsto_symm hp (hXc.isOpen_compl.mem_nhds hpX)))
  refine ⟨r, hr, fun y hy => (hrt hy).1, fun c a hc0 hc1 ha hmem => ?_⟩
  obtain ⟨ρ, hone, hρ⟩ := ((eventually_abs_linkingIntegral_axisCircle hφ hp hflat).and
    (Ioo_mem_nhdsGT hr)).exists
  rw [← hq] at hone
  -- a circle in the ball misses the link
  have hoff : ∀ (c' : E3) (a' : ℝ), c' 0 = 0 → c' 1 = 0 → 0 < a' → ∀ θ,
      c' + a' • axisDir θ ∈ ball q r → axisCircle φ c' a' θ ∉ L.carrier := by
    intro c' a' h0 h1 ha' θ hm hmemL
    obtain ⟨e0, e1⟩ := hflat _ ⟨φ.map_target (hrt hm).1, hmemL⟩
    simp only [φ.right_inv (hrt hm).1] at e0 e1
    obtain ⟨d0, d1, -⟩ := axisDir_apply θ
    simp [h0, d0, ha'.ne'] at e0
    simp [h1, d1, ha'.ne'] at e1
    simpa [e0, e1] using Real.sin_sq_add_cos_sq θ
  have hq0 := hflat _ ⟨hp, hpL⟩
  have hsmallmem : ∀ θ, q + ρ • axisDir θ ∈ ball q r := fun θ => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_axisDir, mul_one,
      Real.norm_eq_abs, abs_of_pos hρ.1]
    exact hρ.2
  set σ := Real.smoothTransition with hσ
  set cs : ℝ → E3 := fun s => q + σ s • (c - q) with hcs
  set as : ℝ → ℝ := fun s => ρ + σ s * (a - ρ) with has
  have hmem' : ∀ s θ, cs s + as s • axisDir θ ∈ ball q r := fun s θ => by
    have := (convex_ball q r) (hsmallmem θ) (hmem θ)
      (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.smoothTransition.nonneg s)
      (sub_add_cancel 1 (σ s))
    convert this using 1
    simp only [hcs, has, hσ]
    module
  have hapos : ∀ s, 0 < as s := fun s => by
    have := (convex_Ioi (0 : ℝ)) hρ.1 ha (sub_nonneg.2 (Real.smoothTransition.le_one s))
      (Real.smoothTransition.nonneg s) (sub_add_cancel 1 (σ s))
    simp only [smul_eq_mul, mem_Ioi] at this
    simp only [has, hσ] at *
    linarith
  have hcs0 : ∀ s, cs s 0 = 0 ∧ cs s 1 = 0 := fun s => by
    simp [hcs, hc0, hc1, hq, hq0.1, hq0.2]
  have hsm : ContDiff ℝ ∞ fun u : ℝ × ℝ => axisCircle φ (cs u.1) (as u.1) u.2 := by
    refine contDiff_axisCircle hφ ?_ ?_ contDiff_snd fun u => (hrt (hmem' u.1 u.2)).1
    · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        contDiff_const)
    · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        contDiff_const)
  have hdeform : ∀ i, linkingIntegral (L i) (axisCircle φ q ρ) =
      linkingIntegral (L i) (axisCircle φ c a) := fun i => by
    have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => L i)
      (g₂ := fun s => axisCircle φ (cs s) (as s))
      (((L.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out)
      (hsm.of_le ENat.LEInfty.out) (fun _ => L.periodic i)
      (fun s => periodic_axisCircle φ _ _)
      (fun s t θ he => hoff _ _ (hcs0 s).1 (hcs0 s).2 (hapos s) θ (hmem' s θ)
        (he ▸ L.apply_mem_carrier i t)) 0 1
    simpa [hcs, has, hσ] using key
  have hothers : ∀ i ≠ j, linkingIntegral (L i) (axisCircle φ q ρ) = 0 := by
    intro i hi
    have hB : ∀ y ∈ ball q r, φ.symm y ∉ range (L i) := fun y hy hm =>
      (hrt hy).2 (mem_biUnion (x := i) hi hm)
    have hLi : ContDiff ℝ 1 (L i) := (L.contDiff i).of_le ENat.LEInfty.out
    obtain ⟨g, hg, hgΦ⟩ := AddCircle.exists_continuousOn_lift_convex (convex_ball q r)
      ⟨q, mem_ball_self hr⟩ (Φ := fun y => solidAngleAt (L i) (φ.symm y))
      ((continuousOn_solidAngleAt hLi (L.periodic i)).comp
        (φ.continuousOn_symm.mono fun y hy => (hrt hy).1) hB)
    have hmemt : ∀ θ, q + ρ • axisDir θ ∈ φ.target := fun θ => (hrt (hsmallmem θ)).1
    have hcirc : ContDiff ℝ 1 (axisCircle φ q ρ) := (contDiff_axisCircle hφ contDiff_const
      contDiff_const contDiff_id hmemt).of_le ENat.LEInfty.out
    rw [← liftIncrease_solidAngleAt hLi (L.periodic i) hcirc
      fun s θ he => hB _ (hsmallmem θ) ⟨s, he⟩]
    simp only [axisCircle]
    rw [AddCircle.liftIncrease_comp_eq (Ω := fun y => solidAngleAt (L i) (φ.symm y)) (c := 0) hg
      (fun y hy => by rw [hgΦ y hy, add_zero]) (γ := fun θ => q + ρ • axisDir θ)
      ((continuous_const.add (contDiff_axisDir.continuous.const_smul ρ)).continuousOn)
      fun θ _ => hsmallmem θ]
    simp [axisDir]
  refine ⟨?_, fun θ => hoff c a hc0 hc1 ha θ (hmem θ)⟩
  simp only [← hdeform]
  rw [Finset.sum_eq_single j (fun i _ hi => hothers i hi)
    fun h => absurd (Finset.mem_univ j) h]
  exact hone

end Knot.GordonLitherland
