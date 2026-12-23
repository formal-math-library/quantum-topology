/-
The bands along the crossing arcs.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.CrossingArcsLines
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.CrossingArcsOrbit
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The bands along the crossing arcs

The points near a crossing of a tube torus at which both maps have the turn `u` run under the flow
along the crossings to points of one vertical line on the wall.  So the arc of the crossing has a
band in the exterior on which both maps have the turn `u`, from a parallel of the strand to a
parallel of the axis.

## Main definitions

* `FloerLinks.GrigsbyNi.LiftedExterior.IsCrossingBand`

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.exists_band`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsCrossingBand.shift`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

/-- Small turns have real part above three quarters. -/
theorem lt_re_exp {u : ℝ} (hu : |u| < 1 / 20) :
    3 / 4 < (Circle.exp (2 * π * u) : ℂ).re := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have h1 := one_sub_sq_div_two_le_cos (x := 2 * π * u)
  have h2 : |2 * π * u| ≤ 2 / 5 := by
    rw [abs_mul, abs_of_pos two_pi_pos]
    nlinarith [mul_le_mul pi_lt_four.le hu.le (abs_nonneg u) (by norm_num : (0 : ℝ) ≤ 4)]
  nlinarith [sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2]

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n) {φ ψ : N → ℂ} {k : ℕ} {ε : ℤ}

/-- A band in the exterior on which both maps have the turn `u`, from the line of the tube `i`
through `q` to the vertical line of the wall over `z₁`. -/
structure IsCrossingBand (φ ψ : N → ℂ) (k : ℕ) (i : Fin n) (q : ℝ × ℂ) (η : ℝ) (z₁ : ℂ) (t₁ : ℝ)
    (B : ℝ → ℝ → ℂ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ => B p.1 p.2
  norm_eq : ‖z₁‖ = X.radius
  start : ∀ u, |u| < η → B 0 u = X.tube i (q.1 + u / k, q.2)
  finish : ∀ u, |u| < η → B 1 u = (z₁, t₁ + u / k)
  mem : ∀ x ∈ Icc (0 : ℝ) 1, ∀ u, |u| < η → B x u ∈ X.liftedSide ∧
    φ (X.proj (B x u)) = (Circle.exp (2 * π * u) : ℂ) ∧
    ψ (X.proj (B x u)) = (Circle.exp (2 * π * u) : ℂ)

variable {X}

/-- A band of the crossing on a strand gives one of its raise. -/
theorem IsCrossingBand.shift {i : Fin n} {s : ℝ} {v z₁ : ℂ} {η t₁ : ℝ} {B : ℝ → ℝ → ℂ × ℝ} {j : ℤ}
    (hB : X.IsCrossingBand φ ψ k ((X.next ^ j) i) (s, v) η z₁ t₁ B) :
    X.IsCrossingBand φ ψ k i (s + j, v) η z₁ (t₁ + j) fun x u =>
      ((B x u).1, (B x u).2 + j) where
  contDiff := (contDiff_fst.comp hB.contDiff).prodMk
    ((contDiff_snd.comp hB.contDiff).add contDiff_const)
  norm_eq := hB.norm_eq
  start u hu := by
    rw [hB.start u hu]
    show _ = X.tube i (s + j + u / k, v)
    rw [add_right_comm, X.tube_add_int]
  finish u hu := by
    rw [hB.finish u hu]
    show (z₁, t₁ + u / k + j) = (z₁, t₁ + j + u / k)
    rw [add_right_comm]
  mem x hx u hu := by
    obtain ⟨h1, h2, h3⟩ := hB.mem x hx u hu
    refine ⟨⟨h1.1, fun l q hq he => ?_⟩, by rwa [X.proj_add_int], by rwa [X.proj_add_int]⟩
    obtain ⟨s', v'⟩ := q
    have h4 := X.tube_add_int j l (s' - (j : ℝ)) v'
    rw [sub_add_cancel, he, Prod.mk.injEq] at h4
    exact h1.2 _ (s' - (j : ℝ), v') hq (Prod.ext h4.1.symm (add_right_cancel h4.2).symm)

/-- The bands may be seen from either map. -/
theorem IsCrossingBand.symm {i : Fin n} {q : ℝ × ℂ} {z₁ : ℂ} {η t₁ : ℝ} {B : ℝ → ℝ → ℂ × ℝ}
    (hB : X.IsCrossingBand φ ψ k i q η z₁ t₁ B) : X.IsCrossingBand ψ φ k i q η z₁ t₁ B :=
  ⟨hB.contDiff, hB.norm_eq, hB.start, hB.finish,
    fun x hx u hu => ⟨(hB.mem x hx u hu).1, (hB.mem x hx u hu).2.2, (hB.mem x hx u hu).2.1⟩⟩

/-- A band for a pair of sign one. -/
theorem IsStraightPair.exists_band_of_one (h : X.IsStraightPair φ ψ k 1) (i : Fin n) (s₀ : ℝ)
    {v : ℂ} (hv : ‖v‖ = 1) (hP : φ (X.proj (X.tube i (s₀, v))) = 1)
    (hQ : ψ (X.proj (X.tube i (s₀, v))) = 1) :
    ∃ η > (0 : ℝ), ∃ z₁ t₁ B, X.IsCrossingBand φ ψ k i (s₀, v) η z₁ t₁ B := by
  have hn : 0 < n := i.pos
  have hk : (0 : ℝ) < k := by exact_mod_cast h.pos
  have hv2 : ∀ s : ℝ, ‖((s, v) : ℝ × ℂ).2‖ < 2 := fun _ => by show ‖v‖ < 2; linarith
  have hv0 : v ≠ 0 := fun e => by simp [e] at hv
  set p := X.tube i (s₀, v)
  have hρp : X.tubeRadius p = 1 := by rw [X.tubeRadius_tube i (hv2 _)]; exact hv
  have hp : p ∈ X.liftedSide :=
    X.mem_liftedSide_iff.2 ⟨(X.norm_tube_lt i _ (hv2 _)).le, hρp.ge⟩
  have hwin : IsWindow (1 / 40 : ℝ) := ⟨by norm_num, le_rfl⟩
  obtain ⟨G, hG⟩ := h.exists_isLevelMap hwin
  have hpK : p ∈ X.crossingPart φ ψ G (G p) := ⟨hp, hP, hQ, rfl⟩
  obtain ⟨Θ, hΘ⟩ := h.exists_crossingFlow (hG.isCompact_crossingPart h.pos
    h.isCrossing.left.contMDiff h.isCrossing.right.contMDiff (G p))
    fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩
  obtain ⟨T, hT, hr, hK, hint⟩ := hΘ.exists_orbit_wall h hG hwin hn hpK hρp
  -- the starting points
  set c : ℝ → ℂ × ℝ := fun u => X.tube i (s₀ + u / k, v)
  have hc : ContDiff ℝ ∞ c := (X.contDiff_tube i).comp
    ((contDiff_const.add (contDiff_id.div_const _)).prodMk contDiff_const)
  have hc0 : c 0 = p := by simp [c, p]
  have hcd : ∀ u, c u ∈ X.domain := fun u => X.tube_mem_domain i (hv2 _) hv0
  obtain ⟨δ₁, hδ₁, hl⟩ := h.left.exists_tube
  obtain ⟨δ₂, hδ₂, hr'⟩ := h.right.exists_tube
  obtain ⟨α, hα⟩ := hl i
  obtain ⟨β, hβ⟩ := hr' i
  have hturn : ∀ {θ : N → ℂ} {μ : ℤ} {γ : ℝ}, (∀ s : ℝ, θ (X.proj (X.tube i (s, v))) =
      (Circle.exp (2 * π * (k * s + γ)) : ℂ) * (v / (‖v‖ : ℂ)) ^ μ) →
      θ (X.proj p) = 1 → ∀ u, θ (X.proj (c u)) = (Circle.exp (2 * π * u) : ℂ) := by
    intro θ μ γ hθ h1 u
    have h2 := (hθ s₀).symm.trans h1
    show θ (X.proj (X.tube i (s₀ + u / k, v))) = _
    rw [hθ, show k * (s₀ + u / k) + γ = (k * s₀ + γ) + u by field_simp; ring, mul_add (2 * π),
      Circle.exp_add, Circle.coe_mul, mul_right_comm, h2, one_mul]
  have hv1 : |‖v‖ - 1| = 0 := by rw [hv, sub_self, abs_zero]
  have hcP := hturn (fun s => hα s v (by rw [hv1]; exact hδ₁)) hP
  have hcQ := hturn (fun s => hβ s v (by rw [hv1]; exact hδ₂)) hQ
  set F : ℝ × ℝ → ℂ × ℝ := fun z => Θ z.1 (c z.2)
  have hF : ContDiff ℝ ∞ F := hΘ.contDiff.comp (contDiff_fst.prodMk (hc.comp contDiff_snd))
  have hkeep : ∀ t u, |u| < 1 / 20 → F (t, u) ∈ X.domain ∧
      φ (X.proj (F (t, u))) = (Circle.exp (2 * π * u) : ℂ) ∧
      ψ (X.proj (F (t, u))) = (Circle.exp (2 * π * u) : ℂ) := fun t u hu => by
    obtain ⟨a, b, d⟩ := hΘ.keep (c u) (hcd u) (by rw [hcP]; exact lt_re_exp hu)
      (by rw [hcQ]; exact lt_re_exp hu) t
    exact ⟨a, b.trans (hcP u), d.trans (hcQ u)⟩
  -- where the velocity is along the crossings
  have hline : ∀ a : ℝ, HasDerivAt (fun t => F (t, 0)) (fderiv ℝ F (a, 0) (1, 0)) a := fun a => by
    have h1 : HasFDerivAt F (fderiv ℝ F (a, 0)) (a, (0 : ℝ)) :=
      (hF.differentiable (by simp) _).hasFDerivAt
    exact h1.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a (0 : ℝ)))
  have hvel : ∀ a ∈ Icc (0 : ℝ) T, ∃ μ > (0 : ℝ),
      fderiv ℝ F (a, 0) (1, 0) = μ • X.crossField φ ψ (F (a, 0)) := fun a ha => by
    obtain ⟨μ, hμ, hd⟩ := hΘ.velocity (F (a, 0)) (by simpa [F, hc0] using hK a ha)
    refine ⟨μ, hμ, (hline a).unique ?_⟩
    have h3 : HasDerivAt (fun t => Θ (t - a) (Θ a p)) (μ • X.crossField φ ψ (F (a, 0))) a := by
      have h4 : HasDerivAt (fun t => Θ t (Θ a p)) (μ • X.crossField φ ψ (F (a, 0))) (a - a) := by
        rw [sub_self]
        simpa [F, hc0] using hd
      exact h4.comp_sub_const a a
    simp only [← hΘ.add, sub_add_cancel] at h3
    simpa [F, hc0] using h3
  -- the distance from the core rises at the start
  set R₀ : ℝ × ℝ → ℝ := fun z => X.tubeRadius (F z)
  have hF00 : F (0, 0) = p := by simp [F, hc0, hΘ.zero]
  have hR₀ : ContDiffAt ℝ ∞ R₀ (0, 0) := by
    refine ContDiffAt.comp (g := X.tubeRadius) (0, 0) ?_ hF.contDiffAt
    rw [hF00]
    exact X.contDiffAt_tubeRadius i (hv2 _) hv0
  have hR₀d : 0 < fderiv ℝ R₀ (0, 0) (1, 0) := by
    obtain ⟨μ, hμ, he⟩ := hvel 0 ⟨le_rfl, hT.le⟩
    have hg : DifferentiableAt ℝ X.tubeRadius (F (0, 0)) := by
      rw [hF00]
      exact (X.contDiffAt_tubeRadius i (hv2 _) hv0).differentiableAt (by simp)
    rw [show R₀ = X.tubeRadius ∘ F from rfl, fderiv_comp _ hg
      (hF.differentiable (by simp) _), ContinuousLinearMap.comp_apply, he, hF00, map_smul,
      smul_eq_mul]
    exact mul_pos hμ (h.tubeRadius_rises i s₀ hv hP hQ)
  have hpos₀ : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), DifferentiableAt ℝ R₀ z ∧
      0 < fderiv ℝ R₀ z (1, 0) := by
    refine ((hR₀.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)).mono
      (fun z hz => hz.differentiableAt (by simp)) |>.and ?_
    exact ((hR₀.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt
      |>.eventually_const_lt hR₀d
  -- the distance from the axis rises at the end
  set R₁ : ℝ × ℝ → ℝ := fun z => ‖(F z).1‖ ^ 2
  have hR₁ : ContDiff ℝ ∞ R₁ := (contDiff_norm_sq ℝ).comp (contDiff_fst.comp hF)
  have hFT : ‖(F (T, 0)).1‖ = X.radius := by simpa [F, hc0] using hr
  have hR₁d : 0 < fderiv ℝ R₁ (T, 0) (1, 0) := by
    obtain ⟨μ, hμ, he⟩ := hvel T ⟨hT.le, le_rfl⟩
    obtain ⟨hside, hP₁, hQ₁, -⟩ := hK T ⟨hT.le, le_rfl⟩
    have hne : (F (T, 0)).1 ≠ 0 := fun e => by simp [e] at hFT; linarith [X.radius_pos]
    have hg : DifferentiableAt ℝ (fun y : ℂ × ℝ => ‖y.1‖) (F (T, 0)) :=
      ((contDiffAt_norm ℝ (n := ∞) hne).comp (F (T, 0)) contDiffAt_fst).differentiableAt (by simp)
    have h1 := (hg.hasFDerivAt.comp_hasDerivAt T (hline T)).pow 2
    have h2 : HasDerivAt (fun t => R₁ (t, 0)) (fderiv ℝ R₁ (T, 0) (1, 0)) T := by
      have h3 : HasFDerivAt R₁ (fderiv ℝ R₁ (T, 0)) (T, (0 : ℝ)) :=
        (hR₁.differentiable (by simp) _).hasFDerivAt
      exact h3.comp_hasDerivAt T ((hasDerivAt_id T).prodMk (hasDerivAt_const T (0 : ℝ)))
    have h5 := h.norm_rises hn (z := (F (T, 0)).1) (F (T, 0)).2 hFT
      (by simpa [F, hc0] using hP₁) (by simpa [F, hc0] using hQ₁)
    rw [h2.unique h1, he, map_smul, smul_eq_mul, Function.comp_apply, hFT]
    have := X.radius_pos
    push_cast
    positivity
  have hpos₁ : ∀ᶠ z in 𝓝 (T, (0 : ℝ)), 0 < fderiv ℝ R₁ z (1, 0) :=
    ((hR₁.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt
      |>.eventually_const_lt hR₁d
  -- boxes on which the two distances rise
  obtain ⟨e₀, he₀, hbox₀⟩ : ∃ e > (0 : ℝ), ∀ t u : ℝ, |t| < e → |u| < e →
      DifferentiableAt ℝ R₀ (t, u) ∧ 0 < fderiv ℝ R₀ (t, u) (1, 0) := by
    obtain ⟨e, he, hbox⟩ := Metric.eventually_nhds_iff.1 hpos₀
    refine ⟨e, he, fun t u ht hu => hbox ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
    exact ⟨ht, hu⟩
  obtain ⟨e₁, he₁, hbox₁⟩ : ∃ e > (0 : ℝ), ∀ t u : ℝ, |t - T| < e → |u| < e →
      0 < fderiv ℝ R₁ (t, u) (1, 0) := by
    obtain ⟨e, he, hbox⟩ := Metric.eventually_nhds_iff.1 hpos₁
    refine ⟨e, he, fun t u ht hu => hbox ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right]
    exact ⟨ht, hu⟩
  obtain ⟨e, he, hlt⟩ := exists_between (lt_min (lt_min he₀ he₁) hT)
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hee₀, hee₁⟩, heT⟩ := hlt
  have hderiv : ∀ {R : ℝ × ℝ → ℝ} {t u : ℝ}, DifferentiableAt ℝ R (t, u) →
      HasDerivAt (fun x => R (x, u)) (fderiv ℝ R (t, u) (1, 0)) t := fun {R t u} hR =>
    hR.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))
  have hrise₁ : ∀ u, |u| < e → StrictMonoOn (fun t => R₁ (t, u)) (Ioo (T - e) (T + e)) :=
    fun u hu => strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t _ => (hderiv (hR₁.differentiable (by simp) _)).continuousAt.continuousWithinAt)
      fun t ht => by
        rw [interior_Ioo] at ht
        rw [(hderiv (hR₁.differentiable (by simp) _)).deriv]
        exact hbox₁ t u ((abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans hee₁)
          (hu.trans hee₁)
  -- the time to the wall
  have hTR : R₁ (T, 0) = X.radius ^ 2 := by simp only [R₁, hFT]
  have hcu : ∀ a, ContinuousAt (fun u => R₁ (a, u)) 0 := fun a =>
    (hR₁.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hmem₁ : ∀ {a : ℝ}, -e < a → a < e → T + a ∈ Ioo (T - e) (T + e) := fun h1 h2 =>
    ⟨by linarith, by linarith⟩
  obtain ⟨η₁, hη₁, hη₁'⟩ := Metric.eventually_nhds_iff.1
    (((hcu (T + -(e / 2))).eventually_lt_const (u := X.radius ^ 2) (hTR ▸
      hrise₁ 0 (by simpa using he) (hmem₁ (by linarith) (by linarith))
        ⟨by linarith, by linarith⟩ (by linarith))).and
    ((hcu (T + e / 2)).eventually_const_lt (u := X.radius ^ 2) (hTR ▸
      hrise₁ 0 (by simpa using he) ⟨by linarith, by linarith⟩
        (hmem₁ (by linarith) (by linarith)) (by linarith))))
  set η₂ := min (min η₁ e) (1 / 20)
  have hη₂ : 0 < η₂ := lt_min (lt_min hη₁ he) (by norm_num)
  have hS : ∀ {u}, u ∈ Ioo (-η₂) η₂ → |u| < η₁ ∧ |u| < e ∧ |u| < 1 / 20 := fun {u} hu => by
    have h1 : |u| < η₂ := abs_lt.2 hu
    simp only [η₂, lt_min_iff] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hex : ∀ u ∈ Ioo (-η₂) η₂, ∃ t ∈ Ioo (T - e) (T + e), R₁ (t, u) = X.radius ^ 2 :=
    fun u hu => by
      obtain ⟨a, b⟩ := hη₁' (y := u) (by rw [dist_zero_right]; exact (hS hu).1)
      obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (show T + -(e / 2) ≤ T + e / 2 by linarith)
        (hR₁.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        ⟨a.le, b.le⟩
      exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ht'⟩
  choose! τ hτmem hτ using hex
  have huniq : ∀ u ∈ Ioo (-η₂) η₂, ∀ t ∈ Ioo (T - e) (T + e),
      R₁ (t, u) = X.radius ^ 2 ↔ t = τ u := fun u hu t ht =>
    ⟨fun h' => (hrise₁ u (hS hu).2.1).injOn ht (hτmem u hu) (h'.trans (hτ u hu).symm),
      fun h' => h' ▸ hτ u hu⟩
  have hτs : ContDiffOn ℝ ∞ τ (Ioo (-η₂) η₂) :=
    contDiffOn_crossing (g := fun z : ℝ × ℝ => R₁ (z.2, z.1))
      (hR₁.comp (contDiff_snd.prodMk contDiff_fst)) isOpen_Ioo hτmem huniq fun u hu => by
        show 0 < deriv (fun t => R₁ (t, u)) (τ u)
        rw [(hderiv (hR₁.differentiable (by simp) _)).deriv]
        exact hbox₁ _ u ((abs_lt.2 ⟨by linarith [(hτmem u hu).1],
          by linarith [(hτmem u hu).2]⟩).trans hee₁) ((hS hu).2.1.trans hee₁)
  have h0mem : (0 : ℝ) ∈ Ioo (-η₂) η₂ := ⟨neg_lt_zero.2 hη₂, hη₂⟩
  have hτ0 : τ 0 = T := ((huniq 0 h0mem T ⟨by linarith, by linarith⟩).1 hTR).symm
  have hτc : ContinuousAt τ 0 := hτs.continuousOn.continuousAt (Ioo_mem_nhds h0mem.1 h0mem.2)
  -- for small turns the band is in the exterior
  have hall : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, F (x * τ u, u) ∈ X.liftedSide := by
    refine (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun u x => x ∈ Icc (0 : ℝ) 1 → F (x * τ u, u) ∈ X.liftedSide) fun x hx => ?_).mono
      fun u hu x hx => hu x hx hx
    have hzc : Tendsto (fun z : ℝ × ℝ => (z.2 * τ z.1, z.1)) (𝓝 ((0 : ℝ), x))
        (𝓝 (x * T, (0 : ℝ))) := by
      have h1 : ContinuousAt (fun z : ℝ × ℝ => (z.2 * τ z.1, z.1)) ((0 : ℝ), x) :=
        (continuousAt_snd.mul (hτc.comp_of_eq continuousAt_fst rfl)).prodMk continuousAt_fst
      have h2 := h1.tendsto
      rwa [hτ0] at h2
    have hηu : ∀ᶠ z in 𝓝 ((0 : ℝ), x), z.1 ∈ Ioo (-η₂) η₂ :=
      continuous_fst.continuousAt.eventually_mem (Ioo_mem_nhds h0mem.1 h0mem.2)
    have hFc := (hF.continuous.continuousAt (x := (x * T, (0 : ℝ)))).tendsto.comp hzc
    rcases hx.1.eq_or_lt with rfl | hx0
    · -- near the tube
      have h1 : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), |z.2 * τ z.1| < e ∧
          ‖(F (z.2 * τ z.1, z.1)).1‖ < X.radius := by
        refine hzc.eventually (p := fun y : ℝ × ℝ => |y.1| < e ∧ ‖(F y).1‖ < X.radius)
          (Filter.Eventually.and ((continuous_fst.abs.continuousAt).eventually_lt_const
            (by simpa using he)) ((hF.continuous.fst.norm.continuousAt).eventually_lt_const ?_))
        show ‖(F (0 * T, 0)).1‖ < X.radius
        rw [zero_mul, hF00]
        exact X.norm_tube_lt i _ (hv2 _)
      filter_upwards [h1, hηu] with ⟨u, x⟩ ⟨ha, hb⟩ hu hxI
      refine X.mem_liftedSide_iff.2 ⟨hb.le, ?_⟩
      have hstart : R₀ (0, u) = 1 := by
        simp only [R₀, F, hΘ.zero]
        exact (X.tubeRadius_tube i (hv2 _)).trans hv
      have hnn : 0 ≤ x * τ u := mul_nonneg hxI.1 (by linarith [(hτmem u hu).1])
      have hmono : StrictMonoOn (fun t => R₀ (t, u)) (Ico 0 e) := by
        have hd : ∀ t ∈ Ico 0 e, DifferentiableAt ℝ R₀ (t, u) ∧ 0 < fderiv ℝ R₀ (t, u) (1, 0) :=
          fun t ht => hbox₀ t u (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hee₀)
            ((hS hu).2.1.trans hee₀)
        refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
          (fun t ht => (hderiv (hd t ht).1).continuousAt.continuousWithinAt) fun t ht => ?_
        rw [interior_Ico] at ht
        rw [(hderiv (hd t (Ioo_subset_Ico_self ht)).1).deriv]
        exact (hd t (Ioo_subset_Ico_self ht)).2
      have h2 := hmono.monotoneOn ⟨le_rfl, he⟩ ⟨hnn, (abs_lt.1 ha).2⟩ hnn
      exact hstart.symm.le.trans h2
    rcases hx.2.eq_or_lt with rfl | hx1
    · -- near the wall
      have h1 : ∀ᶠ z in 𝓝 ((0 : ℝ), (1 : ℝ)), |z.2 * τ z.1 - T| < e ∧
          F (z.2 * τ z.1, z.1) ∉ X.tubes 1 := by
        refine hzc.eventually (p := fun y : ℝ × ℝ => |y.1 - T| < e ∧ F y ∉ X.tubes 1)
          (Filter.Eventually.and ((continuous_fst.sub continuous_const).abs.continuousAt
            |>.eventually_lt_const (by simpa using he))
          (hF.continuous.continuousAt.eventually_mem
            ((X.isClosed_tubes 1).isOpen_compl.mem_nhds ?_)))
        intro hmem
        obtain ⟨l, q, hq, he'⟩ := mem_iUnion.1 hmem
        rw [one_mul] at he'
        have := X.norm_tube_lt l q (lt_of_le_of_lt hq one_lt_two)
        rw [he', hFT] at this
        exact lt_irrefl _ this
      filter_upwards [h1, hηu] with ⟨u, x⟩ ⟨ha, hb⟩ hu hxI
      refine ⟨?_, fun l q hq he' => hb (mem_iUnion.2 ⟨l, q, le_of_lt hq, he'⟩)⟩
      have ha' := abs_lt.1 ha
      have hτpos : 0 ≤ τ u := by linarith [(hτmem u hu).1]
      have h2 := (hrise₁ u (hS hu).2.1).monotoneOn
        (a := x * τ u) ⟨by linarith, by linarith⟩ (hτmem u hu) (mul_le_of_le_one_left hτpos hxI.2)
      simp only [hτ u hu] at h2
      exact (sq_le_sq₀ (norm_nonneg _) X.radius_pos.le).1 h2
    · -- between
      have h1 : X.liftedSide ∈ 𝓝 (F (x * T, 0)) := by
        obtain ⟨a, b⟩ := hint (x * T) ⟨mul_pos hx0 hT, by nlinarith⟩
        simpa [F, hc0] using X.liftedSide_mem_nhds a b
      exact (hFc.eventually_mem h1).mono fun z hz _ => hz
  obtain ⟨η₃, hη₃, hall⟩ := Metric.eventually_nhds_iff.1 hall
  set η := min η₂ η₃ / 2
  have hη : 0 < η := half_pos (lt_min hη₂ hη₃)
  set b : ContDiffBump (0 : ℝ) := ⟨η, 3 / 2 * η, hη, by linarith⟩
  set κ : ℝ → ℝ := fun u => b u * u
  have hκ : ∀ u, κ u ∈ Ioo (-η₂) η₂ := fun u => by
    have hη₂' : η ≤ η₂ / 2 := by simp only [η]; linarith [min_le_left η₂ η₃]
    rcases lt_or_ge (dist u 0) (3 / 2 * η) with h' | h'
    · rw [dist_zero_right, norm_eq_abs, abs_lt] at h'
      exact ⟨by nlinarith [b.nonneg (x := u), b.le_one (x := u)],
        by nlinarith [b.nonneg (x := u), b.le_one (x := u)]⟩
    · simp only [κ, b.zero_of_le_dist h', zero_mul]
      exact h0mem
  have hκid : ∀ u, |u| < η → κ u = u := fun u hu => by
    show b u * u = u
    rw [b.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, norm_eq_abs]; exact hu.le), one_mul]
  have hsmall : ∀ {u : ℝ}, |u| < η → u ∈ Ioo (-η₂) η₂ ∧ dist u 0 < η₃ := fun {u} hu => by
    have h1 : η ≤ η₂ / 2 ∧ η ≤ η₃ / 2 := by
      simp only [η]; constructor <;> linarith [min_le_left η₂ η₃, min_le_right η₂ η₃]
    rw [dist_zero_right, norm_eq_abs]
    exact ⟨abs_lt.1 (by linarith), by linarith⟩
  set B : ℝ → ℝ → ℂ × ℝ := fun x u => F (x * τ (κ u), κ u)
  have hκs : ContDiff ℝ ∞ κ := b.contDiff.mul contDiff_id
  have hBs : ContDiff ℝ ∞ fun z : ℝ × ℝ => B z.1 z.2 := hF.comp
    ((contDiff_fst.mul ((hτs.comp_contDiff hκs hκ).comp contDiff_snd)).prodMk
      (hκs.comp contDiff_snd))
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, ∀ u, |u| < η → B x u ∈ X.liftedSide ∧
      φ (X.proj (B x u)) = (Circle.exp (2 * π * u) : ℂ) ∧
      ψ (X.proj (B x u)) = (Circle.exp (2 * π * u) : ℂ) := fun x hx u hu => by
    simp only [B, hκid u hu]
    exact ⟨hall (hsmall hu).2 x hx, (hkeep _ u (hS (hsmall hu).1).2.2).2⟩
  have hnorm : ∀ u, |u| < η → ‖(B 1 u).1‖ = X.radius := fun u hu => by
    simp only [B, hκid u hu, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) X.radius_pos.le).1 (hτ u (hsmall hu).1)
  -- the end is one vertical line
  obtain ⟨e₂, he₂, α₀, hα₀⟩ := h.left.exists_wall
  obtain ⟨e₃, he₃, β₀, hβ₀⟩ := h.right.exists_wall
  have : PreconnectedSpace (Ioo (-η) η) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hI : ∀ u : Ioo (-η) η, |(u : ℝ)| < η := fun u => abs_lt.2 u.2
  have hform : ∀ u, |u| < η →
      (Circle.exp (2 * π * (k * (B 1 u).2 + α₀)) : ℂ) *
          ((B 1 u).1 / (X.radius : ℂ)) ^ (n : ℤ) = Circle.exp (2 * π * u) ∧
      (Circle.exp (2 * π * (k * (B 1 u).2 + β₀)) : ℂ) *
          ((B 1 u).1 / (X.radius : ℂ)) ^ (-(n : ℤ)) = Circle.exp (2 * π * u) := fun u hu => by
    obtain ⟨-, h1, h2⟩ := hmem 1 (right_mem_Icc.2 zero_le_one) u hu
    have h0 : |‖(B 1 u).1‖ - X.radius| = 0 := by rw [hnorm u hu, sub_self, abs_zero]
    constructor
    · rw [← h1, show X.proj (B 1 u) = X.proj ((B 1 u).1, (B 1 u).2) from rfl,
        hα₀ _ _ (by rw [h0]; exact he₂), hnorm u hu, one_mul]
    · rw [← h2, show X.proj (B 1 u) = X.proj ((B 1 u).1, (B 1 u).2) from rfl,
        hβ₀ _ _ (by rw [h0]; exact he₃), hnorm u hu, neg_one_mul]
  have hB1 : Continuous fun u => B 1 u :=
    hBs.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨j, hj⟩ := exists_int_eq_add (S := Ioo (-η) η)
    (a := fun u => 2 * k * (B 1 u).2 + α₀ + β₀) (b := fun u => 2 * (u : ℝ))
    ((((continuous_const.mul (hB1.snd.comp continuous_subtype_val)).add continuous_const).add
      continuous_const)) (continuous_const.mul continuous_subtype_val) fun u => by
      obtain ⟨h1, h2⟩ := hform u (hI u)
      have hne : ((B 1 u).1 / (X.radius : ℂ)) ≠ 0 := by
        refine div_ne_zero (fun e' => ?_) (by simpa using X.radius_pos.ne')
        have := hnorm u (hI u)
        rw [e', norm_zero] at this
        exact X.radius_pos.ne this
      have h3 := congrArg₂ (· * ·) h1 h2
      rw [show 2 * (k : ℝ) * (B 1 u).2 + α₀ + β₀ = (k * (B 1 u).2 + α₀) + (k * (B 1 u).2 + β₀) by
        ring, show 2 * (u : ℝ) = u + u by ring]
      simp only [mul_add (2 * π), Circle.exp_add, Circle.coe_mul]
      simp only [mul_mul_mul_comm _ (((B 1 u).1 / (X.radius : ℂ)) ^ (n : ℤ)), ← zpow_add₀ hne,
        add_neg_cancel, zpow_zero, mul_one, mul_add (2 * π), Circle.exp_add, Circle.coe_mul] at h3
      exact h3
  have hη0 : |(0 : ℝ)| < η := by simpa using hη
  have ht : ∀ u, |u| < η → (B 1 u).2 = (B 1 0).2 + u / k := fun u hu => by
    have h1 := hj ⟨0, neg_lt_zero.2 hη, hη⟩
    have h2 := hj ⟨u, abs_lt.1 hu⟩
    simp only at h1 h2
    field_simp
    linarith
  have hfin : {ζ : ℂ | ζ ^ n = (Circle.exp (2 * π * (-(k * (B 1 0).2) - α₀)) : ℂ)}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := Polynomial.X ^ n -
      Polynomial.C ((Circle.exp (2 * π * (-(k * (B 1 0).2) - α₀)) : ℂ)))
      (Polynomial.X_pow_sub_C_ne_zero hn _)).subset fun ζ hζ => ?_
    simpa [Polynomial.IsRoot, sub_eq_zero] using hζ
  have hroot : ∀ u ∈ Ioo (-η) η, ((B 1 u).1 / (X.radius : ℂ)) ^ n =
      (Circle.exp (2 * π * (-(k * (B 1 0).2) - α₀)) : ℂ) := fun u hu => by
    have h1 := (hform u (abs_lt.2 hu)).1
    rw [zpow_natCast, ht u (abs_lt.2 hu)] at h1
    refine mul_left_cancel₀ (a := (Circle.exp (2 * π * (k * ((B 1 0).2 + u / k) + α₀)) : ℂ))
      (Circle.coe_ne_zero _) (h1.trans ?_)
    rw [← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    field_simp
    ring
  have hz : ∀ u, |u| < η → (B 1 u).1 = (B 1 0).1 := fun u hu => by
    have h1 := isPreconnected_Ioo.constant_of_mapsTo hfin.isDiscrete
      (f := fun u => (B 1 u).1 / (X.radius : ℂ)) (hB1.fst.div_const _).continuousOn hroot
      (abs_lt.1 hu) (abs_lt.1 hη0)
    exact (div_left_inj' (by simpa using X.radius_pos.ne')).1 h1
  refine ⟨η, hη, (B 1 0).1, (B 1 0).2, B, hBs, hnorm 0 hη0, fun u hu => ?_,
    fun u hu => Prod.ext (hz u hu) (ht u hu), hmem⟩
  simp only [B, hκid u hu, zero_mul, F, hΘ.zero, c]

/-- **The band of a crossing of a tube.** -/
theorem IsStraightPair.exists_band (h : X.IsStraightPair φ ψ k ε) (i : Fin n) (s₀ : ℝ) {v : ℂ}
    (hv : ‖v‖ = 1) (hP : φ (X.proj (X.tube i (s₀, v))) = 1)
    (hQ : ψ (X.proj (X.tube i (s₀, v))) = 1) :
    ∃ η > (0 : ℝ), ∃ z₁ t₁ B, X.IsCrossingBand φ ψ k i (s₀, v) η z₁ t₁ B := by
  rcases h.sign with rfl | rfl
  · exact h.exists_band_of_one i s₀ hv hP hQ
  · have h1 := h.symm
    rw [show -(-1 : ℤ) = 1 by norm_num] at h1
    obtain ⟨η, hη, z₁, t₁, B, hB⟩ := h1.exists_band_of_one i s₀ hv hQ hP
    exact ⟨η, hη, z₁, t₁, B, hB.symm⟩

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
