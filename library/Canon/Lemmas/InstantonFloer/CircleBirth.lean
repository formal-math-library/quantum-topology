/-
The birth of a circle in `ℝ × S³`, at a time that can be moved.
-/
import Canon.Lemmas.InstantonFloer.SaddleCaps

/-!
# The birth of a circle

The surface `1 - x₀ = p(t) / 8`, `x₃ = 0` in `ℝ × S³` is empty as long as `p` is negative.  Then it
is a circle around the point `1`.  So the time has a minimum on it, and no other critical point.

## Main definitions and results

* `CircleBirth.equation p`, `CircleBirth.surface p`: the surface and its equation.
* `CircleBirth.isSurface`, `CircleBirth.isOrbifoldMetricAlong`: it is a surface, with an orbifold
  metric.
* `CircleBirth.isTimeCritical_iff`: the critical point of the time.
* `CircleBirth.isProductOutsidePieces`, `CircleBirth.isOrbifoldMetricAlong_moved`: it is a piece in a
  ball around the point `1`, which can be moved in time.
-/

open Filter Function FurtherProofs.SingularCube SaddlePair Set SingularInstanton Topology
open SingularInstanton.MovingTorus (contDiff_coord hasDerivAt_coord)
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace CircleBirth

/-- The equation of the birth: its first part depends on the time only near the point `1`. -/
def equation (p : ℝ → ℝ) (t : ℝ) (x : ℍ[ℝ]) : ℂ := ⟨1 - x.re - p t * weight x.re / 8, x.imK⟩

/-- The birth of a circle, when `p` becomes positive. -/
def surface (p : ℝ → ℝ) : Set (ℝ × ℍ[ℝ]) := {z | ‖z.2‖ = 1 ∧ equation p z.1 z.2 = 0}

/-- The round metric plus the cone form of the equation. -/
def gram (p : ℝ → ℝ) : Gram4 := fun t x => 1 + surfaceConeForm (equation p) t x

variable {p : ℝ → ℝ}

/-- The points of the surface lie near the point `1`. -/
theorem coords (hp : ∀ t, |p t| ≤ 1) {z : ℝ × ℍ[ℝ]} (hz : z ∈ surface p) :
    7 / 8 ≤ z.2.re ∧ 1 - z.2.re = p z.1 / 8 ∧ z.2.imK = 0 := by
  have h1 : 1 - z.2.re - p z.1 * weight z.2.re / 8 = 0 := congrArg Complex.re hz.2
  have h2 : 7 / 8 ≤ z.2.re := by
    have h3 : p z.1 * weight z.2.re ≤ 1 := mul_le_one₀ ((le_abs_self _).trans (hp _))
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    linarith
  rw [weight_of_ge (by linarith), mul_one] at h1
  exact ⟨h2, by linarith, congrArg Complex.im hz.2⟩

/-- The equation is smooth. -/
theorem contDiff_equation (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ fun z : ℝ × ℍ[ℝ] => equation p z.1 z.2 := by
  obtain ⟨h0, -, -, h3⟩ := contDiff_coord
  have h4 : ContDiff ℝ ∞ fun z : ℝ × ℍ[ℝ] => 1 - z.2.re - p z.1 * weight z.2.re / 8 :=
    (contDiff_const.sub (h0.comp contDiff_snd)).sub (((hp.comp contDiff_fst).mul
      (contDiff_weight.comp (h0.comp contDiff_snd))).div_const 8)
  exact Complex.equivRealProdCLM.symm.contDiff.comp (h4.prodMk (h3.comp contDiff_snd))

variable (hp : IsProfile p)
include hp

/-- The differential of the equation at a point of the surface. -/
theorem surfaceDeriv_equation {z : ℝ × ℍ[ℝ]} (hz : z ∈ surface p) (c : Fin 4 → ℝ) :
    surfaceDeriv (equation p) z c = ⟨-(ofComponents z c).2.re - deriv p z.1 * c 0 / 8,
      (ofComponents z c).2.imK⟩ := by
  have hD := ((contDiff_equation hp.1).differentiable (by simp) z).hasFDerivAt
  set v := ofComponents z c
  have h1 : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 := hD.comp_hasDerivAt_of_eq 0 h1 (by simp)
  refine (surfaceDeriv_eq_of_hasFDerivAt hD c).trans (h2.unique ?_)
  have h3 : HasDerivAt (fun s : ℝ => (z + s • v).2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add z.2
  have h4 : HasDerivAt (fun s : ℝ => (z + s • v).1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add z.1
  obtain ⟨h5, -, -, h6⟩ := hasDerivAt_coord h3
  have h7 := (hp.1.differentiable (by simp) z.1).hasDerivAt.comp_of_eq 0 h4 (by simp)
  refine (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (((h5.const_sub 1).sub (h7.div_const 8)).prodMk h6)).congr_of_eventuallyEq ?_
  have h8 : Tendsto (fun s : ℝ => (z + s • v).2.re) (𝓝 0) (𝓝 z.2.re) := by
    simpa using h5.continuousAt.tendsto
  filter_upwards [h8.eventually (lt_mem_nhds (show 3 / 4 < z.2.re by
    linarith [(coords hp.2 hz).1]))] with s hs
  simp only [comp_apply, equation, weight_of_ge hs.le, mul_one]
  rfl

omit hp in
/-- At a point of the surface other than `1` some tangent vector of the sphere changes the first
coordinate, and not the last one. -/
private theorem exists_tangent (hp : ∀ t, |p t| ≤ 1) {z : ℝ × ℍ[ℝ]} (hz : z ∈ surface p)
    (h : z.2 ≠ 1) (r : ℝ) : ∃ y : ℍ[ℝ], ⟪z.2, y⟫ = 0 ∧ y.re = r ∧ y.imK = 0 := by
  obtain ⟨h1, -, h3⟩ := coords hp hz
  have h4 : z.2.re ^ 2 + z.2.imI ^ 2 + z.2.imJ ^ 2 = 1 := by
    have h5 : z.2.re ^ 2 + z.2.imI ^ 2 + z.2.imJ ^ 2 + z.2.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hz.1, one_mul]
    simpa [h3] using h5
  have h5 : 1 - z.2.re ^ 2 ≠ 0 := fun h5 => h (Quaternion.ext _ _ (by
    change z.2.re = 1
    nlinarith) (by change z.2.imI = 0; nlinarith) (by change z.2.imJ = 0; nlinarith) h3)
  refine ⟨(r / (1 - z.2.re ^ 2)) • (1 - z.2.re • z.2), ?_, ?_, by simp [h3]⟩
  · rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hz.1,
      real_inner_comm, ← (MovingTorus.coord_eq_inner z.2).1]
    ring
  · simp
    field_simp

/-- The equation is regular. -/
theorem surjective_surfaceDeriv {z : ℝ × ℍ[ℝ]} (hz : z ∈ surface p) :
    Surjective (surfaceDeriv (equation p) z) := by
  intro d
  obtain ⟨-, h2, h3⟩ := coords hp.2 hz
  have h4 : ⟪z.2, imUnit 2⟫ = 0 := by
    rw [real_inner_comm, ← (MovingTorus.coord_eq_inner z.2).2.2.2, h3]
  have h5 : (imUnit 2).re = 0 ∧ (imUnit 2).imK = 1 := ⟨rfl, rfl⟩
  obtain ⟨v, hv, hvd, hvd'⟩ : ∃ v : ℝ × ℍ[ℝ], ⟪z.2, v.2⟫ = 0 ∧
      -v.2.re - deriv p z.1 * v.1 / 8 = d.re ∧ v.2.imK = d.im := by
    by_cases h : z.2 = 1
    · have h6 := hp.3 z.1 (by simpa [h] using h2.symm)
      refine ⟨(-(8 * d.re / deriv p z.1), d.im • imUnit 2), by simp [inner_smul_right, h4], ?_, ?_⟩
      · simp [h5]
        field_simp
      · simp [h5]
    · obtain ⟨y, hy, hy', hy''⟩ := exists_tangent hp.2 hz h (-d.re)
      exact ⟨(0, y + d.im • imUnit 2), by simp [inner_add_right, inner_smul_right, h4, hy],
        by simp [hy', h5], by simp [hy'', h5]⟩
  obtain ⟨c, hc, hc0⟩ := exists_ofComponents_eq hz.1 hv
  exact ⟨c, (surfaceDeriv_equation hp hz c).trans
    (Complex.ext (by rw [hc, hc0, hvd]) (by rw [hc, hvd']))⟩

/-- **The birth** is a surface with one equation. -/
theorem isSurfaceFunctionOn : IsSurfaceFunctionOn (surface p) univ (equation p) := by
  refine ⟨isOpen_univ, ?_, fun t x hx _ => ⟨fun h => ⟨hx, h⟩, And.right⟩, fun z hz =>
    surjective_surfaceDeriv hp hz.1⟩
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2))
      {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∈ univ} := fun p hp =>
    (contDiffAt_fst.prodMk (((contDiffAt_norm ℝ hp.1).comp p contDiffAt_snd |>.inv
      (norm_ne_zero_iff.2 hp.1)).smul contDiffAt_snd)).contDiffWithinAt
  exact (contDiff_equation hp.1).comp_contDiffOn h1

theorem isSurface : IsSurface (surface p) :=
  ⟨fun _ h => h.1, fun _ _ _ => ⟨univ, _, trivial, isSurfaceFunctionOn hp⟩⟩

/-- **The metric** is an orbifold metric along the surface. -/
theorem isOrbifoldMetricAlong : IsOrbifoldMetricAlong (surface p) (gram p) :=
  isOrbifoldMetricAlong_of_cone fun _ _ _ => ⟨univ, equation p, fun _ _ => 1, fun _ _ => 1,
    trivial, isSurfaceFunctionOn hp, fun μ ν => contDiffOn_const, contDiffOn_const,
    fun _ _ _ _ => ⟨Matrix.PosDef.one, zero_le_one, fun _ => one_pos, fun _ => by
      rw [one_smul]
      rfl⟩⟩

/-- **The critical point of the time** is the point `1` at the birth. -/
theorem isTimeCritical_iff {z : ℝ × ℍ[ℝ]} :
    IsTimeCritical (surface p) z ↔ z.2 = 1 ∧ p z.1 = 0 := by
  have key (hz : z ∈ surface p) : IsTimeCritical (surface p) z ↔ z.2 = 1 := by
    refine (and_iff_right hz).trans (((isSurfaceFunctionOn hp).forall_curve_iff trivial hz.1 hz
      fun _ h => h.1).trans ⟨fun h => ?_, fun h c hc => ?_⟩)
    · by_contra h1
      obtain ⟨y, hy, hy', hy''⟩ := exists_tangent hp.2 hz h1 (-(deriv p z.1 / 8))
      obtain ⟨c, hc, hc0⟩ := exists_ofComponents_eq (v := (1, y)) hz.1 hy
      refine one_ne_zero (hc0.symm.trans (h c ((surfaceDeriv_equation hp hz c).trans ?_)))
      rw [hc, hc0, hy', hy'']
      simp [Complex.ext_iff]
    · have h1 := inner_ofComponents z c
      rw [h, ← (MovingTorus.coord_eq_inner _).1] at h1
      have h2 : p z.1 = 0 := by simpa [h] using (coords hp.2 hz).2.1.symm
      have h3 := congrArg Complex.re ((surfaceDeriv_equation hp hz c).symm.trans hc)
      simpa [h1, hp.3 _ h2] using h3
  refine ⟨fun h => ?_, fun h => (key ?_).2 h.1⟩
  · have h1 := (key h.1).1 h
    exact ⟨h1, by simpa [h1] using (coords hp.2 h.1).2.1.symm⟩
  · exact ⟨by simp [h.1], by simp [equation, h.1, h.2, Complex.ext_iff]⟩

omit hp

/-! ### Moving the birth -/

/-- Where the equation does not depend on the time, the metric is a product. -/
theorem gram_eq_productGram {q : ℝ → ℝ} {s t : ℝ} {x : ℍ[ℝ]}
    (h : equation p t =ᶠ[𝓝 x] equation q s) (h' : ∀ᶠ r in 𝓝 t, equation p r x = equation p t x) :
    gram p t x = productGram fun k l => gram q s x k.succ l.succ := by
  have h1 : surfaceDeriv (equation p) (t, x) (Pi.single 0 1) = 0 := by
    have h2 : deriv (fun r => equation p r x) t = 0 := by
      rw [EventuallyEq.deriv_eq h', deriv_const]
    simp [surfaceDeriv, h2]
  have h3 (k : Fin 3) : surfaceDeriv (equation p) (t, x) (Pi.single k.succ 1) =
      surfaceDeriv (equation q) (s, x) (Pi.single k.succ 1) := by
    have h4 (l : Fin 3) : frameDeriv l (equation p t) x = frameDeriv l (equation q s) x := by
      refine EventuallyEq.deriv_eq ?_
      have h5 := (hasDerivAt_frameCurve x (imUnit l)).continuousAt.tendsto
      rw [frameCurve_zero] at h5
      exact h5.eventually h
    simp [surfaceDeriv, h4]
  ext μ ν
  refine Fin.cases (Fin.cases ?_ (fun l => ?_) ν) (fun k => Fin.cases ?_ (fun l => ?_) ν) μ
  · simp [gram, productGram, surfaceConeForm, h1]
  · simp [gram, productGram, surfaceConeForm, h1, Matrix.one_apply, (Fin.succ_ne_zero l).symm]
  · simp [gram, productGram, surfaceConeForm, h1]
  · simp [gram, productGram, surfaceConeForm, h3, h.self_of_nhds]

/-- Away from the point `1` the equation does not depend on the function and the time. -/
theorem eventually_equation {q : ℝ → ℝ} {x : ℍ[ℝ]} (hx : x.re < 1 / 2) (s t : ℝ) :
    equation p t =ᶠ[𝓝 x] equation q s := by
  filter_upwards [Quaternion.continuous_re.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  simp [equation, weight_of_le (le_of_lt hy)]

open InstantonFloer.CubeExample (saddleTime)

/-- **The time has a minimum** on the surface: there are no points before the birth. -/
theorem half_le {z : ℝ × ℍ[ℝ]} (hz : z ∈ surface saddleTime) : 1 / 2 ≤ z.1 := by
  by_contra! h
  have h1 := InstantonFloer.CubeExample.saddleTime_neg h
  have h2 := (coords InstantonFloer.CubeExample.abs_saddleTime_le hz).2.1
  have h3 : z.2.re ≤ ‖z.2‖ :=
    (MovingTorus.coord_eq_inner z.2).1.trans_le ((real_inner_le_norm _ _).trans (by simp))
  linarith [hz.1]

/-- On a curve through its lowest point the time grows like `s²`. -/
theorem exists_curve : ∃ γ : ℝ → ℝ × ℍ[ℝ], ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = (1 / 2, 1) ∧
    ∀ᶠ s in 𝓝 0, γ s ∈ surface saddleTime ∧ (γ s).1 = 1 / 2 + s ^ 2 := by
  refine ⟨fun s => (1 / 2 + s ^ 2, (1 - s ^ 2 / 4) • 1 + (s * √(1 / 2 - s ^ 2 / 16)) • imUnit 0),
    ?_, by simp, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => 1 / 2 - s ^ 2 / 16) 0 := by fun_prop
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun s : ℝ => 1 / 2 + s ^ 2) 0).prodMk
      ((by fun_prop : ContDiffAt ℝ ∞ (fun s : ℝ => (1 - s ^ 2 / 4) • (1 : ℍ[ℝ])) 0).add
        ((contDiffAt_id.mul (h1.sqrt (by norm_num))).smul contDiffAt_const))
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    obtain ⟨hs, hs'⟩ := abs_lt.1 (mem_ball_zero_iff.1 hs)
    have h1 : s ^ 2 < 1 / 4 := by nlinarith
    have h2 := Real.sq_sqrt (show 0 ≤ 1 / 2 - s ^ 2 / 16 by linarith)
    have h3 : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 :=
      ⟨rfl, rfl, rfl, rfl⟩
    have h4 : saddleTime (1 / 2 + s ^ 2) = 2 * s ^ 2 := by
      rw [InstantonFloer.CubeExample.saddleTime_of_sq_le (by nlinarith [sq_nonneg s])]
      ring
    set r := √(1 / 2 - s ^ 2 / 16)
    have h5 : ((1 - s ^ 2 / 4) • (1 : ℍ[ℝ]) + (s * r) • imUnit 0).re = 1 - s ^ 2 / 4 := by simp [h3]
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, sq,
        ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', h5]
      simp [h3]
      linear_combination s ^ 2 * h2
    · rw [equation, h4, h5, weight_of_ge (by linarith)]
      simp [Complex.ext_iff, h3]
      ring

variable {B : Fin 1 → Set ℍ[ℝ]} (hB : ∀ x, ‖x‖ = 1 → x ∉ B 0 → x.re < 1 / 2)
include hB

/-- The moved surface is the birth at the time `τ 0 + 1/2`. -/
theorem movedSurface_eq (τ : Fin 1 → ℝ) : movedSurface B {0} (surface saddleTime) τ =
    surface fun t => saddleTime (t - τ 0) := by
  ext ⟨t, x⟩
  refine and_congr_right fun hx => ?_
  dsimp only at hx ⊢
  by_cases h : x ∈ B 0
  · rw [movedTime, Finset.sum_singleton, indicator_of_mem h]
    rfl
  · rw [(eventually_equation (hB x hx h) _ _).self_of_nhds]

/-- **The critical point** moves with it. -/
theorem isTimeCritical_moved_iff (τ : Fin 1 → ℝ) (z : ℝ × ℍ[ℝ]) :
    IsTimeCritical (movedSurface B {0} (surface saddleTime) τ) z ↔ z = (τ 0 + 1 / 2, 1) := by
  rw [movedSurface_eq hB, isTimeCritical_iff (isProfile_saddleTime (τ 0)), Prod.ext_iff, and_comm]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · linarith [InstantonFloer.CubeExample.saddleTime_eq_zero h]
  · rw [h, add_sub_cancel_left, InstantonFloer.CubeExample.saddleTime_of_sq_le] <;> norm_num

/-- The metric moves with it. -/
private theorem movedGram_eq (τ : Fin 1 → ℝ) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    movedGram B {0} (gram saddleTime) τ t x = gram (fun t => saddleTime (t - τ 0)) t x := by
  by_cases h : x ∈ B 0
  · rw [movedGram, movedTime, Finset.sum_singleton, indicator_of_mem h]
    have h1 : deriv (fun s => equation (fun t => saddleTime (t - τ 0)) s x) t =
        deriv (fun s => equation saddleTime s x) (t - τ 0) :=
      deriv_comp_sub_const (f := fun s => equation saddleTime s x) ..
    simp only [gram, surfaceConeForm, surfaceDeriv, h1]
    rfl
  · have h1 := hB x hx h
    exact (gram_eq_productGram (q := saddleTime) (s := 0) (eventually_equation h1 _ _)
      (.of_forall fun _ => (eventually_equation h1 _ _).self_of_nhds)).trans
        (gram_eq_productGram (eventually_equation h1 _ _)
          (.of_forall fun _ => (eventually_equation h1 _ _).self_of_nhds)).symm

/-- **The moved metric** is an orbifold metric along the moved surface. -/
theorem isOrbifoldMetricAlong_moved (τ : Fin 1 → ℝ) :
    IsOrbifoldMetricAlong (movedSurface B {0} (surface saddleTime) τ)
      (movedGram B {0} (gram saddleTime) τ) := by
  rw [movedSurface_eq hB]
  obtain ⟨h1, h2⟩ := isOrbifoldMetricAlong (isProfile_saddleTime (τ 0))
  refine ⟨fun t x hx hS => movedGram_eq hB τ t hx ▸ h1 t x hx hS, fun t x hx => ?_⟩
  obtain ⟨U, ζ, Q, hU, hζ, hQ, h3, h4, h5⟩ := h2 t x hx
  exact ⟨U, ζ, Q, hU, hζ, hQ, h3, fun t x w hw => movedGram_eq hB τ t hw.1 ▸ h4 t x w hw, h5⟩

/-- **Outside the piece** the surface and its metric are products. -/
theorem isProductOutsidePieces :
    IsProductOutsidePieces B {0} (surface saddleTime) (gram saddleTime) := by
  let g (s : ℝ) : Gram := fun x k l => gram saddleTime s x k.succ l.succ
  have key {s t : ℝ} {x : ℍ[ℝ]} (h : equation saddleTime t =ᶠ[𝓝 x] equation saddleTime s)
      (h' : ∀ᶠ r in 𝓝 t, equation saddleTime r x = equation saddleTime t x) :
      ((t, x) ∈ surface saddleTime ↔ (s, x) ∈ surface saddleTime) ∧
        ((t, x) ∉ surface saddleTime → gram saddleTime t x = productGram (g s x)) :=
    ⟨and_congr_right fun _ => by rw [h.self_of_nhds], fun _ => gram_eq_productGram h h'⟩
  have key' {s t c : ℝ} {x : ℍ[ℝ]} (hs : saddleTime s = c) (ht : ∀ᶠ r in 𝓝 t, saddleTime r = c) :=
    key (s := s) (t := t) (x := x) (.of_forall fun y => by
      rw [equation, equation, ht.self_of_nhds, hs]) (ht.mono fun r hr => by
        rw [equation, equation, ht.self_of_nhds, hr])
  refine ⟨g 0, g 1, fun t x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases h with h | h
    · refine key' (InstantonFloer.CubeExample.saddleTime_of_le (by norm_num)) ?_
      filter_upwards [gt_mem_nhds (show t < 1 / 8 by linarith)] with r hr
      exact InstantonFloer.CubeExample.saddleTime_of_le hr.le
    · have h1 := hB x hx (h 0 (Finset.mem_singleton_self 0))
      exact key (eventually_equation h1 _ _)
        (.of_forall fun _ => (eventually_equation h1 _ _).self_of_nhds)
  · refine key' (InstantonFloer.CubeExample.saddleTime_of_ge (by norm_num)) ?_
    filter_upwards [lt_mem_nhds (show 7 / 8 < t by linarith)] with r hr
    exact InstantonFloer.CubeExample.saddleTime_of_ge hr.le

end CircleBirth
