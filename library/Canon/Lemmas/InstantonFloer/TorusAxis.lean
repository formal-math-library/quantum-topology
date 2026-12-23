/-
Coordinate circles of the flat three-torus: smooth embeddings of the circle, their tangent
directions, and the chart-sign orientation of the torus.
-/
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Coordinate circles of the flat three-torus

The flat torus `ℝ³ / ℤ³` is a closed connected three-manifold whose changes of coordinates are
translations.  Its circles in the coordinate directions are the simplest knots in a closed
three-manifold, and everything about them can be computed in `ℝ³`.

## Main definitions

* `InstantonFloer.TorusAxis.orientation`: the orientation of the torus by chart signs, all `1`.
* `InstantonFloer.TorusAxis.curve j a`: the closed curve `t ↦ a + (t / 2π) eⱼ` of the torus.
* `InstantonFloer.TorusAxis.circle j a`: its descent to the unit circle.

## Main results

* `InstantonFloer.TorusAxis.isSmoothEmbedding_circle`: the circle is smoothly embedded.
* `InstantonFloer.TorusAxis.range_circle`: its image is the set of points whose coordinates
  other than the `j`-th are those of `a`.
* `InstantonFloer.TorusAxis.tangent_apply_eq_zero`: a one-sided tangent vector at a point of the
  circle of a curve in the circle has all coordinates other than the `j`-th zero.
* `InstantonFloer.TorusAxis.exists_ray`: the coordinate direction `j` is such a tangent vector.
-/

namespace InstantonFloer.TorusAxis

open Set Topology Filter
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)

/-- The flat three-torus is connected. -/
theorem connectedSpace : ConnectedSpace (FlatTorus 3) :=
  inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))

/-- The orientation of the flat three-torus by chart signs: every chart has sign `1`, because
the changes of coordinates are translations. -/
def orientation : HQFT.ManifoldOrientation (𝓡 3) (FlatTorus 3) where
  sign _ := 1
  eventually_coherent x := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x] with y hy
    rw [Manifold.FlatTorus.tangentCoordChange_eq_id hy (mem_extChartAt_source y)]
    simp

/-- Every chart sign of the orientation of the torus is `1`. -/
theorem orientation_sign (q : FlatTorus 3) : orientation.sign q = 1 :=
  rfl

/-- The line `t ↦ a + (t / 2π) eⱼ` of `ℝ³`, through `a` in the coordinate direction `j`. -/
noncomputable def line (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  a + (t / (2 * π)) • EuclideanSpace.single j (1 : ℝ)

/-- The coordinate of a point of the line in the direction of the line. -/
theorem line_apply_self (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    line j a t j = a j + t / (2 * π) := by
  simp [line]

/-- The other coordinates are constant along the line. -/
theorem line_apply_of_ne (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) {i : Fin 3}
    (hi : i ≠ j) : line j a t i = a i := by
  simp [line, hi]

/-- The line is smooth. -/
theorem contDiff_line (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) : ContDiff ℝ ∞ (line j a) :=
  contDiff_const.add ((contDiff_id.div_const _).smul contDiff_const)

/-- The velocity of the line is `(1 / 2π) eⱼ`. -/
theorem hasDerivAt_line (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (line j a) ((1 / (2 * π)) • EuclideanSpace.single j (1 : ℝ)) t := by
  have h : HasDerivAt (fun s : ℝ => s / (2 * π)) (1 / (2 * π)) t := (hasDerivAt_id t).div_const _
  exact (h.smul_const (EuclideanSpace.single j (1 : ℝ))).const_add a

/-- The closed curve `t ↦ a + (t / 2π) eⱼ` of the flat torus: the circle through the image of
`a` in the coordinate direction `j`, run once while `t` runs through `[0, 2π]`. -/
noncomputable def curve (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : FlatTorus 3 :=
  Manifold.FlatTorus.proj (line j a t)

/-- The curve starts at the image of `a`. -/
theorem curve_zero (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) :
    curve j a 0 = Manifold.FlatTorus.proj a := by
  simp [curve, line]

/-- The curve is smooth. -/
theorem contMDiff_curve (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (curve j a) :=
  (Manifold.FlatTorus.contMDiff_proj ∞).comp (contDiff_line j a).contMDiff

/-- The curve has period `2π`. -/
theorem periodic_curve (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (curve j a) (2 * π) := by
  intro t
  have h : line j a (t + 2 * π) = line j a t + EuclideanSpace.single j (1 : ℝ) := by
    have hπ : (2 * π) ≠ 0 := by positivity
    simp only [line, add_div, div_self hπ, add_smul, one_smul]
    abel
  rw [curve, h, Manifold.FlatTorus.proj_add_single_one]
  rfl

/-- The velocity of the curve does not vanish. -/
theorem mfderiv_curve_ne_zero (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (curve j a) t ≠ 0 := by
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (line j a) t :=
    ((contDiff_line j a).contMDiff t).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3) (line j a t) :=
    (Manifold.FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero
  have hc : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (curve j a) t =
      (mfderiv (𝓡 3) (𝓡 3) (Manifold.FlatTorus.proj : _ → FlatTorus 3) (line j a t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (line j a) t) :=
    mfderiv_comp t hp hl
  rw [hc, Manifold.FlatTorus.mfderiv_proj, mfderiv_eq_fderiv]
  intro h0
  have h1 : fderiv ℝ (line j a) t 1 = (1 / (2 * π)) • EuclideanSpace.single j (1 : ℝ) := by
    rw [(hasDerivAt_line j a t).hasFDerivAt.fderiv]
    simp
  have h2 : fderiv ℝ (line j a) t 1 = 0 := DFunLike.congr_fun h0 (1 : ℝ)
  rw [h1] at h2
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h2
  simp [Real.pi_ne_zero] at h3

/-- The curve takes equal values only at parameters that differ by a multiple of `2π`. -/
theorem exists_of_curve_eq (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) {s t : ℝ}
    (h : curve j a s = curve j a t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h j
  rw [line_apply_self, line_apply_self] at hn
  have hπ : (2 * π) ≠ 0 := by positivity
  refine ⟨-n, ?_⟩
  push_cast
  field_simp at hn ⊢
  linarith

/-- The coordinate circle through the image of `a` in the direction `j`, as a map from the
unit circle. -/
noncomputable def circle (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) : Circle → FlatTorus 3 :=
  Manifold.circleDescent (curve j a)

/-- The coordinate circle is a smooth embedding of the unit circle in the flat torus. -/
theorem isSmoothEmbedding_circle (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (circle j a) :=
  Manifold.isSmoothEmbedding_circleDescent (by simp) (contMDiff_curve j a) (periodic_curve j a)
    (mfderiv_curve_ne_zero j a) fun _ _ h => exists_of_curve_eq j a h

/-- The points of the curve in the direction `j` are the points of the torus whose other
coordinates are those of `a`. -/
theorem range_curve (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) :
    range (curve j a) = {q : FlatTorus 3 | ∀ i, i ≠ j → q i = (a i : AddCircle (1 : ℝ))} := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩ i hi
    change ((line j a t i : ℝ) : AddCircle (1 : ℝ)) = _
    rw [line_apply_of_ne j a t hi]
  · intro h
    have hπ : (2 * π) ≠ 0 := by positivity
    refine ⟨2 * π * (Manifold.FlatTorus.lift q j - a j), ?_⟩
    have hq := Manifold.FlatTorus.proj_lift q
    funext i
    by_cases hi : i = j
    · subst hi
      change ((line i a _ i : ℝ) : AddCircle (1 : ℝ)) = q i
      rw [line_apply_self, mul_div_cancel_left₀ _ hπ, add_sub_cancel]
      exact congrFun hq i
    · change ((line j a _ i : ℝ) : AddCircle (1 : ℝ)) = q i
      rw [line_apply_of_ne j a _ hi, h i hi]

/-- The image of the coordinate circle in the direction `j` is the set of points of the torus
whose other coordinates are those of `a`. -/
theorem range_circle (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) :
    range (circle j a) = {q : FlatTorus 3 | ∀ i, i ≠ j → q i = (a i : AddCircle (1 : ℝ))} := by
  rw [circle, Manifold.range_circleDescent (periodic_curve j a), range_curve]

/-- The image of the coordinate circle in the first direction is the set of points of the torus
whose second and third coordinates are those of `a`. -/
theorem range_circle_zero (a : EuclideanSpace ℝ (Fin 3)) :
    range (circle 0 a) = {q : FlatTorus 3 | q 1 = (a 1 : AddCircle (1 : ℝ)) ∧
      q 2 = (a 2 : AddCircle (1 : ℝ))} := by
  rw [range_circle]
  ext q
  simp [Fin.forall_fin_succ]

/-- The image of the coordinate circle in the second direction is the set of points of the
torus whose first and third coordinates are those of `a`. -/
theorem range_circle_one (a : EuclideanSpace ℝ (Fin 3)) :
    range (circle 1 a) = {q : FlatTorus 3 | q 0 = (a 0 : AddCircle (1 : ℝ)) ∧
      q 2 = (a 2 : AddCircle (1 : ℝ))} := by
  rw [range_circle]
  ext q
  simp [Fin.forall_fin_succ]

/-- The image of `a` lies on every coordinate circle through it. -/
theorem proj_mem_range_circle (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) :
    Manifold.FlatTorus.proj a ∈ range (circle j a) := by
  rw [range_circle]
  exact fun _ _ => rfl

/-- One-sided tangent vectors of a coordinate circle point in its coordinate direction: if a
curve `γ` of the torus stays in the circle through the image of `a` in the direction `j` for
all times `t ≥ 0` and has the one-sided derivative `w` at time `0`, then every coordinate of
`w` other than the `j`-th vanishes. -/
theorem tangent_apply_eq_zero {j : Fin 3} {a : EuclideanSpace ℝ (Fin 3)} {γ : ℝ → FlatTorus 3}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : γ '' Ici 0 ⊆ range (curve j a))
    (hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 3) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w))
    {i : Fin 3} (hi : i ≠ j) : w i = 0 := by
  obtain ⟨hc, hf⟩ := hd
  simp only [mfld_simps] at hf
  have hf' : HasFDerivWithinAt (fun t => extChartAt (𝓡 3) (γ 0) (γ t))
      ((1 : ℝ →L[ℝ] ℝ).smulRight w) (Ici 0) 0 := hf
  have hint : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), ∃ n : ℤ, a i - extChartAt (𝓡 3) (γ 0) (γ t) i = n := by
    have hsrc : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), γ t ∈ (extChartAt (𝓡 3) (γ 0)).source :=
      hc (extChartAt_source_mem_nhds (I := 𝓡 3) (γ 0))
    filter_upwards [hsrc, self_mem_nhdsWithin] with t ht ht0
    obtain ⟨s, hs⟩ := hγ ⟨t, ht0, rfl⟩
    have hp : Manifold.FlatTorus.proj (extChartAt (𝓡 3) (γ 0) (γ t)) =
        Manifold.FlatTorus.proj (line j a s) := by
      rw [Manifold.FlatTorus.proj_extChartAt _ ht, ← hs]
      rfl
    obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 hp i
    exact ⟨n, by rw [← hn, line_apply_of_ne j a s hi]⟩
  have hcont : ContinuousWithinAt (fun t => extChartAt (𝓡 3) (γ 0) (γ t) i) (Ici 0) 0 :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt
      ).comp_continuousWithinAt hf'.continuousWithinAt
  have hev : (fun t => extChartAt (𝓡 3) (γ 0) (γ t) i) =ᶠ[𝓝[Ici 0] (0 : ℝ)]
      fun _ => extChartAt (𝓡 3) (γ 0) (γ 0) i := by
    obtain ⟨m, hm⟩ := hint.self_of_nhdsWithin (mem_Ici.2 le_rfl : (0 : ℝ) ∈ Ici 0)
    have hclose : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ),
        |extChartAt (𝓡 3) (γ 0) (γ t) i - extChartAt (𝓡 3) (γ 0) (γ 0) i| < 1 :=
      hcont (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [hint, hclose] with t ht hlt
    obtain ⟨n, hn⟩ := ht
    have h1 : ((m - n : ℤ) : ℝ) =
        extChartAt (𝓡 3) (γ 0) (γ t) i - extChartAt (𝓡 3) (γ 0) (γ 0) i := by
      push_cast
      linarith
    have h2 : |((m - n : ℤ) : ℝ)| < 1 := by
      rw [h1]
      exact hlt
    have h3 : m - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    rw [h3] at h1
    simp only [Int.cast_zero] at h1
    linarith
  have hfi : HasFDerivWithinAt (fun t => extChartAt (𝓡 3) (γ 0) (γ t) i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight w)) (Ici 0) 0 :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt
      0 hf'
  have hconst : HasFDerivWithinAt (fun t => extChartAt (𝓡 3) (γ 0) (γ t) i)
      (0 : ℝ →L[ℝ] ℝ) (Ici 0) 0 :=
    (hasFDerivWithinAt_const (extChartAt (𝓡 3) (γ 0) (γ 0) i) (0 : ℝ) (Ici 0)).congr_of_eventuallyEq
      hev rfl
  have huniq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq hfi hconst
  have h := DFunLike.congr_fun huniq (1 : ℝ)
  simpa using h

/-- A curve of `ℝ³` with velocity `v` at time `0` projects to a curve of the flat torus with
velocity `v` at time `0`. -/
theorem hasMFDerivAt_proj_comp {c : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    (hc : HasDerivAt c v 0) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => (Manifold.FlatTorus.proj (c t) : FlatTorus 3)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  have hp : HasMFDerivAt (𝓡 3) (𝓡 3)
      (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3) (c 0)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
    rw [← Manifold.FlatTorus.mfderiv_proj (c 0)]
    exact ((Manifold.FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hc' : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
    hc.hasFDerivAt.hasMFDerivAt
  exact hp.comp 0 hc'

/-- The ray `t ↦ a + t eⱼ` projects to a curve of the torus that starts at the image of `a`,
stays in the coordinate circle through it in the direction `j` and has velocity `eⱼ` at time
`0`. -/
theorem exists_ray (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ γ : ℝ → FlatTorus 3, γ 0 = Manifold.FlatTorus.proj a ∧ γ '' Ici 0 ⊆ range (circle j a) ∧
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 3) γ (Ici 0) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single j (1 : ℝ))) := by
  refine ⟨fun t => Manifold.FlatTorus.proj (a + t • EuclideanSpace.single j (1 : ℝ)), by simp,
    ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    rw [circle, Manifold.range_circleDescent (periodic_curve j a)]
    refine ⟨2 * π * t, ?_⟩
    have hπ : (2 * π) ≠ 0 := by positivity
    simp only [curve, line, mul_div_cancel_left₀ _ hπ]
  · have h : HasDerivAt (fun t : ℝ => a + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add a
    exact (hasMFDerivAt_proj_comp h).hasMFDerivWithinAt

end InstantonFloer.TorusAxis
