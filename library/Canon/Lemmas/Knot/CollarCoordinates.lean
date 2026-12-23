/-
Collar coordinates of a surface of `ℝ³` along its boundary knot.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Knot.TubeCoordinates
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.EdgeFunction
import Canon.Lemmas.Manifold.StripCoordinates

/-!
# Collar coordinates along the boundary knot of a surface in `ℝ³`

Let `F` be a subset of `ℝ³` that is, near every point of a knot `K`, a smooth surface with
boundary curve `K`.  Then a neighbourhood of `K` in `F` is a collar `[0, ε) × S¹`.  The collar is
described in the ambient space, by a map `β` of a strip of the plane which is periodic in the
second variable, so that no manifold structure on `F` is needed.

The first coordinate is an edge function `h` (`Manifold.exists_edgeFunction`): smooth,
nonnegative on `F`, zero on `K` and growing into the surface.  The second coordinate is the
circle parameter of a tube around the knot.  In an edge chart the pair has invertible derivative
at the points of the edge, so by the inverse function theorem it is a coordinate system of the
surface near each point of the knot (`Manifold.IsEdgeChart.exists_localCollar`); the local
coordinate systems fit together to a strip (`Manifold.exists_stripCoordinates`).

## Main definitions and results

* `Manifold.planeIncl`: the plane `y₀ = 0` of `ℝ³`.
* `Manifold.IsEdgeChart.exists_localCollar`: the local collar in an edge chart.
* `Knot.Tube.angleCoordE`: the circle coordinate of a tube, as a function on `ℝ³`.
* `Knot.Tube.exists_longitude`: the circle parameter of a tube is locally a smooth real
  function.
* `Knot.exists_collarCoordinates`: the collar coordinates along the knot.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

/-- The plane `y₀ = 0` of `ℝ³`, as a linear map of `ℝ × ℝ`: `(y₁, y₂) ↦ (0, y₁, y₂)`. -/
def planeIncl : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The value of the inclusion of the plane `y₀ = 0` at a point. -/
theorem planeIncl_apply (y : ℝ × ℝ) :
    planeIncl y = y.1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      y.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl

/-- The coordinate `0` of a point of the plane `y₀ = 0` vanishes. -/
@[simp] theorem planeIncl_apply_zero (y : ℝ × ℝ) : planeIncl y 0 = 0 := by
  simp [planeIncl_apply]

/-- The coordinate `1` of the point `(0, y₁, y₂)` is `y₁`. -/
@[simp] theorem planeIncl_apply_one (y : ℝ × ℝ) : planeIncl y 1 = y.1 := by
  simp [planeIncl_apply]

/-- The coordinate `2` of the point `(0, y₁, y₂)` is `y₂`. -/
@[simp] theorem planeIncl_apply_two (y : ℝ × ℝ) : planeIncl y 2 = y.2 := by
  simp [planeIncl_apply]

/-- A point of `ℝ³` with vanishing coordinate `0` is the image of its last two coordinates. -/
theorem planeIncl_eq {z : EuclideanSpace ℝ (Fin 3)} (hz : z 0 = 0) :
    planeIncl (z 1, z 2) = z := by
  ext i
  fin_cases i <;> simp [hz]

/-- **The local collar in an edge chart.**  Let `φ` be an edge chart of the pair `(F, C)` in
`ℝ³` at the point `p` of `C`.  Let `h` be a smooth function that vanishes on `C` and grows at a
positive rate in the inward direction of the chart at `p`, and `lam` a function, smooth near
`p`, with nonzero derivative in the direction of the edge at `p`.  Then `(h, lam)` are
coordinates of the surface `F` near `p`, the surface being the part `h ≥ 0`: there are an open
neighbourhood `W ⊆ V` of `p`, an open set `O` of the plane and a smooth map `β` on `O` with
values in `W`, such that `h (β q) = q.1` and `lam (β q) = q.2`, the point `β q` lies in `F` when
`0 ≤ q.1`, and every point `x` of `F ∩ W` is `β (h x, lam x)`. -/
theorem IsEdgeChart.exists_localCollar {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : IsEdgeChart F C φ) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (hpC : p ∈ C)
    {h lam : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ ∞ h) (hC0 : ∀ x ∈ C, h x = 0)
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) (hpV : p ∈ V)
    (hlam : ContDiffOn ℝ ∞ lam V)
    (hd1 : 0 < fderiv ℝ (h ∘ φ.symm) (φ p) (EuclideanSpace.single 1 1))
    (hd2 : fderiv ℝ (lam ∘ φ.symm) (φ p) (EuclideanSpace.single 2 1) ≠ 0) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 3))) (O : Set (ℝ × ℝ))
      (β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧ IsOpen O ∧ ContDiffOn ℝ ∞ β O ∧
      (∀ q ∈ O, β q ∈ W ∧ h (β q) = q.1 ∧ lam (β q) = q.2 ∧ (0 ≤ q.1 → β q ∈ F)) ∧
      ∀ x ∈ F ∩ W, (h x, lam x) ∈ O ∧ β (h x, lam x) = x := by
  have hp0 : (φ p) 0 = 0 := (hφ.apply_of_mem_edge hp hpC).1
  have hp1 : (φ p) 1 = 0 := (hφ.apply_of_mem_edge hp hpC).2
  have hyt : φ p ∈ φ.target := φ.map_source hp
  -- the inverse of the chart is smooth on the range
  have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ.1)
  -- the domain of the chart expression, in the plane
  set a : ℝ × ℝ := ((φ p) 1, (φ p) 2) with ha
  have hιa : planeIncl a = φ p := planeIncl_eq hp0
  set T₀ : Set (EuclideanSpace ℝ (Fin 3)) := φ.target ∩ φ.symm ⁻¹' V with hT₀
  have hT₀o : IsOpen T₀ := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hV
  set D : Set (ℝ × ℝ) := planeIncl ⁻¹' T₀ with hD
  have hDo : IsOpen D := hT₀o.preimage planeIncl.continuous
  have haD : a ∈ D := by
    show planeIncl a ∈ T₀
    rw [hιa]
    exact ⟨hyt, by simpa [φ.left_inv hp] using hpV⟩
  -- the two coordinate functions in the chart
  have hHs : ContDiffOn ℝ ∞ (h ∘ φ.symm) T₀ :=
    hh.comp_contDiffOn (hsymm.mono inter_subset_left)
  have hLs : ContDiffOn ℝ ∞ (lam ∘ φ.symm) T₀ :=
    hlam.comp (hsymm.mono inter_subset_left) (fun y hy => hy.2)
  set Ψ : ℝ × ℝ → ℝ × ℝ :=
    fun y => (h (φ.symm (planeIncl y)), lam (φ.symm (planeIncl y))) with hΨ
  have hΨ1 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => h (φ.symm (planeIncl y))) D :=
    hHs.comp planeIncl.contDiff.contDiffOn (fun y hy => hy)
  have hΨ2 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => lam (φ.symm (planeIncl y))) D :=
    hLs.comp planeIncl.contDiff.contDiffOn (fun y hy => hy)
  have hΨs : ContDiffOn ℝ ∞ Ψ D := hΨ1.prodMk hΨ2
  -- the derivative of the chart expression at the edge point
  have hpT₀ : φ p ∈ T₀ := ⟨hyt, by simpa [φ.left_inv hp] using hpV⟩
  have hHd : DifferentiableAt ℝ (h ∘ φ.symm) (φ p) :=
    (hHs.contDiffAt (hT₀o.mem_nhds hpT₀)).differentiableAt (by simp)
  have hLd : DifferentiableAt ℝ (lam ∘ φ.symm) (φ p) :=
    (hLs.contDiffAt (hT₀o.mem_nhds hpT₀)).differentiableAt (by simp)
  set dH := fderiv ℝ (h ∘ φ.symm) (φ p) with hdH
  set dL := fderiv ℝ (lam ∘ φ.symm) (φ p) with hdL
  have hΨ1d : HasFDerivAt (fun y : ℝ × ℝ => h (φ.symm (planeIncl y))) (dH.comp planeIncl) a := by
    have h1 : HasFDerivAt (h ∘ φ.symm) dH (planeIncl a) := by
      rw [hιa]
      exact hHd.hasFDerivAt
    exact h1.comp a planeIncl.hasFDerivAt
  have hΨ2d : HasFDerivAt (fun y : ℝ × ℝ => lam (φ.symm (planeIncl y))) (dL.comp planeIncl)
      a := by
    have h1 : HasFDerivAt (lam ∘ φ.symm) dL (planeIncl a) := by
      rw [hιa]
      exact hLd.hasFDerivAt
    exact h1.comp a planeIncl.hasFDerivAt
  have hΨd : HasFDerivAt Ψ ((dH.comp planeIncl).prod (dL.comp planeIncl)) a :=
    hΨ1d.prodMk hΨ2d
  -- `h` vanishes along the edge, so its derivative along the edge vanishes
  have hdH2 : dH (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    have hline : HasDerivAt (fun t : ℝ => φ p + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (φ p)
    have hH' : HasFDerivAt (h ∘ φ.symm) dH
        (φ p + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
      simpa using hHd.hasFDerivAt
    have hcomp := hH'.comp_hasDerivAt (0 : ℝ) hline
    have hzero : ((h ∘ φ.symm) ∘ fun t : ℝ => φ p + t • EuclideanSpace.single (2 : Fin 3)
        (1 : ℝ)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      have hmem : ∀ᶠ t : ℝ in 𝓝 0,
          φ p + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ φ.target :=
        hline.continuousAt (φ.open_target.mem_nhds (by simpa using hyt))
      filter_upwards [hmem] with t ht
      exact hC0 _ (hφ.symm_mem_edge ht (by simp [hp0]) (by simp [hp1]))
    exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (dH.comp planeIncl).prod (dL.comp planeIncl) with hA
  have hA1 : ∀ v : ℝ × ℝ, (A v).1 = v.1 * dH (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
    intro v
    simp [hA, planeIncl_apply, hdH2]
  have hA2 : ∀ v : ℝ × ℝ, (A v).2 = v.1 * dL (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      v.2 * dL (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    intro v
    simp [hA, planeIncl_apply]
  have hAinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 := hA1 v
    have h2 := hA2 v
    rw [hv] at h1 h2
    have hv1 : v.1 = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h hd1.ne'
    have hv2 : v.2 = 0 := by
      rw [hv1] at h2
      simp only [Prod.snd_zero, zero_mul, zero_add] at h2
      rcases mul_eq_zero.1 h2.symm with h | h
      · exact h
      · exact absurd h hd2
    exact Prod.ext hv1 hv2
  let Ae : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofInjectiveEndo (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hAinj).toContinuousLinearEquiv
  have hAe : (Ae : ℝ × ℝ →L[ℝ] ℝ × ℝ) = A := ContinuousLinearMap.ext fun v => rfl
  obtain ⟨Γ, haΓ, hΓD, hΓΨ, -, hΓsymm⟩ := exists_openPartialHomeomorph_contDiffOn hDo haD hΨs
    (A := Ae) (by rw [hAe]; exact hΨd)
  -- a ball around the edge point on which the inward derivative of `h` stays positive
  set P : ℝ × ℝ → ℝ :=
    fun y => fderiv ℝ (fun y : ℝ × ℝ => h (φ.symm (planeIncl y))) y ((1 : ℝ), (0 : ℝ)) with hP
  have hPc : ContinuousOn P D :=
    (hΨ1.continuousOn_fderiv_of_isOpen hDo (by simp)).clm_apply continuousOn_const
  have hPa : 0 < P a := by
    have h1 : P a = dH (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
      show fderiv ℝ (fun y : ℝ × ℝ => h (φ.symm (planeIncl y))) a ((1 : ℝ), (0 : ℝ)) = _
      rw [hΨ1d.fderiv]
      simp [planeIncl_apply]
    rw [h1]
    exact hd1
  have hnhds : Γ.source ∩ (D ∩ P ⁻¹' Ioi 0) ∈ 𝓝 a :=
    Filter.inter_mem (Γ.open_source.mem_nhds haΓ)
      ((hPc.isOpen_inter_preimage hDo isOpen_Ioi).mem_nhds ⟨haD, hPa⟩)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  set B : Set (ℝ × ℝ) := Metric.ball a r with hB
  have hBs : B ⊆ Γ.source := fun y hy => (hball hy).1
  have hBD : B ⊆ D := fun y hy => (hball hy).2.1
  -- on the ball, `h` is negative where the inward coordinate is
  have hsign : ∀ y ∈ B, 0 ≤ h (φ.symm (planeIncl y)) → 0 ≤ y.1 := by
    intro y hy hnn
    by_contra hneg
    push Not at hneg
    have hseg : ∀ t ∈ Icc y.1 0, (t, y.2) ∈ B := by
      intro t ht
      have ha1 : a.1 = 0 := hp1
      rw [hB, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hy ⊢
      refine ⟨?_, hy.2⟩
      have h1 := hy.1
      rw [Real.dist_eq, ha1, sub_zero, abs_of_neg hneg] at h1
      show dist t a.1 < r
      rw [Real.dist_eq, ha1, sub_zero, abs_of_nonpos ht.2]
      linarith [ht.1]
    set k : ℝ → ℝ := fun t => h (φ.symm (planeIncl (t, y.2))) with hk
    have hkd : ∀ t ∈ Icc y.1 0, HasDerivAt k (P (t, y.2)) t := by
      intro t ht
      have hmem : (t, y.2) ∈ D := hBD (hseg t ht)
      have h1 : HasFDerivAt (fun y : ℝ × ℝ => h (φ.symm (planeIncl y)))
          (fderiv ℝ (fun y : ℝ × ℝ => h (φ.symm (planeIncl y))) (t, y.2)) (t, y.2) :=
        ((hΨ1.contDiffAt (hDo.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => (t, y.2)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y.2)
      exact h1.comp_hasDerivAt t h2
    have hmono : StrictMonoOn k (Icc y.1 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t ht => (hkd t ht).continuousAt.continuousWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Icc y.1 0 := ⟨ht.1.le, ht.2.le⟩
      rw [(hkd t ht').deriv]
      exact (hball (hseg t ht')).2.2
    have hk0 : k 0 = 0 := by
      have hmem : (0, y.2) ∈ D := hBD (hseg 0 ⟨hneg.le, le_rfl⟩)
      exact hC0 _ (hφ.symm_mem_edge hmem.1 (by simp) (by simp))
    have hlt := hmono ⟨le_rfl, hneg.le⟩ ⟨hneg.le, le_rfl⟩ hneg
    rw [hk0] at hlt
    exact absurd hnn (not_le.2 hlt)
  -- the collar
  set π : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun z => (z 1, z 2) with hπ
  have hπc : Continuous π :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.prodMk
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hπι : ∀ y : ℝ × ℝ, π (planeIncl y) = y := fun y => by simp [hπ]
  refine ⟨φ.source ∩ (π ∘ φ) ⁻¹' B ∩ V, Γ '' B, fun q => φ.symm (planeIncl (Γ.symm q)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hπc.comp_continuousOn φ.continuousOn).isOpen_inter_preimage φ.open_source
      Metric.isOpen_ball).inter hV
  · exact ⟨⟨hp, Metric.mem_ball_self hr⟩, hpV⟩
  · exact fun x hx => hx.2
  · exact Γ.isOpen_image_of_subset_source Metric.isOpen_ball hBs
  · have h1 : ContDiffOn ℝ ∞ (fun q => planeIncl (Γ.symm q)) (Γ '' B) := by
      refine planeIncl.contDiff.comp_contDiffOn (hΓsymm.mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact Γ.map_source (hBs hy)
    refine hsymm.comp h1 ?_
    rintro _ ⟨y, hy, rfl⟩
    show planeIncl (Γ.symm (Γ y)) ∈ φ.target
    rw [Γ.left_inv (hBs hy)]
    exact (hBD hy).1
  · rintro _ ⟨y, hy, rfl⟩
    have hyD : planeIncl y ∈ T₀ := hBD hy
    have hΓy : Γ y = (h (φ.symm (planeIncl y)), lam (φ.symm (planeIncl y))) := hΓΨ y
    simp only [Γ.left_inv (hBs hy)]
    refine ⟨⟨⟨φ.map_target hyD.1, ?_⟩, hyD.2⟩, ?_, ?_, ?_⟩
    · show π (φ (φ.symm (planeIncl y))) ∈ B
      rw [φ.right_inv hyD.1, hπι]
      exact hy
    · rw [hΓy]
    · rw [hΓy]
    · intro hnn
      rw [hΓy] at hnn
      exact hφ.symm_mem hyD.1 (by simp) (by simpa using hsign y hy hnn)
  · rintro x ⟨hxF, ⟨hxs, hxB'⟩, hxV⟩
    have hxB : π (φ x) ∈ B := hxB'
    have hx0 := (hφ.apply_of_mem hxs hxF).1
    have hιx : planeIncl (π (φ x)) = φ x := planeIncl_eq hx0
    have hΓx : Γ (π (φ x)) = (h x, lam x) := by
      rw [hΓΨ]
      simp only [hΨ, hιx, φ.left_inv hxs]
    refine ⟨⟨π (φ x), hxB, hΓx⟩, ?_⟩
    show φ.symm (planeIncl (Γ.symm (h x, lam x))) = x
    rw [← hΓx, Γ.left_inv (hBs hxB), hιx, φ.left_inv hxs]

end Manifold

namespace Knot

namespace Tube

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The circle coordinate of a tube in `ℝ³`, as a function on `ℝ³`: it is `e^{it}` at the point
`T i (t, w)` and `1` off the image of `T i`. -/
def angleCoordE (T : Tube L) (i : Fin n) (x : EuclideanSpace ℝ (Fin 3)) : Circle :=
  open Classical in if h : x ∈ range (T i) then T.angleCoord i ⟨x, h⟩ else 1

/-- The circle coordinate of the point `T i (t, w)` is `e^{it}`. -/
theorem angleCoordE_apply (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.angleCoordE i (T i (t, w)) = Circle.exp t := by
  have h : T i (t, w) ∈ range (T i) := mem_range_self _
  rw [angleCoordE, dif_pos h]
  exact T.angleCoord_rangeMap i (t, w)

/-- **A local longitude.**  On the image of the points of a tube whose circle parameter is less
than `1` away from `t₀`, the circle parameter is a smooth real function. -/
theorem exists_longitude (T : Tube L) (i : Fin n) (t₀ : ℝ) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin 3))) (lam : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen V ∧
      ContDiffOn ℝ ∞ lam V ∧
      (∀ (t : ℝ) (w : ℂ), |t - t₀| < 1 → T i (t, w) ∈ V ∧ lam (T i (t, w)) = t) ∧
      ∀ x ∈ V, |lam x - t₀| < 1 ∧ ∃ w : ℂ, T i (lam x, w) = x := by
  classical
  set V : Set (EuclideanSpace ℝ (Fin 3)) := T i '' (Ioo (t₀ - 1) (t₀ + 1) ×ˢ univ) with hV
  have hVo : IsOpen V := T.isOpenMap i _ (isOpen_Ioo.prod isOpen_univ)
  let lam : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    if hx : x ∈ V then (Classical.choose hx).1 else 0
  have hlam : ∀ (t : ℝ) (w : ℂ), |t - t₀| < 1 → T i (t, w) ∈ V ∧ lam (T i (t, w)) = t := by
    intro t w ht
    have ht' := abs_lt.1 ht
    have hmem : T i (t, w) ∈ V :=
      ⟨(t, w), ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, rfl⟩
    refine ⟨hmem, ?_⟩
    obtain ⟨⟨h1, -⟩, h2⟩ := Classical.choose_spec hmem
    simp only [lam, dif_pos hmem]
    obtain ⟨k, hk⟩ := (T.injective (i := i) (j := i) (s := (Classical.choose hmem).1) (t := t)
      (w := (Classical.choose hmem).2) (w' := w) h2).2.2
    refine Manifold.eq_of_sub_eq_int_mul_two_pi hk ?_
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2]
  refine ⟨V, lam, hVo, ?_, hlam, ?_⟩
  · rintro _ ⟨⟨t₁, w₁⟩, ⟨ht₁, -⟩, rfl⟩
    obtain ⟨g, hg1, hg2, hg3⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      ((T.contMDiff_self i) (t₁, w₁)) (T.mfderiv_self_bijective i (t₁, w₁))
    have hg : ContDiffAt ℝ ∞ g (T i (t₁, w₁)) := contMDiffAt_iff_contDiffAt.1 hg2
    have h1 : ContDiffAt ℝ ∞ (fun x => (g x).1) (T i (t₁, w₁)) := contDiffAt_fst.comp _ hg
    refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hopen : ∀ᶠ x in 𝓝 (T i (t₁, w₁)), (g x).1 ∈ Ioo (t₀ - 1) (t₀ + 1) := by
      have hc : ContinuousAt (fun x => (g x).1) (T i (t₁, w₁)) := h1.continuousAt
      refine hc (isOpen_Ioo.mem_nhds ?_)
      show (g (T i (t₁, w₁))).1 ∈ Ioo (t₀ - 1) (t₀ + 1)
      rw [hg1]
      exact ht₁
    filter_upwards [hg3, hopen] with x hx hx'
    have h2 := (hlam (g x).1 (g x).2 (by rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2])).2
    rw [show ((g x).1, (g x).2) = g x from rfl, hx] at h2
    exact h2
  · rintro _ ⟨⟨t₁, w₁⟩, ⟨ht₁, -⟩, rfl⟩
    have h1 : |t₁ - t₀| < 1 := by rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2]
    rw [(hlam t₁ w₁ h1).2]
    exact ⟨h1, w₁, rfl⟩

end Tube

/-- Let `φ` be an edge chart of a surface along the knot `K` of `ℝ³` and `lam` a function,
differentiable at the point `K t₀` of the chart domain, whose value at `K t` is `t` for `t` near
`t₀`.  Then the derivative of `lam`, read in the chart, in the direction of the edge does not
vanish at the image of `K t₀`. -/
theorem fderiv_comp_symm_single_two_ne_zero {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : Manifold.IsEdgeChart F K.carrier φ) {t₀ : ℝ} (hp : K 0 t₀ ∈ φ.source)
    {lam : EuclideanSpace ℝ (Fin 3) → ℝ} (hlam : DifferentiableAt ℝ lam (K 0 t₀))
    (hK : ∀ᶠ t in 𝓝 t₀, lam (K 0 t) = t) :
    fderiv ℝ (lam ∘ φ.symm) (φ (K 0 t₀)) (EuclideanSpace.single 2 1) ≠ 0 := by
  have hKs : ContDiff ℝ ∞ (K 0) := contMDiff_iff_contDiff.1 (K.contMDiff 0)
  have hKd : DifferentiableAt ℝ (K 0) t₀ := (hKs.differentiable (by simp)) t₀
  have hφd : DifferentiableAt ℝ φ (K 0 t₀) := differentiableAt_chart hφ.1 hp
  set c' : EuclideanSpace ℝ (Fin 3) := fderiv ℝ φ (K 0 t₀) (deriv (K 0) t₀) with hc'
  have hc : HasDerivAt (fun t => φ (K 0 t)) c' t₀ :=
    hφd.hasFDerivAt.comp_hasDerivAt t₀ hKd.hasDerivAt
  have hev : ∀ᶠ t in 𝓝 t₀, K 0 t ∈ φ.source :=
    hKd.continuousAt (φ.open_source.mem_nhds hp)
  have hmem : ∀ t, K 0 t ∈ K.carrier := fun t => mem_iUnion.2 ⟨0, t, rfl⟩
  have hcoord : ∀ i : Fin 3, (∀ᶠ t in 𝓝 t₀, (φ (K 0 t)) i = 0) → c' i = 0 := by
    intro i hi
    have h1 : HasDerivAt (fun t => (φ (K 0 t)) i) (c' i) t₀ :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt
        t₀ hc
    have h2 : HasDerivAt (fun t => (φ (K 0 t)) i) 0 t₀ :=
      (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq hi
    exact h1.unique h2
  have h0 : c' 0 = 0 := hcoord 0 (by
    filter_upwards [hev] with t ht using (hφ.apply_of_mem_edge ht (hmem t)).1)
  have h1 : c' 1 = 0 := hcoord 1 (by
    filter_upwards [hev] with t ht using (hφ.apply_of_mem_edge ht (hmem t)).2)
  have hcs : c' = c' 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    conv_lhs => rw [eq_sum_single_three c', h0, h1]
    simp
  have hg : DifferentiableAt ℝ (lam ∘ φ.symm) (φ (K 0 t₀)) := by
    refine DifferentiableAt.comp (φ (K 0 t₀)) ?_
      (differentiableAt_chart_symm hφ.1 (φ.map_source hp))
    rwa [φ.left_inv hp]
  have hgc : HasDerivAt (fun t => (lam ∘ φ.symm) (φ (K 0 t)))
      (fderiv ℝ (lam ∘ φ.symm) (φ (K 0 t₀)) c') t₀ :=
    HasFDerivAt.comp_hasDerivAt (l := lam ∘ φ.symm) (f := fun t => φ (K 0 t)) t₀
      hg.hasFDerivAt hc
  have hid : HasDerivAt (fun t => (lam ∘ φ.symm) (φ (K 0 t))) 1 t₀ := by
    refine (hasDerivAt_id t₀).congr_of_eventuallyEq ?_
    filter_upwards [hev, hK] with t ht1 ht2
    simp only [Function.comp_apply, φ.left_inv ht1, ht2, id]
  have hone := hgc.unique hid
  intro hzero
  rw [hcs, map_smul, hzero, smul_zero] at hone
  exact zero_ne_one hone

/-- **Collar coordinates along the knot.**  Let the set `F` be, near every point of the knot `K`
of `ℝ³`, a smooth surface with boundary curve `K`.  Then a neighbourhood of `K` in `F` is a
collar: there are `ε > 0`, an open set `U`, a map `β` that is smooth on the half-open strip
`[0, ε) × ℝ` and `2π`-periodic in the second variable, and a smooth function `h`, such that
`β (0, t) = K t`, `β` maps the strip into `F ∩ U` with `h (β (s, t)) = s`, two points of the
strip on the same level have the same image only if they differ by a period, and near every
point of `F ∩ U` a smooth real function `θ` gives the second coordinate: `β (h y, θ y) = y`. -/
theorem exists_collarCoordinates {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hedge : ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt F K.carrier p) :
    ∃ (ε : ℝ) (β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (h : EuclideanSpace ℝ (Fin 3) → ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 3))),
      0 < ε ∧ IsOpen U ∧
      ContDiffOn ℝ ∞ β (Ico 0 ε ×ˢ univ) ∧
      (∀ s t, β (s, t + 2 * Real.pi) = β (s, t)) ∧
      (∀ t, β (0, t) = K 0 t) ∧
      (∀ s t, 0 ≤ s → s < ε → β (s, t) ∈ F ∩ U ∧ h (β (s, t)) = s) ∧
      (∀ s t t', 0 ≤ s → s < ε → β (s, t) = β (s, t') → ∃ k : ℤ, t - t' = k * (2 * Real.pi)) ∧
      ContDiff ℝ ∞ h ∧
      ∀ x ∈ F ∩ U, 0 ≤ h x ∧ h x < ε ∧
        ∃ V ∈ 𝓝 x, ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ θ V ∧
          ∀ y ∈ F ∩ V, β (h y, θ y) = y := by
  classical
  have hKc : IsCompact K.carrier := K.isCompact_carrier
  have hmem : ∀ t, K 0 t ∈ K.carrier := fun t => mem_iUnion.2 ⟨0, t, rfl⟩
  have hedge' : ∀ p ∈ K.carrier, ∃ φ, Manifold.IsEdgeChart F K.carrier φ ∧ p ∈ φ.source := by
    intro p hp
    obtain ⟨φ, hφ, hpφ, h1, h2⟩ := hedge p hp
    exact ⟨φ, ⟨hφ, h1, h2⟩, hpφ⟩
  have hKF : K.carrier ⊆ F := by
    intro p hp
    obtain ⟨φ, hφ, hpφ⟩ := hedge' p hp
    exact hφ.mem_of_mem_edge hpφ hp
  obtain ⟨h, hhs, hh0, hhC, -, hhd⟩ := Manifold.exists_edgeFunction hKc hedge'
  have hh : ContDiff ℝ ∞ h := contMDiff_iff_contDiff.1 hhs
  obtain ⟨T⟩ := Tube.nonempty K
  set τ : EuclideanSpace ℝ (Fin 3) → Circle := T.angleCoordE 0 with hτ
  have hτK : ∀ t, τ (K 0 t) = Circle.exp t := by
    intro t
    rw [← T.core 0 t, hτ, T.angleCoordE_apply]
  -- local coordinates at each point of the knot
  have hloc : ∀ t₀ : ℝ, ∃ (W : Set (EuclideanSpace ℝ (Fin 3)))
      (lam : EuclideanSpace ℝ (Fin 3) → ℝ) (O : Set (ℝ × ℝ))
      (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsOpen W ∧ K 0 t₀ ∈ W ∧ lam (K 0 t₀) = t₀ ∧ ContDiffOn ℝ ∞ lam W ∧
      (∀ x ∈ W, |lam x - t₀| < 1 ∧ τ x = Circle.exp (lam x)) ∧
      IsOpen O ∧ ContDiffOn ℝ ∞ b O ∧
      (∀ q ∈ O, b q ∈ W ∧ h (b q) = q.1 ∧ lam (b q) = q.2 ∧ (0 ≤ q.1 → b q ∈ F)) ∧
      ∀ x ∈ F ∩ W, (h x, lam x) ∈ O ∧ b (h x, lam x) = x := by
    intro t₀
    obtain ⟨V, lam, hVo, hlamV, hlam1, hlam2⟩ := T.exists_longitude 0 t₀
    obtain ⟨φ, hφ, hpφ⟩ := hedge' (K 0 t₀) (hmem t₀)
    have hpV : K 0 t₀ ∈ V := by
      rw [← T.core 0 t₀]
      exact (hlam1 t₀ 0 (by simp)).1
    have hlamK : ∀ t, |t - t₀| < 1 → lam (K 0 t) = t := by
      intro t ht
      rw [← T.core 0 t]
      exact (hlam1 t 0 ht).2
    have hevK : ∀ᶠ t in 𝓝 t₀, lam (K 0 t) = t := by
      have hI : Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hI] with t ht
      exact hlamK t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
    have hlamd : DifferentiableAt ℝ lam (K 0 t₀) :=
      (hlamV.contDiffAt (hVo.mem_nhds hpV)).differentiableAt (by simp)
    obtain ⟨W, O, b, hWo, hpW, hWV, hOo, hb, hbO, hFW⟩ :=
      hφ.exists_localCollar hpφ (hmem t₀) hh hhC hVo hpV hlamV
        (hhd (K 0 t₀) (hmem t₀) φ hφ hpφ)
        (fderiv_comp_symm_single_two_ne_zero hφ hpφ hlamd hevK)
    refine ⟨W, lam, O, b, hWo, hpW, hlamK t₀ (by simp), hlamV.mono hWV, ?_, hOo, hb, hbO, hFW⟩
    intro x hx
    obtain ⟨hx1, w, hw⟩ := hlam2 x (hWV hx)
    refine ⟨hx1, ?_⟩
    have h1 : τ x = τ (T 0 (lam x, w)) := by rw [hw]
    rw [h1, hτ, T.angleCoordE_apply]
  -- the local coordinates fit together to strip coordinates
  obtain ⟨ε, β, U, hε, hUo, hβ, hβper, hβ0, hβmem, hβinj, hβloc⟩ :=
    Manifold.exists_stripCoordinates (K.contMDiff 0).continuous (K.periodic 0)
      (fun t => hKF (hmem t)) hh hh0 (fun t => hhC _ (hmem t)) hτK hloc
  exact ⟨ε, β, h, U, hε, hUo, hβ, hβper, hβ0,
    fun s t hs hsε => ⟨(hβmem s t hs hsε).1, (hβmem s t hs hsε).2.1⟩, hβinj, hh, hβloc⟩

end Knot
