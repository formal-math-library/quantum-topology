/-
Seifert surfaces that avoid unlinked curves, with a product neighbourhood.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.AvoidingLevel
import Canon.Lemmas.Knot.HalfSolvable.Slice.CurvesLift
import Canon.Lemmas.Knot.HalfSolvable.Slice.SurfacePush
import Canon.Lemmas.Knot.HalfSolvable.Slice.TubePush
import Canon.Lemmas.Knot.OrientedSpanNormal
import Canon.Lemmas.Knot.SpanType
import Canon.Lemmas.Knot.SurfaceLocal
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Seifert surfaces avoiding curves with linking number zero

Let `T` be a tube of a knot `K` of `ℝ³` whose parallel does not link `K`, and let finitely many
disjoint simple closed curves off the closed tube have linking integral `0` with `K`.  Then `K`
bounds a compact connected surface `S` with one boundary circle that misses the curves and is the
half `0 ≤ y` of the ribbon `T 0 (t, y i)` near the knot; `S` lies in an open surface `S'`, the
whole ribbon near the knot, and `S' × ℝ` embeds openly in space, as the shift of the tube near the
knot and missing the curves.

## Main results

* `Knot.Tube.exists_transverse_chart_ribbon`: charts of the ribbon.
* `Knot.Tube.exists_thickening_of_isOrientedSpan`: the collar of an extended spanning surface.
* `Knot.Tube.exists_avoidingSpan`: the surface with its product neighbourhood.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Knot

/-- The differential of an adapted chart kills the first coordinate of the tangent vectors of the
flattened surface, so a vector on which that coordinate moves is transverse. -/
theorem fderiv_chart_symm_ne_of_coord
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) {V : EuclideanSpace ℝ (Fin 3)}
    (hV : fderiv ℝ φ p V 0 ≠ 0) {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 = 0) :
    fderiv ℝ φ.symm (φ p) v ≠ V := by
  rintro rfl
  rw [fderiv_chart_comp_symm hφ hp v] at hV
  exact hV hv

namespace Tube

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A set that is, in the tube of radius `ρ`, the ribbon `re w = 0` is flattened there by a chart
to whose plane the unit direction of the disc coordinate is transverse. -/
theorem exists_transverse_chart_ribbon (T : Tube K) {ρ : ℝ} {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : ∀ (t : ℝ) (w : ℂ), ‖w‖ < ρ → (T 0 (t, w) ∈ A ↔ w.re = 0))
    (t : ℝ) {w : ℂ} (hw : ‖w‖ < ρ) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)),
      T 0 (t, w) ∈ φ.source ∧ φ '' (φ.source ∩ A) = φ.target ∩ {y | y 0 = 0} ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
        fderiv ℝ φ.symm (φ (T 0 (t, w))) v ≠ fderiv ℝ (T 0) (t, w) (0, 1) := by
  set U := T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) ρ) with hU
  have hUo : IsOpen U := T.isOpen_image_prod 0 Metric.isOpen_ball
  have hpU : T 0 (t, w) ∈ U := ⟨(t, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, rfl⟩
  have hUr : U ⊆ range (T 0) := image_subset_range _ _
  have hf : ContDiffOn ℝ ∞ (fun x => (T.discCoordE 0 x).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn ((T.contDiffOn_discCoordE 0).mono hUr)
  have hWd : DifferentiableAt ℝ (T.discCoordE 0) (T 0 (t, w)) :=
    ((T.contDiffOn_discCoordE 0).contDiffAt
      ((T.isOpen_range 0).mem_nhds (mem_range_self _))).differentiableAt (by simp)
  have hdf : fderiv ℝ (fun x => (T.discCoordE 0 x).re) (T 0 (t, w))
      (fderiv ℝ (T 0) (t, w) (0, 1)) = 1 := by
    have h : fderiv ℝ (fun x => (T.discCoordE 0 x).re) (T 0 (t, w)) =
        Complex.reCLM.comp (fderiv ℝ (T.discCoordE 0) (T 0 (t, w))) :=
      (Complex.reCLM.hasFDerivAt.comp _ hWd.hasFDerivAt).fderiv
    rw [h, ContinuousLinearMap.comp_apply, T.fderiv_discCoordE_apply]
    simp
  obtain ⟨φ, hφ, hpφ, hφU, hφ0⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero hUo hpU
    (contMDiffOn_iff_contDiffOn.2 hf) (by
      intro h
      rw [mfderiv_eq_fderiv] at h
      rw [h] at hdf
      exact zero_ne_one (α := ℝ) hdf)
  have hmem : ∀ x ∈ φ.source, (x ∈ A ↔ φ x 0 = 0) := by
    intro x hx
    obtain ⟨⟨s, z⟩, ⟨-, hz⟩, rfl⟩ := hφU hx
    rw [hA s z (mem_ball_zero_iff.1 hz), hφ0 _ hx, T.discCoordE_apply]
  refine ⟨φ, hφ, hpφ, ?_, fun v hv => fderiv_chart_symm_ne_of_coord hφ hpφ ?_ hv⟩
  · ext y
    constructor
    · rintro ⟨x, ⟨hx, hxA⟩, rfl⟩
      exact ⟨φ.map_source hx, (hmem x hx).1 hxA⟩
    · rintro ⟨hy, hy0⟩
      refine ⟨φ.symm y, ⟨φ.map_target hy, (hmem _ (φ.map_target hy)).2 ?_⟩, φ.right_inv hy⟩
      rwa [φ.right_inv hy]
  · have hφd : DifferentiableAt ℝ φ (T 0 (t, w)) := differentiableAt_chart hφ hpφ
    have h2 : fderiv ℝ (fun x => φ x 0) (T 0 (t, w)) =
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
          (fderiv ℝ φ (T 0 (t, w))) :=
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp _
        hφd.hasFDerivAt).fderiv
    have h3 : fderiv ℝ (fun x => φ x 0) (T 0 (t, w)) =
        fderiv ℝ (fun x => (T.discCoordE 0 x).re) (T 0 (t, w)) :=
      EventuallyEq.fderiv_eq (by
        filter_upwards [φ.open_source.mem_nhds hpφ] with x hx using hφ0 x hx)
    have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      L (fderiv ℝ (T 0) (t, w) (0, 1))) (h2.symm.trans h3)
    simp only [ContinuousLinearMap.comp_apply, hdf] at h4
    have h5 : fderiv ℝ φ (T 0 (t, w)) (fderiv ℝ (T 0) (t, w) (0, 1)) 0 = 1 := h4
    rw [h5]
    exact one_ne_zero

/-- The normal of a spanning surface is nowhere orthogonal to the unit direction of the disc
coordinate along the half ribbon in the surface. -/
theorem inner_fderiv_apply_zero_one_ne_zero (T : Tube K) {S : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan K S ν) {r : ℝ}
    (hrib : ∀ (t y : ℝ), 0 ≤ y → y < r → T 0 (t, (y : ℂ) * Complex.I) ∈ S)
    (t : ℝ) {y : ℝ} (hy : 0 ≤ y) (hyr : y < r) :
    inner ℝ (ν (T 0 (t, (y : ℂ) * Complex.I)))
      (fderiv ℝ (T 0) (t, (y : ℂ) * Complex.I) (0, 1)) ≠ 0 := by
  intro h0
  set p : ℝ × ℂ := (t, (y : ℂ) * Complex.I) with hp
  set D := fderiv ℝ (T 0) p with hD
  have hTd : HasFDerivAt (T 0) D p := ((T.contDiff_apply 0).differentiable (by simp) p).hasFDerivAt
  have hperp : ∀ (c : ℝ → ℝ × ℂ) (u : ℝ × ℂ), c 0 = p →
      (∀ s, 0 ≤ s → T 0 (c s) ∈ S) → HasDerivAt c u 0 → inner ℝ (ν (T 0 p)) (D u) = 0 := by
    intro c u hc hmem hcd
    have hd : HasDerivAt (fun s => T 0 (c s)) (D u) 0 := by
      have h1 : HasFDerivAt (T 0) D (c 0) := by rwa [hc]
      exact h1.comp_hasDerivAt (f := c) 0 hcd
    have h2 := h.inner_eq_zero _ _ hmem hd.hasDerivWithinAt
    rwa [hc] at h2
  have ht : inner ℝ (ν (T 0 p)) (D (1, 0)) = 0 := by
    refine hperp (fun s => (t + s, (y : ℂ) * Complex.I)) _ (by simp [hp])
      (fun s _ => hrib _ y hy hyr) ?_
    exact ((hasDerivAt_id (0 : ℝ)).const_add t).prodMk (hasDerivAt_const _ _)
  have hi : inner ℝ (ν (T 0 p)) (D (0, Complex.I)) = 0 := by
    set δ := (r - y) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have h1 := hperp (fun s => (t, ((y + δ * (s / (1 + s ^ 2)) : ℝ) : ℂ) * Complex.I))
      (0, (δ : ℂ) * Complex.I) (by simp [hp]) (fun s hs => by
        have h1 : 0 ≤ s / (1 + s ^ 2) := by positivity
        have h2 : s / (1 + s ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [sq_nonneg (s - 1)]
        exact hrib _ _ (by positivity) (by nlinarith))
      ((hasDerivAt_const _ t).prodMk
        ((((hasDerivAt_slowParam δ).const_add y).ofReal_comp).mul_const Complex.I))
    have h2 : ((0 : ℝ), (δ : ℂ) * Complex.I) = δ • ((0 : ℝ), Complex.I) := by simp
    rw [h2, map_smul, inner_smul_right] at h1
    exact (mul_eq_zero.1 h1).resolve_left hδ0.ne'
  have hall : ∀ u : ℝ × ℂ, inner ℝ (ν (T 0 p)) (D u) = 0 := by
    rintro ⟨a, w⟩
    have hu : ((a, w) : ℝ × ℂ) = a • ((1 : ℝ), (0 : ℂ)) + w.re • ((0 : ℝ), (1 : ℂ)) +
        w.im • ((0 : ℝ), Complex.I) := by
      ext1 <;> simp [Complex.re_add_im]
    rw [hu]
    simp only [map_add, map_smul, inner_add_right, inner_smul_right, ht, hi, mul_zero, zero_add,
      add_zero]
    exact mul_eq_zero_of_right _ h0
  obtain ⟨u, hu⟩ : ∃ u, D u = ν (T 0 p) := by
    have := (T.mfderiv_self_bijective 0 p).2 (ν (T 0 p))
    rwa [mfderiv_eq_fderiv] at this
  have := hall u
  rw [hu, inner_self_eq_zero] at this
  have h1 := h.norm_eq_one (T 0 p) (hrib t y hy hyr)
  rw [this, norm_zero] at h1
  exact zero_ne_one h1

/-- A spanning surface with a normal field can be given the sign of the disc direction on the half
ribbon, by a smooth field. -/
theorem exists_contDiff_field_of_isOrientedSpan (T : Tube K) {S : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan K S ν) {r : ℝ}
    (hr : 0 < r) (hrib : ∀ (t y : ℝ), 0 ≤ y → y < r → T 0 (t, (y : ℂ) * Complex.I) ∈ S) :
    ∃ N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ N ∧
      (∀ p ∈ S, inner ℝ (N p) (N p) = (1 : ℝ)) ∧
      (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ S) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (N (γ 0)) w = 0) ∧
      ∀ (t y : ℝ), 0 ≤ y → y < r → 0 < inner ℝ (N (T 0 (t, (y : ℂ) * Complex.I)))
        (fderiv ℝ (T 0) (t, (y : ℂ) * Complex.I) (0, 1)) := by
  obtain ⟨N₀, hN₀, hN₀ν⟩ := exists_contDiff_normal_of_charts h.isClosed h.isSurfaceAt
    h.isSurfaceWithEdgeAt h.continuousOn h.norm_eq_one h.inner_eq_zero
  set f : ℝ × ℝ → ℝ := fun q => inner ℝ (N₀ (T 0 (q.1, (q.2 : ℂ) * Complex.I)))
    (fderiv ℝ (T 0) (q.1, (q.2 : ℂ) * Complex.I) (0, 1)) with hf
  have hfc : Continuous f := by
    have hq : Continuous fun q : ℝ × ℝ => ((q.1, (q.2 : ℂ) * Complex.I) : ℝ × ℂ) := by fun_prop
    exact (hN₀.continuous.comp ((T.continuous 0).comp hq)).inner
      ((((T.contDiff_apply 0).continuous_fderiv (by simp)).comp hq).clm_apply continuous_const)
  set I : Set (ℝ × ℝ) := univ ×ˢ Ico 0 r with hI
  have hne : ∀ q ∈ I, f q ≠ 0 := by
    rintro ⟨t, y⟩ ⟨-, hy, hyr⟩
    rw [hf]
    simp only [hN₀ν _ (hrib t y hy hyr)]
    exact T.inner_fderiv_apply_zero_one_ne_zero h hrib t hy hyr
  have hIc : IsPreconnected I :=
    isPreconnected_univ.prod isPreconnected_Ico
  obtain ⟨ε, hε, hεf⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ q ∈ I, 0 < ε * f q := by
    have hsign : ∀ q ∈ I, 0 < f (0, 0) * f q := by
      intro q hq
      have h00 : ((0, 0) : ℝ × ℝ) ∈ I := ⟨mem_univ _, le_rfl, hr⟩
      rcases lt_or_gt_of_ne (hne _ h00) with ha | ha
      · refine mul_pos_of_neg_of_neg ha (lt_of_not_ge fun hb => ?_)
        obtain ⟨z, hz, hz0⟩ := hIc.intermediate_value h00 hq hfc.continuousOn ⟨ha.le, hb⟩
        exact hne z hz hz0
      · refine mul_pos ha (lt_of_not_ge fun hb => ?_)
        obtain ⟨z, hz, hz0⟩ := hIc.intermediate_value hq h00 hfc.continuousOn ⟨hb, ha.le⟩
        exact hne z hz hz0
    rcases lt_or_gt_of_ne (hne (0, 0) ⟨mem_univ _, le_rfl, hr⟩) with ha | ha
    · exact ⟨-1, by norm_num, fun q hq => by nlinarith [hsign q hq]⟩
    · exact ⟨1, by norm_num, fun q hq => by nlinarith [hsign q hq]⟩
  refine ⟨fun x => ε • N₀ x, hN₀.const_smul ε, fun p hp => ?_, fun γ w hγ hw => ?_,
    fun t y hy hyr => ?_⟩
  · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hN₀ν p hp,
      h.norm_eq_one p hp]
    simp only [conj_trivial, one_pow, mul_one]
    nlinarith
  · rw [inner_smul_left, hN₀ν _ (hγ 0 le_rfl), h.inner_eq_zero γ w hγ hw, mul_zero]
  · rw [inner_smul_left]
    exact hεf (t, y) ⟨mem_univ _, hy, hyr⟩

/-- **The collar of an extended spanning surface.**  A spanning surface that is a half ribbon near
the knot extends across the knot to an open surface with a product neighbourhood that is the
shift of the tube near the knot. -/
theorem exists_thickening_of_isOrientedSpan (T : Tube K) {S : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan K S ν) {r : ℝ}
    (hr : 0 < r)
    (hrib : ∀ (t : ℝ) (w : ℂ), ‖w‖ < r → (T 0 (t, w) ∈ S ↔ w.re = 0 ∧ 0 ≤ w.im))
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C) (hSC : Disjoint S C)
    (hCT : Disjoint C (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) r))) :
    ∃ (S' : Set (EuclideanSpace ℝ (Fin 3))) (ρ δ₀ : ℝ), 0 < ρ ∧ ρ ≤ r ∧ 0 < δ₀ ∧ S ⊆ S' ∧
      Disjoint S' C ∧ S' ⊆ S ∪ T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) ρ) ∧
      (∀ (t : ℝ) (w : ℂ), ‖w‖ < ρ → (T 0 (t, w) ∈ S' ↔ w.re = 0)) ∧
      (∀ p ∈ S', IsSurfaceAt S' p) ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ Ψ : ↥S' × ℝ → EuclideanSpace ℝ (Fin 3),
        Topology.IsOpenEmbedding Ψ ∧ (∀ p, Ψ (p, 0) = p) ∧
        (∀ (t : ℝ) (w : ℂ) (hw : T 0 (t, w) ∈ S') (x : ℝ), ‖w‖ < ρ →
          Ψ (⟨_, hw⟩, x) = T 0 (t, w + ((δ * (x / (1 + |x|)) : ℝ) : ℂ))) ∧
        ∀ z, Ψ z ∉ C := by
  obtain ⟨N, hN, hN1, hN0, hNpos⟩ := T.exists_contDiff_field_of_isOrientedSpan h hr
    fun t y hy hyr => (hrib t _ (by simp [abs_of_nonneg hy, hyr])).2 ⟨by simp, by simp [hy]⟩
  set ρ₀ := r / 4 with hρ₀
  set ρ := r / 8 with hρ
  set J : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun a b =>
    T 0 '' (univ ×ˢ ((fun y : ℝ => (y : ℂ) * Complex.I) '' Icc a b)) with hJ
  have hJc : ∀ a b, IsCompact (J a b) := fun a b =>
    T.isCompact_image_prod 0 (isCompact_Icc.image (by fun_prop))
  have hJmem : ∀ a b t (w : ℂ), T 0 (t, w) ∈ J a b ↔ w.re = 0 ∧ a ≤ w.im ∧ w.im ≤ b := by
    intro a b t w
    constructor
    · rintro ⟨⟨s, z⟩, ⟨-, y, hy, rfl⟩, heq⟩
      obtain ⟨-, hz, -⟩ := T.apply_eq_iff.1 heq
      rw [← hz]
      exact ⟨by simp, by simp [hy.1], by simp [hy.2]⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨(t, w), ⟨mem_univ _, w.im, ⟨h1, h2⟩,
        Complex.ext (by simp [h0]) (by simp)⟩, rfl⟩
  -- the surface with a longer ribbon
  set A : Set (EuclideanSpace ℝ (Fin 3)) :=
    S ∪ T 0 '' (univ ×ˢ {w : ℂ | w.re = 0 ∧ ‖w‖ < ρ₀}) with hA
  have hApt : ∀ (t : ℝ) (w : ℂ), ‖w‖ < r → (T 0 (t, w) ∈ A ↔
      w.re = 0 ∧ (0 ≤ w.im ∨ ‖w‖ < ρ₀)) := by
    intro t w hw
    constructor
    · rintro (hS | ⟨⟨s, z⟩, ⟨-, hz0, hz⟩, heq⟩)
      · exact ⟨((hrib t w hw).1 hS).1, Or.inl ((hrib t w hw).1 hS).2⟩
      · obtain ⟨-, hzw, -⟩ := T.apply_eq_iff.1 heq
        rw [← hzw]
        exact ⟨hz0, Or.inr hz⟩
    · rintro ⟨h0, h1 | h1⟩
      · exact Or.inl ((hrib t w hw).2 ⟨h0, h1⟩)
      · exact Or.inr ⟨(t, w), ⟨mem_univ _, h0, h1⟩, rfl⟩
  have hρ₀r : ρ₀ < r := by rw [hρ₀]; linarith
  have hAball : ∀ (t : ℝ) (w : ℂ), ‖w‖ < ρ₀ → (T 0 (t, w) ∈ A ↔ w.re = 0) := fun t w hw =>
    (hApt t w (hw.trans hρ₀r)).trans ⟨fun hh => hh.1, fun hh => ⟨hh, Or.inr hw⟩⟩
  have hnorm : ∀ w : ℂ, w.re = 0 → ‖w‖ = |w.im| := fun w hw => by
    rw [Complex.norm_def, Complex.normSq_apply, hw, zero_mul, zero_add,
      Real.sqrt_mul_self_eq_abs]
  -- charts off the small tube
  set U₀ := T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) ρ₀) with hU₀
  have hout : ∀ p ∈ A, p ∉ U₀ → p ∈ S ∧ p ∉ J (-ρ₀) 0 := by
    intro p hp hpU
    have hpS : p ∈ S := by
      rcases hp with hp | ⟨⟨s, z⟩, ⟨-, -, hz⟩, rfl⟩
      · exact hp
      · exact absurd ⟨(s, z), ⟨mem_univ _, mem_ball_zero_iff.2 hz⟩, rfl⟩ hpU
    refine ⟨hpS, ?_⟩
    rintro ⟨⟨s, z⟩, ⟨-, y, hy, rfl⟩, rfl⟩
    have hzr : ‖(y : ℂ) * Complex.I‖ < r := by
      rw [hnorm _ (by simp)]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      rw [abs_of_nonpos hy.2]
      linarith [hy.1]
    have h2 := ((hrib s _ hzr).1 hpS).2
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at h2
    obtain rfl : y = 0 := le_antisymm hy.2 h2
    exact hpU ⟨(s, ((0 : ℝ) : ℂ) * Complex.I),
      ⟨mem_univ _, by simp [hρ₀, hr]⟩, rfl⟩
  set a := r / 2 with ha'
  have ha : 0 < a := by rw [ha']; linarith
  have hloc : ∀ (p) (hp : p ∈ A),
      ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)),
        p ∈ φ.source ∧ φ '' (φ.source ∩ A) = φ.target ∩ {y | y 0 = 0} ∧
        ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
          fderiv ℝ φ.symm (φ p) v ≠ fderiv ℝ (T.ribbonPush a N) (p, 0) (0, 1) := by
    intro p hp
    by_cases hpU : p ∈ U₀
    · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hpU
      rw [mem_ball_zero_iff] at hw
      obtain ⟨φ, hφ, hpφ, hφA, hφv⟩ := T.exists_transverse_chart_ribbon hAball t hw
      refine ⟨φ, hφ, hpφ, hφA, fun v hv => ?_⟩
      rw [T.fderiv_ribbonPush_apply ha hN, T.radialCutoff_eq_one ha t
        (hw.le.trans (by rw [hρ₀, ha']; linarith)), sub_self, zero_smul, zero_add, one_smul]
      exact hφv v hv
    · obtain ⟨hpS, hpJ⟩ := hout p hp hpU
      have hpK : p ∉ K.carrier := by
        intro hK
        simp only [Link.carrier, mem_iUnion, mem_range] at hK
        obtain ⟨i, t, ht⟩ := hK
        refine hpU ⟨(t, 0), ⟨mem_univ _, Metric.mem_ball_self (by rw [hρ₀]; linarith)⟩, ?_⟩
        rw [T.core, ← ht, Subsingleton.elim i 0]
      have hAS : A ∩ (J (-ρ₀) 0)ᶜ = S ∩ (J (-ρ₀) 0)ᶜ := by
        ext x
        refine ⟨fun ⟨hx, hxJ⟩ => ⟨?_, hxJ⟩, fun ⟨hx, hxJ⟩ => ⟨Or.inl hx, hxJ⟩⟩
        rcases hx with hx | ⟨⟨s, z⟩, ⟨-, hz0, hz⟩, rfl⟩
        · exact hx
        · rcases le_total 0 z.im with hz' | hz'
          · exact (hrib s z (hz.trans hρ₀r)).2 ⟨hz0, hz'⟩
          · refine absurd ((hJmem _ _ s z).2 ⟨hz0, ?_, hz'⟩) hxJ
            have := hnorm z hz0
            rw [abs_of_nonpos hz'] at this
            linarith
      obtain ⟨φ, hφ, hpφ, hφS⟩ := h.isSurfaceAt p ⟨hpS, hpK⟩
      set φ' := φ.restr (J (-ρ₀) 0)ᶜ with hφ'
      have hJo : IsOpen (J (-ρ₀) 0)ᶜ := (hJc _ _).isClosed.isOpen_compl
      have hφ'src : φ'.source = φ.source ∩ (J (-ρ₀) 0)ᶜ := φ.restr_source' _ hJo
      refine ⟨φ', restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hφ hJo,
        hφ'src ▸ ⟨hpφ, hpJ⟩, Manifold.image_restr_eq_of_inter_eq φ hJo hAS.symm hφS, fun v hv => ?_⟩
      obtain ⟨γ, d, hd, hγS, hγ0, hγd⟩ := exists_curve_of_chart hφ hφS hpφ
        (H := {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0}) (v := v) (fun s _ => by
          show (φ p + s • v) 0 = 0
          have hp0 : φ p 0 = 0 := chart_mem_of_mem hφS hpφ hpS
          simp [hp0, hv])
      have hperp := hN0 γ _ hγS hγd
      rw [hγ0, inner_smul_right] at hperp
      have hperp' : inner ℝ (N p) (fderiv ℝ φ.symm (φ p) v) = 0 :=
        (mul_eq_zero.1 hperp).resolve_left hd.ne'
      intro heq
      have heq' : fderiv ℝ φ.symm (φ p) v = fderiv ℝ (T.ribbonPush a N) (p, 0) (0, 1) := heq
      have hpos : 0 < inner ℝ (N p) (fderiv ℝ (T.ribbonPush a N) (p, 0) (0, 1)) := by
        by_cases hpa : p ∈ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) a)
        · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hpa
          rw [mem_closedBall_zero_iff] at hw
          have hwr : ‖w‖ < r := lt_of_le_of_lt hw (by rw [ha']; linarith)
          obtain ⟨hw0, hwi⟩ := (hrib t w hwr).1 hpS
          have hwI : w = (w.im : ℂ) * Complex.I := Complex.ext (by simp [hw0]) (by simp)
          have hs := hNpos t w.im hwi (by
            rw [hnorm w hw0, abs_of_nonneg hwi] at hwr
            exact hwr)
          rw [← hwI] at hs
          rw [T.fderiv_ribbonPush_apply ha hN, inner_add_right, inner_smul_right, inner_smul_right,
            hN1 _ hpS, T.radialCutoff_apply ha]
          set χ := Real.smoothTransition (4 * (a ^ 2 - ‖w‖ ^ 2) / (3 * a ^ 2))
          have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
          have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
          rcases hχ0.eq_or_lt with h0 | h0
          · rw [← h0]; norm_num
          · nlinarith [mul_pos h0 hs]
        · rw [T.fderiv_ribbonPush_of_notMem ha hN hpa, hN1 p hpS]
          norm_num
      rw [← heq', hperp'] at hpos
      exact lt_irrefl _ hpos
  -- the shorter ribbon
  set S' : Set (EuclideanSpace ℝ (Fin 3)) := S ∪ T 0 '' (univ ×ˢ {w : ℂ | w.re = 0 ∧ ‖w‖ < ρ})
    with hS'
  set Q : Set (EuclideanSpace ℝ (Fin 3)) := S ∪ J (-ρ) ρ with hQ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρρ₀ : ρ < ρ₀ := by rw [hρ, hρ₀]; linarith
  have hS'Q : S' ⊆ Q := by
    rintro x (hx | ⟨⟨t, w⟩, ⟨-, hw0, hw⟩, rfl⟩)
    · exact Or.inl hx
    · rw [hnorm w hw0, abs_lt] at hw
      exact Or.inr ((hJmem _ _ t w).2 ⟨hw0, hw.1.le, hw.2.le⟩)
  have hJball : J (-ρ) ρ ⊆ T 0 '' (univ ×ˢ {w : ℂ | w.re = 0 ∧ ‖w‖ < ρ₀}) := by
    rintro _ ⟨⟨t, w⟩, ⟨-, y, hy, rfl⟩, rfl⟩
    refine ⟨(t, _), ⟨mem_univ _, by simp, ?_⟩, rfl⟩
    have : |y| < ρ₀ := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simpa using this
  have hQA : Q ⊆ A := union_subset_union_right _ hJball
  have hQC : Disjoint Q C := by
    refine disjoint_union_left.2 ⟨hSC, (hCT.mono_right ?_).symm⟩
    refine hJball.trans (image_mono (prod_mono Subset.rfl fun w hw => ?_))
    exact mem_closedBall_zero_iff.2 (hw.2.trans hρ₀r).le
  have hS'open : IsOpen (Subtype.val ⁻¹' S' : Set ↥A) := by
    have heq : (Subtype.val ⁻¹' S' : Set ↥A) = Subtype.val ⁻¹' (J (-ρ₀) (-ρ))ᶜ := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_compl_iff]
      constructor
      · rintro hx' ⟨⟨t, z⟩, ⟨-, y, hy, rfl⟩, rfl⟩
        have hyr : ‖(y : ℂ) * Complex.I‖ < r := by
          have : |y| < r := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
          simpa using this
        rcases hx' with hS | ⟨⟨s, w⟩, ⟨-, hw0, hw⟩, heq⟩
        · have := ((hrib t _ hyr).1 hS).2
          simp at this
          linarith [hy.2]
        · obtain ⟨-, hwz, -⟩ := T.apply_eq_iff.1 heq
          rw [hwz, hnorm _ (by simp), abs_lt] at hw
          simp at hw
          linarith [hy.2, hw.1]
      · intro hxJ
        rcases hx with hx | ⟨⟨t, w⟩, ⟨-, hw0, hw⟩, rfl⟩
        · exact Or.inl hx
        · rcases le_total 0 w.im with hw' | hw'
          · exact Or.inl ((hrib t w (hw.trans hρ₀r)).2 ⟨hw0, hw'⟩)
          · refine Or.inr ⟨(t, w), ⟨mem_univ _, hw0, ?_⟩, rfl⟩
            by_contra hle
            rw [hnorm w hw0, abs_of_nonpos hw'] at hle hw
            exact hxJ ((hJmem _ _ t w).2 ⟨hw0, by linarith, by linarith⟩)
    rw [heq]
    exact (hJc _ _).isClosed.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨V, hV, hVS'⟩ := isOpen_induced_iff.1 hS'open
  have hS'A : S' ⊆ A := hS'Q.trans hQA
  have hinter : S' ∩ V = A ∩ V := by
    ext x
    refine ⟨fun hx => ⟨hS'A hx.1, hx.2⟩, fun hx => ⟨?_, hx.2⟩⟩
    have : (⟨x, hx.1⟩ : ↥A) ∈ Subtype.val ⁻¹' V := hx.2
    rwa [hVS'] at this
  obtain ⟨δ₀, hδ₀, hΨ⟩ := exists_isOpenEmbedding_push (T.contDiff_ribbonPush ha hN).continuous
    (T.ribbonPush_zero a N) (h.isCompact.union (hJc _ _)) hQA hS'Q hS'open hC hQC fun p hp _ => by
      obtain ⟨φ, hφ, hpφ, hφA, hφv⟩ := hloc p hp
      exact exists_openPartialHomeomorph_push (T.contDiff_ribbonPush ha hN) (T.ribbonPush_zero a N)
        hφ hpφ hp
        hφA hφv
  refine ⟨S', ρ, δ₀, hρ0, by rw [hρ]; linarith, hδ₀, subset_union_left, hQC.mono_left hS'Q,
    union_subset_union_right _ (image_mono (prod_mono Subset.rfl fun w hw =>
      mem_ball_zero_iff.2 hw.2)), fun t w hw => ?_, fun p hp => ?_, fun δ hδ hδle => ?_⟩
  · constructor
    · exact fun hh => ((hApt t w (by linarith)).1 (hS'A hh)).1
    · exact fun hh => Or.inr ⟨(t, w), ⟨mem_univ _, hh, hw⟩, rfl⟩
  · obtain ⟨φ, hφ, hpφ, hφA, -⟩ := hloc p (hS'A hp)
    refine IsSurfaceAt.of_inter_eq hV ?_ hinter.symm ⟨φ, hφ, hpφ, hφA⟩
    have : (⟨p, hS'A hp⟩ : ↥A) ∈ (Subtype.val ⁻¹' S' : Set ↥A) := hp
    rwa [← hVS'] at this
  · refine ⟨_, (hΨ δ hδ hδle).1, fun p => ?_, fun t w hw x hwρ => ?_, (hΨ δ hδ hδle).2⟩
    · simp [T.ribbonPush_zero]
    · exact T.ribbonPush_apply_of_norm_le ha N t (hwρ.le.trans (by rw [hρ, ha']; linarith)) _

/-- **A Seifert surface avoiding unlinked curves, with product neighbourhood.**  Let the parallel
of the tube `T` of the knot `K` not link `K`, and let disjoint simple closed curves off the closed
tube have linking integral `0` with `K`.  Then `K` bounds a compact connected surface `S` of some
genus with one boundary circle, missing the curves and equal to the half ribbon `0 ≤ y` of
`T 0 (t, y i)` near the knot, inside an open surface `S'`, equal to the whole ribbon near the knot;
for all small `δ` there is an open embedding of `S' × ℝ`, missing the curves, which is the
inclusion at `0` and `T 0 (t, δ x / (1 + |x|) + y i)` at `(T 0 (t, y i), x)` near the knot. -/
theorem exists_avoidingSpan (T : Tube K)
    (hT : linkingIntegral (K 0) (fun t => T 0 (t, 1)) = 0) {m : ℕ}
    (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
    (hγ : ∀ j, ContDiff ℝ 1 (γ j)) (hper : ∀ j, Function.Periodic (γ j) (2 * Real.pi))
    (hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hoff : ∀ j t, γ j t ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1))
    (hlk : ∀ j, linkingIntegral (K 0) (γ j) = 0) :
    ∃ (S S' : Set (EuclideanSpace ℝ (Fin 3))) (ρ δ₀ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ 0 < δ₀ ∧
      IsCompact S ∧ IsConnected S ∧ (∃ g, Surface.IsOfType S g 1 0) ∧ IsSeifertSurface K S ∧
      K.carrier ⊆ S ∧ S ⊆ S' ∧ S' ⊆ S ∪ T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) ρ) ∧
      (∀ j t, γ j t ∉ S') ∧
      (∀ (t : ℝ) (w : ℂ), ‖w‖ < ρ → (T 0 (t, w) ∈ S ↔ w.re = 0 ∧ 0 ≤ w.im) ∧
        (T 0 (t, w) ∈ S' ↔ w.re = 0)) ∧
      (∀ p ∈ S', IsSurfaceAt S' p) ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ Ψ : ↥S' × ℝ → EuclideanSpace ℝ (Fin 3),
        Topology.IsOpenEmbedding Ψ ∧ (∀ p, Ψ (p, 0) = p) ∧
        (∀ (t : ℝ) (w : ℂ) (hw : T 0 (t, w) ∈ S') (x : ℝ), ‖w‖ < ρ →
          Ψ (⟨_, hw⟩, x) = T 0 (t, w + ((δ * (x / (1 + |x|)) : ℝ) : ℂ))) ∧
        ∀ z j t, Ψ z ≠ γ j t := by
  have hc2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  set T' := T.scale (1 / 2) hc2 with hT'
  have hT'a : ∀ (t : ℝ) (w : ℂ), T' 0 (t, w) = T 0 (t, w / 2) := by
    intro t w
    rw [hT', T.scale_apply]
    congr 2
    push_cast
    ring
  have hK1 : ContDiff ℝ 1 (K 0) := (contMDiff_iff_contDiff.1 (K.contMDiff 0)).of_le (by simp)
  -- the parallel of the thinner tube
  have hlk' : linkingIntegral (K 0) (fun t => T' 0 (t, 1)) = 0 := by
    set g : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t =>
      T 0 (t, ((Real.exp (-(u * Real.log 2)) : ℝ) : ℂ)) with hg
    have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => g p.1 p.2 :=
      ((T.contDiff_apply 0).of_le (WithTop.coe_le_coe.2 le_top)).comp
        (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const).neg)))
    have h0 : ContDiff ℝ 2 fun p : ℝ × ℝ => (fun _ : ℝ => K 0) p.1 p.2 :=
      ((contMDiff_iff_contDiff.1 (K.contMDiff 0)).of_le (WithTop.coe_le_coe.2 le_top)).comp
        contDiff_snd
    have key := linkingIntegral_eq_of_contDiff_family h0 h1 (fun _ => K.periodic 0)
      (fun u t => T.periodic 0 t _) (fun u s t heq => T.apply_mem_compl_range 0 t
        (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) ⟨s, heq⟩) 1 0
    have e1 : g 1 = fun t => T' 0 (t, 1) := funext fun t => by
      rw [hg, hT'a]
      simp [Real.exp_neg, Real.exp_log]
    have e0 : g 0 = fun t => T 0 (t, 1) := funext fun t => by simp [hg]
    rw [e1, e0] at key
    rw [key, hT]
  set C : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ j, range (γ j) with hC
  have hCc : IsCompact C := isCompact_iUnion fun j => by
    rw [← (hper j).image_uIcc Real.two_pi_pos.ne' 0]
    exact isCompact_uIcc.image (hγ j).continuous
  have hCT : Disjoint C (T' 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2)) := by
    rw [disjoint_right]
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ hmem
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hmem
    refine hoff j s ⟨(t, w / 2), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, by rw [hs, hT'a]⟩
    rw [norm_div, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hw]
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_continuous_lift_solidAngleAt_of_linkingIntegral_eq_zero hK1
    (K.periodic 0) γ hγ hper hinj (fun j u t heq => hoff j t
      ⟨(u, 0), ⟨mem_univ _, Metric.mem_closedBall_self zero_le_one⟩, by rw [T.core, heq]⟩) hlk
  obtain ⟨S, ν, r, hr, hr1, hspan, hSC, hrib⟩ := T'.exists_isOrientedSpan_avoiding hlk' hCc hCT
    hΦc fun x hx => by
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      exact hΦ j t
  obtain ⟨S', ρ, δ₀, hρ, hρr, hδ₀, hSS', hS'C, hS'sub, hS'rib, hS'surf, hΨ⟩ :=
    T'.exists_thickening_of_isOrientedSpan hspan hr hrib hCc.isClosed hSC
      (hCT.mono_right (image_mono (prod_mono Subset.rfl
        (Metric.closedBall_subset_closedBall (by linarith)))))
  obtain ⟨g, hg, -⟩ := hspan.exists_isOfType
  have hhalf : ∀ (t : ℝ) (w : ℂ), T 0 (t, w) = T' 0 (t, 2 * w) := fun t w => by
    rw [hT'a]
    congr 2
    ring
  have hnorm2 : ∀ w : ℂ, ‖2 * w‖ = 2 * ‖w‖ := fun w => by rw [norm_mul, Complex.norm_ofNat]
  refine ⟨S, S', ρ / 2, δ₀ / 2, by positivity, by linarith, by positivity, hspan.isCompact,
    hspan.isConnected, ⟨g, hg⟩, hspan.isSeifertSurface, hspan.carrier_subset, hSS', ?_,
    fun j t hmem => disjoint_left.1 hS'C hmem (mem_iUnion.2 ⟨j, t, rfl⟩),
    fun t w hw => ?_, hS'surf, fun δ hδ hδle => ?_⟩
  · refine hS'sub.trans (union_subset_union_right _ ?_)
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [hT'a]
    refine ⟨(t, w / 2), ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, rfl⟩
    rw [norm_div, Complex.norm_ofNat]
    linarith [mem_ball_zero_iff.1 hw]
  · have h2 : ‖2 * w‖ < ρ := by rw [hnorm2]; linarith
    rw [hhalf, hrib t _ (h2.trans_le hρr), hS'rib t _ h2]
    simp
  · obtain ⟨Ψ, hΨe, hΨ0, hΨf, hΨC⟩ := hΨ (2 * δ) (by positivity) (by linarith)
    refine ⟨Ψ, hΨe, hΨ0, fun t w hw x hwρ => ?_, fun z j t heq =>
      hΨC z (heq ▸ mem_iUnion.2 ⟨j, t, rfl⟩)⟩
    have h2 : ‖2 * w‖ < ρ := by rw [hnorm2]; linarith
    have hmem : T' 0 (t, 2 * w) ∈ S' := hhalf t w ▸ hw
    have hpt : (⟨_, hw⟩ : ↥S') = ⟨_, hmem⟩ := Subtype.ext (hhalf t w)
    rw [hpt, hΨf t _ hmem x h2, hT'a]
    congr 2
    push_cast
    ring

end Tube

end Knot
