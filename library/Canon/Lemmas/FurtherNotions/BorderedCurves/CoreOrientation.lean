/-
The orientation of a manifold with torus boundary from the cores of the handles.
-/
import Canon.BorderedFloer.TorusBoundary
import Canon.Lemmas.BorderedFloer.DiagramExistence.BoundarySign
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.Manifold.Orientation.Basic

/-!
# The cores of the handles orient the manifold

The surface of the torus circle parametrises the boundary of a three-manifold.  The closed up cores
of its two handles cross at the centre of the marked disc, so that two parametrisations with the
same cores induce the same orientation of the boundary.

## Main results

* `FurtherNotions.BorderedCurves.preservesBoundaryOrientation_of_agreeOnCores`: parametrisations with
  the same cores preserve the same orientation.
* `FurtherNotions.BorderedCurves.orientation_eq_of_agreeOnCores`: **the cores determine the
  orientation** of a bordered manifold.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FurtherNotions.BorderedCurves

/-- A map of the plane that is injective near the origin and fixes the points of both diagonals
preserves orientation there. -/
theorem isOrientationPreservingAt_of_diagonals {k : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn k (ball 0 ε)) (hi : InjOn k (ball 0 ε))
    (h : ∀ z ∈ ball (0 : ℂ) ε, z.re = z.im ∨ z.re = -z.im → k z = z) :
    IsOrientationPreservingAt k 0 := by
  have h0 : k 0 = 0 := h 0 (mem_ball_self hε) (.inl rfl)
  obtain ⟨δ, hδ, hδk⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (ball_mem_nhds 0 hε)) ε hε
  rw [h0] at hδk
  -- a functional that vanishes on a diagonal keeps its sign
  have key : ∀ s t : ℝ, s ^ 2 = 1 → t ^ 2 = 1 → ∀ z ∈ ball (0 : ℂ) (min δ ε),
      0 < s * z.re + t * z.im → 0 < s * (k z).re + t * (k z).im := by
    intro s t hs ht z hz hz0
    have hst : s = t ∨ s = -t := sq_eq_sq_iff_eq_or_eq_neg.1 (hs.trans ht.symm)
    have habs : ∀ s : ℝ, s ^ 2 = 1 → |s| = 1 := fun s hs => by
      rw [← abs_one (α := ℝ), ← sq_eq_sq_iff_abs_eq_abs, hs, one_pow]
    have ht0 : t ≠ 0 := fun h => by norm_num [h] at ht
    let f : ℂ → ℝ := fun w => s * w.re + t * w.im
    have hf : Continuous f := by fun_prop
    let S : Set ℂ := ball 0 (min δ ε) ∩ {w | 0 < f w}
    have hS : Convex ℝ S := (convex_ball _ _).inter <| convex_halfSpace_gt (f := f)
      ⟨fun a b => by simp [f]; ring, fun c a => by simp [f]; ring⟩ 0
    have hne : ∀ w ∈ S, f (k w) ≠ 0 := fun w hw e => by
      have hkw : k w ∈ ball (0 : ℂ) ε := hδk (ball_subset_ball (min_le_left _ _) hw.1)
      have hd : (k w).re = (k w).im ∨ (k w).re = -(k w).im := by
        rcases hst with rfl | rfl
        · exact .inr (mul_left_cancel₀ ht0 (by linarith [show s * _ + s * _ = 0 from e]))
        · exact .inl (mul_left_cancel₀ ht0 (by linarith [show -t * _ + t * _ = 0 from e]))
      rw [hi hkw (ball_subset_ball (min_le_right _ _) hw.1) (h _ hkw hd)] at e
      exact hw.2.ne' e
    -- a point of the other diagonal
    obtain ⟨r, hr, hr'⟩ := exists_between (show 0 < min δ ε / 2 by positivity)
    let w₀ : ℂ := ⟨s * r, t * r⟩
    have hw₀ : w₀ ∈ S := by
      refine ⟨mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_), ?_⟩
      · simp only [w₀, abs_mul, abs_of_pos hr, habs s hs, habs t ht]
        linarith
      · show 0 < s * (s * r) + t * (t * r)
        nlinarith
    have hkw₀ : k w₀ = w₀ := h _ (ball_subset_ball (min_le_right _ _) hw₀.1) (by
      rcases hst with rfl | rfl
      · exact .inl rfl
      · exact .inr (by simp [w₀]))
    by_contra hneg
    obtain ⟨w, hw, hw0⟩ := hS.isPreconnected.intermediate_value (f := fun w => f (k w)) ⟨hz, hz0⟩
      hw₀ (hf.comp_continuousOn (hc.mono fun w hw => ball_subset_ball (min_le_right _ _) hw.1))
      ⟨not_lt.1 hneg, (by rw [hkw₀]; exact hw₀.2.le)⟩
    exact hne w hw hw0
  refine isOrientationPreservingAt_of_segment (ε := min δ ε) (lt_min hδ hε)
    (hc.mono (ball_subset_ball (min_le_right _ _))) fun t ht z hz e => ?_
  rw [h0, sub_zero, sub_zero] at e
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.zero_re, Complex.zero_im] at e1 e2
  -- no segment from a point to its image meets the origin
  have mix : ∀ s t' : ℝ, s ^ 2 = 1 → t' ^ 2 = 1 → s * z.re + t' * z.im ≤ 0 := fun s t' hs ht' => by
    by_contra hpos
    have h1 := key s t' hs ht' z hz.1 (not_le.1 hpos)
    have h2 : (1 - t) * (s * (k z).re + t' * (k z).im) + t * (s * z.re + t' * z.im) = 0 := by
      linear_combination s * e1 + t' * e2
    rcases ht.1.eq_or_lt with rfl | h3
    · linarith
    · nlinarith [mul_pos h3 (not_le.1 hpos), mul_nonneg (sub_nonneg.2 ht.2) h1.le]
  refine hz.2 (Complex.ext ?_ ?_)
  · have h1 := mix 1 1 (by norm_num) (by norm_num)
    have h2 := mix 1 (-1) (by norm_num) (by norm_num)
    have h3 := mix (-1) 1 (by norm_num) (by norm_num)
    have h4 := mix (-1) (-1) (by norm_num) (by norm_num)
    simp only [Complex.zero_re]
    linarith
  · have h1 := mix 1 1 (by norm_num) (by norm_num)
    have h2 := mix 1 (-1) (by norm_num) (by norm_num)
    have h3 := mix (-1) 1 (by norm_num) (by norm_num)
    have h4 := mix (-1) (-1) (by norm_num) (by norm_num)
    simp only [Complex.zero_im]
    linarith

/-- The points of the diagonals of the disc are on the closed up cores of the handles. -/
theorem eqOn_diagonals {M : Type*} {φ : ℝ × ℝ → M} {ψ ψ' : torusCircle.Surface → M}
    (h : AgreeOnCores φ ψ) (h' : AgreeOnCores φ ψ') {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hd : z.re = z.im ∨ z.re = -z.im) :
    ψ (torusCircle.planePoint z) = ψ' (torusCircle.planePoint z) := by
  have hr : ‖z‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg z, hz⟩
  have hn : ‖z‖ * (√2 / 2) = |z.re| := by
    have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : z.im ^ 2 = z.re ^ 2 := by rcases hd with h | h <;> rw [h]; ring
    refine (sq_eq_sq₀ (by positivity) (abs_nonneg _)).1 ?_
    rw [mul_pow, div_pow, Real.sq_sqrt two_pos.le, h1, h2, sq_abs]
    ring
  have key : ∀ t : ℝ, |z.re| * Real.cos (2 * π * t) = (√2 / 2) * z.re →
      |z.re| * Real.sin (2 * π * t) = (√2 / 2) * z.im →
      torusCircle.planePoint z = Surface.polar torusCircle ‖z‖ t := fun t hc hs => by
    have h2 : √2 / 2 ≠ 0 := by positivity
    rw [torusCircle.polar_eq_planePoint hr]
    refine congrArg _ (Complex.ext ?_ ?_)
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_left_cancel₀ h2 (by rw [← hc, ← hn]; ring)
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_left_cancel₀ h2 (by rw [← hs, ← hn]; ring)
  have c1 : 2 * π * (1 / 8) = π / 4 := by ring
  have c3 : 2 * π * (3 / 8) = π - π / 4 := by ring
  have c5 : 2 * π * (5 / 8) = π / 4 + π := by ring
  have c7 : 2 * π * (7 / 8) = 2 * π - π / 4 := by ring
  rcases le_total 0 z.re with h0 | h0 <;> rcases hd with hd | hd
  · rw [key (1 / 8) (by rw [c1, Real.cos_pi_div_four, abs_of_nonneg h0]; ring)
      (by rw [c1, Real.sin_pi_div_four, abs_of_nonneg h0, ← hd]; ring), (h _ hr).1, (h' _ hr).1]
  · rw [key (7 / 8) (by rw [c7, Real.cos_two_pi_sub, Real.cos_pi_div_four, abs_of_nonneg h0]; ring)
      (by rw [c7, Real.sin_two_pi_sub, Real.sin_pi_div_four, abs_of_nonneg h0, hd]; ring),
      (h _ hr).2.2.2, (h' _ hr).2.2.2]
  · rw [key (5 / 8) (by rw [c5, Real.cos_add_pi, Real.cos_pi_div_four, abs_of_nonpos h0]; ring)
      (by rw [c5, Real.sin_add_pi, Real.sin_pi_div_four, abs_of_nonpos h0, ← hd]; ring),
      (h _ hr).2.2.1, (h' _ hr).2.2.1]
  · rw [key (3 / 8) (by rw [c3, Real.cos_pi_sub, Real.cos_pi_div_four, abs_of_nonpos h0]; ring)
      (by rw [c3, Real.sin_pi_sub, Real.sin_pi_div_four, abs_of_nonpos h0, hd]; ring),
      (h _ hr).2.1, (h' _ hr).2.1]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {o o' : Manifold.Orientation (𝓡∂ 3) M}
  {ψ ψ' : torusCircle.Surface → M}

/-- **Parametrisations of the boundary torus that agree on the closed up cores of the handles
induce the same orientation.** -/
theorem preservesBoundaryOrientation_of_agreeOnCores
    (hψ : IsEmbedding ψ ∧ range ψ = (𝓡∂ 3).boundary M)
    (hψ' : IsEmbedding ψ' ∧ range ψ' = (𝓡∂ 3).boundary M) (h : AgreeOnCores φ ψ)
    (h' : AgreeOnCores φ ψ') (ho : PreservesBoundaryOrientation torusCircle o ψ) :
    PreservesBoundaryOrientation torusCircle o ψ' := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := Manifold.BoundaryChart.isManifold_boundary 3 M
  obtain ⟨oB, hoB⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2) hcs o
  let Ψ : torusCircle.Surface ≃ₜ (𝓡∂ 3).boundary M :=
    hψ.1.toHomeomorph.trans (Homeomorph.setCongr hψ.2)
  let Ψ' : torusCircle.Surface ≃ₜ (𝓡∂ 3).boundary M :=
    hψ'.1.toHomeomorph.trans (Homeomorph.setCongr hψ'.2)
  have h1 : Surface.PreservesOrientationAt oB (fun w => Ψ (torusCircle.planePoint w)) 0 :=
    (preservesBoundaryOrientation_iff hcs hoB Ψ).1 ho
  refine (preservesBoundaryOrientation_iff hcs hoB Ψ').2 ?_
  -- the change of parametrisation near the centre
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  let P := (isOpenEmbedding_discEmb torusCircle).toOpenPartialHomeomorph
  let κ : torusCircle.Surface ≃ₜ torusCircle.Surface := Ψ'.trans Ψ.symm
  let k : ℂ → ℂ := fun w => P.symm (κ (torusCircle.planePoint w))
  have hκ : ContinuousOn (fun w => κ (torusCircle.planePoint w)) (ball 0 1) :=
    κ.continuous.comp_continuousOn
      ((continuousOn_planePoint torusCircle).mono ball_subset_closedBall)
  have hκd : ∀ z ∈ ball (0 : ℂ) 1, z.re = z.im ∨ z.re = -z.im →
      κ (torusCircle.planePoint z) = torusCircle.planePoint z := fun z hz hd =>
    Ψ.symm_apply_eq.2 (Subtype.ext (eqOn_diagonals h' h (mem_ball_zero_iff.1 hz).le hd))
  have hPt : ∀ z ∈ ball (0 : ℂ) 1, torusCircle.planePoint z ∈ P.target ∧
      ((P.symm (torusCircle.planePoint z) : ball (0 : ℂ) 1) : ℂ) = z := fun z hz =>
    ⟨P.map_source (x := ⟨z, hz⟩) trivial, congrArg Subtype.val (P.left_inv (x := ⟨z, hz⟩) trivial)⟩
  have hkP : ∀ w, κ (torusCircle.planePoint w) ∈ P.target →
      torusCircle.planePoint (k w) = κ (torusCircle.planePoint w) := fun w hw => P.right_inv hw
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (hκ.isOpen_inter_preimage isOpen_ball P.open_target) 0
    ⟨mem_ball_self one_pos, by
      rw [mem_preimage, hκd 0 (mem_ball_self one_pos) (.inl rfl)]
      exact (hPt 0 (mem_ball_self one_pos)).1⟩
  have hk : IsOrientationPreservingAt k 0 := by
    refine isOrientationPreservingAt_of_diagonals hε ?_ (fun a ha b hb e => ?_) fun z hz hd => ?_
    · exact continuous_subtype_val.comp_continuousOn (P.continuousOn_symm.comp
        (hκ.mono fun w hw => (hεU hw).1) fun w hw => (hεU hw).2)
    · have e' := (hkP a (hεU ha).2).symm.trans ((congrArg _ e).trans (hkP b (hεU hb).2))
      exact eq_of_planePoint_eq torusCircle (mem_ball_zero_iff.1 (hεU ha).1)
        (mem_ball_zero_iff.1 (hεU hb).1).le (κ.injective e')
    · show ((P.symm (κ (torusCircle.planePoint z)) : ball (0 : ℂ) 1) : ℂ) = z
      rw [hκd z (hεU hz).1 hd]
      exact (hPt z (hεU hz).1).2
  have hk0 : k 0 = 0 := by
    show ((P.symm (κ (torusCircle.planePoint 0)) : ball (0 : ℂ) 1) : ℂ) = 0
    rw [hκd 0 (mem_ball_self one_pos) (.inl rfl)]
    exact (hPt 0 (mem_ball_self one_pos)).2
  refine (Surface.PreservesOrientationAt.comp_right (g := k) (by rwa [hk0]) hk).congr ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) hε] with w hw
  show Ψ (torusCircle.planePoint (k w)) = Ψ' (torusCircle.planePoint w)
  rw [hkP w (hεU hw).2]
  exact Ψ.apply_symm_apply _

omit [T2Space M] in
/-- A parametrisation carries the orientation of the surface to the boundary orientation of one of
two opposite orientations only. -/
theorem not_preservesBoundaryOrientation_neg {k : ℕ} {Z : PointedMatchedCircle k}
    {ψ : Z.Surface → M} (h : PreservesBoundaryOrientation Z o ψ) :
    ¬ PreservesBoundaryOrientation Z (-o) ψ := by
  intro h'
  obtain ⟨b, ε, hb, hε, δ, hδ, hw⟩ := h
  obtain ⟨b', ε', hb', hε', δ', hδ', hw'⟩ := h'
  have hbb : b' = b := Module.Basis.eq_of_apply_eq fun i => by
    have e : i = (i.cast finrank_euclideanSpace_fin).cast finrank_euclideanSpace_fin.symm :=
      Fin.ext rfl
    rw [e, hb', hb]
  subst hbb
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hδ hδ')
  obtain ⟨-, θ, hθ, hθ1, hv⟩ := hw r ⟨hr, hr'.trans_le (min_le_left _ _)⟩
  obtain ⟨-, θ', hθ', hθ1', hv'⟩ := hw' r ⟨hr, hr'.trans_le (min_le_right _ _)⟩
  have key := sub_eq_sub_of_exp_eq hθ.continuousOn hθ'.continuousOn fun t ht => by
    obtain ⟨hne, e⟩ := hv t ht
    obtain ⟨-, e'⟩ := hv' t ht
    refine Circle.ext ?_
    rw [Circle.coe_exp, Circle.coe_exp]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)) (e.symm.trans e')
  have hεε : ε = ε' := Units.ext (by
    rw [hθ1, hθ1'] at key
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' key)
  subst hεε
  have hiff := hε.symm.trans hε'
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 3) (ψ (Surface.polar Z 0 0))) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have hne : ∀ u : _root_.Orientation ℝ (TangentSpace (𝓡∂ 3) (ψ (Surface.polar Z 0 0)))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))), u ≠ -u :=
    fun u => Module.Ray.ne_neg_self u
  rcases b'.orientation.eq_or_eq_neg (o.toFun _) (Fintype.card_fin _) with e | e
  · exact hne _ (e.symm.trans (hiff.1 e))
  · exact hne _ ((hiff.2 e).symm.trans e)

/-- **The curves `α` and `β` determine the orientation of the manifold**: it is the same for all
parametrisations by the surface of the torus circle whose closed up cores run along them. -/
theorem orientation_eq_of_agreeOnCores (hψ : IsBorderedManifold torusCircle o ψ)
    (hψ' : IsBorderedManifold torusCircle o' ψ') (h : AgreeOnCores φ ψ) (h' : AgreeOnCores φ ψ') :
    o = o' := by
  have := hψ.connectedSpace
  refine (Manifold.Orientation.eq_or_eq_neg o o').resolve_right fun e => ?_
  subst e
  exact not_preservesBoundaryOrientation_neg hψ'.orientation
    (preservesBoundaryOrientation_of_agreeOnCores hψ.isEmbedding_boundary
      hψ'.isEmbedding_boundary h h' hψ.orientation)

end FurtherNotions.BorderedCurves
