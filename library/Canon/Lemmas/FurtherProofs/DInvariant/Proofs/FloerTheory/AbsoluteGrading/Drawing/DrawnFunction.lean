import Canon.Lemmas.FloerTheory.AbsoluteGrading.Drawing.RoundRim
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.DrawnLoop
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star

/-!
# The drawn function

A drawing carries the section to a function on the plane less the open discs, continuous up to the
rims by the extensions from the two sides.  Against a section with no winding on the circles its
turns on every rim are four, so inside a disc that holds none of its zeros its logarithm is a
continuous function and four times the logarithms of the distances to the centres.

## Main definitions

* `FloerTheory.AbsoluteGrading.CutDrawing.drawnFun C`: the function.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.continuousOn_drawnFun`: it is
  continuous.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.exists_im_increment_drawnFun`:
  its turns along arcs.
*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.exists_im_increment_drawnFun_of_le`:
  with a given distance. -/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.CurveFamily

open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : S → ℂ}

/-- Maps that agree near a point carry a section to the same value there. -/
theorem drawnSection_congr {F F' : S → ℂ} {x : S} (h : F =ᶠ[𝓝 x] F') :
    drawnSection F σ x = drawnSection F' σ x := by
  rw [drawnSection, drawnSection, holFactor, holFactor, h.mfderiv_eq]

/-- A loop in a round disc has no turns round a point outside it. -/
theorem loopTurns_sub_eq_zero {f : Circle → ℂ} {P P' : ℂ} {r : ℝ} (hf : Continuous f)
    (hr : ∀ t, ‖f t - P‖ ≤ r) (hP : r < ‖P - P'‖) : loopTurns (fun t => f t - P') = 0 := by
  have hd : P - P' ≠ 0 :=
    norm_pos_iff.1 (lt_of_le_of_lt ((norm_nonneg _).trans (hr 1)) hP)
  have hc : Continuous fun t => 1 + (f t - P) / (P - P') :=
    continuous_const.add ((hf.sub continuous_const).div_const _)
  have hre : ∀ t, 0 < (1 + (f t - P) / (P - P')).re := fun t => by
    have h1 : ‖(f t - P) / (P - P')‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hd)]
      exact (hr t).trans_lt hP
    rw [Complex.add_re, Complex.one_re]
    exact neg_lt_iff_pos_add'.1 (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)).1
  rw [show (fun t => f t - P') = (fun _ => P - P') * fun t => 1 + (f t - P) / (P - P') from
      funext fun t => by simp only [Pi.mul_apply]; field_simp; ring,
    loopTurns_mul continuous_const (fun _ => hd) hc fun t e => (hre t).ne' (by
      rw [e, Complex.zero_re]),
    loopTurns_const hd, loopTurns_eq_zero_of_re_pos hc hre, add_zero]

/-- The velocity of a closed curve is that of the path round it. -/
theorem pathVelocity_circle {c : Circle → S} [RiemannSurface S]
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (θ : ℝ) :
    pathVelocity (fun x => c (Circle.exp x)) θ = velocity c (Circle.exp θ) :=
  (hasDerivAt_velocity hc θ).deriv

variable [RiemannSurface S]

/-- A map of positive Jacobian carries the neighbourhoods of a point to those of its image. -/
theorem map_nhds_eq_of_preserves {O : Set S} {F : S → ℂ} {p : S} (hO : IsOpen O)
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O) (hpos : IsOrientationPreservingOn F O) (hp : p ∈ O) :
    Filter.map F (𝓝 p) = 𝓝 (F p) := by
  set c := chartAt ℂ p
  obtain ⟨hd, he⟩ := mfderiv_eq_fderiv_chart hO hF hp (IsManifold.chart_mem_maximalAtlas p)
    (mem_chart_source ℂ p)
  set L := fderiv ℝ (F ∘ c.symm) (c p)
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F p
  have hdet : 0 < D.det := hpos p hp
  have hsurj : (L : ℂ →L[ℝ] ℂ).range = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨x, hx⟩ := (LinearMap.equivOfDetNeZero (D : ℂ →ₗ[ℝ] ℂ) hdet.ne').surjective y
    change D x = y at hx
    rw [show D = _ from he, ContinuousLinearMap.comp_apply] at hx
    exact ⟨_, hx⟩
  have h := (hd.hasStrictFDerivAt' ((hd.differentiableAt one_ne_zero).hasFDerivAt)
    one_ne_zero).map_nhds_eq_of_surj hsurj
  rw [Function.comp_apply, c.left_inv (mem_chart_source ℂ p)] at h
  rw [← h, ← Filter.map_map, c.symm.map_nhds_eq (c.map_source (mem_chart_source ℂ p)),
    c.left_inv (mem_chart_source ℂ p)]

namespace CutDrawing

variable {n : ℕ} {z : S} {D : Set S} {a : Fin n → Circle → S} {stem : Fin n → ℝ → S}
  {β : Fin n → ℝ} (C : CutDrawing z D a σ stem β) {x : S} {q : Fin (n * 2)}

open Classical in
/-- The function to which the drawing carries the section. -/
def drawnFun (w : ℂ) : ℂ :=
  if h : ∃ x ∈ cutDomain z a, C.draw x = w then drawnSection C.draw σ h.choose
  else if h : ∃ q, ∃ x ∈ C.sideSet q,
      ‖w - C.centre q‖ = C.radius q ∧ C.sideMap q x = w then
    drawnSection (C.sideMap h.choose) σ h.choose_spec.choose
  else 0

omit [RiemannSurface S] in
/-- At a drawn point. -/
theorem drawnFun_draw (hx : x ∈ cutDomain z a) :
    C.drawnFun (C.draw x) = drawnSection C.draw σ x := by
  have h : ∃ y ∈ cutDomain z a, C.draw y = C.draw x := ⟨x, hx, rfl⟩
  rw [drawnFun, dif_pos h, C.injOn h.choose_spec.1 hx h.choose_spec.2]

omit [RiemannSurface S] in
/-- Near a circle. -/
theorem drawnFun_sideMap (hx : x ∈ C.sideSet q)
    (hr : C.radius q ≤ ‖C.sideMap q x - C.centre q‖) :
    C.drawnFun (C.sideMap q x) = drawnSection (C.sideMap q) σ x := by
  rcases hr.lt_or_eq with hlt | he
  · obtain ⟨hd, e⟩ := C.sideMap_eq q x hx hlt
    rw [← e, C.drawnFun_draw hd]
    refine drawnSection_congr ?_
    have hc : ContinuousAt (fun y => ‖C.sideMap q y - C.centre q‖) x :=
      (((C.sideMap_smooth q).continuousOn.continuousAt
        ((C.isOpen_sideSet q).mem_nhds hx)).sub continuousAt_const).norm
    filter_upwards [(C.isOpen_sideSet q).mem_nhds hx, hc.eventually_const_lt hlt] with y hy hy'
    exact (C.sideMap_eq q y hy hy').2
  · have h1 : ¬∃ y ∈ cutDomain z a, C.draw y = C.sideMap q x := fun ⟨y, hy, e⟩ => by
      have h := C.radius_lt_draw hy q
      rw [e, ← he] at h
      exact lt_irrefl _ h
    have h2 : ∃ p, ∃ y ∈ C.sideSet p,
        ‖C.sideMap q x - C.centre p‖ = C.radius p ∧ C.sideMap p y = C.sideMap q x :=
      ⟨q, x, hx, he.symm, rfl⟩
    obtain ⟨hy, hnorm, hmap⟩ := h2.choose_spec.choose_spec
    have hq : h2.choose = q := by
      by_contra hne
      exact (C.radius_lt_of_rim hne he.symm).ne' hnorm
    have key : ∀ p y, q = p → y ∈ C.sideSet p → C.sideMap p y = C.sideMap q x →
        drawnSection (C.sideMap p) σ y = drawnSection (C.sideMap q) σ x := by
      rintro p y rfl hy e
      rw [C.sideMap_injOn _ hy hx e]
    rw [drawnFun, dif_neg h1, dif_pos h2]
    exact key _ _ hq.symm hy hmap

omit [RiemannSurface S] in
/-- The circle of a disc and the turns of its drawn rim. -/
theorem exists_circle_of_disc (q : Fin (n * 2)) : ∃ i, range (a i) ⊆ C.sideSet q ∧
    (∀ t, ‖C.sideMap q (a i t) - C.centre q‖ = C.radius q) ∧
    (loopTurns (fun t => C.sideMap q (a i t) - C.centre q) = 1 ∨
      loopTurns (fun t => C.sideMap q (a i t) - C.centre q) = -1) := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB q
  · exact ⟨i, fun x hx => (C.range_subset i hx).1, C.norm_rim i, .inr (C.turns_sideA i)⟩
  · exact ⟨i, fun x hx => (C.range_subset i hx).2, fun t =>
      (C.sideB_rim i _ (C.range_subset i (mem_range_self t)).2).2 (mem_range_self t),
      .inl (C.turns_sideB i)⟩

omit [RiemannSurface S] in
/-- Every point of a rim is drawn from its side. -/
theorem exists_rim_eq (ha : ∀ i, Continuous (a i)) {w : ℂ}
    (hw : ‖w - C.centre q‖ = C.radius q) :
    ∃ i, ∃ t, a i t ∈ C.sideSet q ∧ C.sideMap q (a i t) = w := by
  obtain ⟨i, hs, hn, hk⟩ := C.exists_circle_of_disc q
  have hc : Continuous fun t => C.sideMap q (a i t) :=
    (C.sideMap_smooth q).continuousOn.comp_continuous (ha i) fun t => hs (mem_range_self t)
  obtain ⟨t, ht⟩ := exists_eq_of_loopTurns_ne_zero hc hn (C.radius_pos q)
    (by rcases hk with h | h <;> simp [h]) hw
  exact ⟨i, t, hs (mem_range_self t), ht⟩

/-- **The function is continuous** up to the rims. -/
theorem continuousOn_drawnFun (ha : ∀ i, Continuous (a i))
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source) :
    ContinuousOn C.drawnFun (holedPlane C.centre C.radius) := fun w hw => by
  set K := holedPlane C.centre C.radius
  have key : ∀ {O : Set S} {F : S → ℂ}, IsOpen O → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F O →
      IsOrientationPreservingOn F O → ∀ x ∈ O, F x ∈ K →
      (∀ y ∈ O, F y ∈ K → C.drawnFun (F y) = drawnSection F σ y) →
      ContinuousWithinAt C.drawnFun K (F x) := fun {O F} hO hF hpos x hx hxK he => by
    rw [ContinuousWithinAt, nhdsWithin, ← map_nhds_eq_of_preserves hO hF hpos hx,
      ← Filter.push_pull, Filter.comap_principal, Filter.tendsto_map'_iff, he x hx hxK]
    refine Tendsto.congr' ?_ (((continuousOn_drawnSection hO hF hσ).continuousAt
      (hO.mem_nhds hx)).tendsto.mono_left inf_le_left)
    filter_upwards [mem_inf_of_left (hO.mem_nhds hx), mem_inf_of_right (mem_principal_self _)]
      with y hy hyK
    exact (he y hy hyK).symm
  by_cases hs : ∀ q, C.radius q < ‖w - C.centre q‖
  · obtain ⟨x, hx, rfl⟩ : w ∈ C.draw '' cutDomain z a := C.image_eq ▸ hs
    exact key (isOpen_cutDomain ha) C.smooth C.preserves x hx hw fun y hy _ => C.drawnFun_draw hy
  · push Not at hs
    obtain ⟨q, hq⟩ := hs
    obtain ⟨i, t, ht, rfl⟩ := C.exists_rim_eq ha (le_antisymm hq (hw q))
    exact key (C.isOpen_sideSet q) (C.sideMap_smooth q) (C.sideMap_preserves q) _ ht hw
      fun y hy hyK => C.drawnFun_sideMap hy (hyK q)

omit [RiemannSurface S] in
/-- The function has no zero that is not farther out. -/
theorem drawnFun_ne_zero (ha : ∀ i, Continuous (a i)) (hσ0 : ∀ i t, σ (a i t) ≠ 0) {w : ℂ}
    (hw : w ∈ holedPlane C.centre C.radius)
    (hz : ∀ x ∈ cutDomain z a, C.draw x = w → σ x ≠ 0) : C.drawnFun w ≠ 0 := by
  by_cases hs : ∀ q, C.radius q < ‖w - C.centre q‖
  · obtain ⟨x, hx, rfl⟩ : w ∈ C.draw '' cutDomain z a := C.image_eq ▸ hs
    rw [C.drawnFun_draw hx]
    exact drawnSection_ne_zero C.preserves hx (hz x hx rfl)
  · push Not at hs
    obtain ⟨q, hq⟩ := hs
    obtain ⟨i, t, ht, rfl⟩ := C.exists_rim_eq ha (le_antisymm hq (hw q))
    rw [C.drawnFun_sideMap ht (hw q)]
    exact drawnSection_ne_zero (C.sideMap_preserves q) ht (hσ0 i t)

/-- **The turns along a drawn circle** are four times those round its centre. -/
theorem loopTurns_drawnFun_circle (ha : ∀ i, Continuous (a i))
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    {i : Fin n} (hs : range (a i) ⊆ C.sideSet q)
    (hn : ∀ t, ‖C.sideMap q (a i t) - C.centre q‖ = C.radius q)
    (ha1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a i (Circle.exp θ))
    (hv : ∀ t, velocity (a i) t ≠ 0) (hσ0 : ∀ i t, σ (a i t) ≠ 0)
    (h0 : circleTurning σ (a i) = 0) :
    loopTurns (fun t => C.drawnFun (C.sideMap q (a i t))) =
      4 * loopTurns (fun t => C.sideMap q (a i t) - C.centre q) := by
  set F := C.sideMap q
  set γ : ℝ → S := fun θ => a i (Circle.exp θ) with hγ
  have hmem : ∀ θ, γ θ ∈ C.sideSet q := fun θ => hs (mem_range_self _)
  have hpv : ∀ θ, pathVelocity γ θ = velocity (a i) (Circle.exp θ) := pathVelocity_circle ha1
  have hv' : ∀ θ, pathVelocity γ θ ≠ 0 := fun θ => hpv θ ▸ hv _
  have hF1 : ContDiff ℝ 1 (F ∘ γ) := contMDiff_iff_contDiff.1 fun θ =>
    ((C.sideMap_smooth q).contMDiffAt ((C.isOpen_sideSet q).mem_nhds (hmem θ))).comp θ (ha1 θ)
  have hd0 : ∀ θ, deriv (F ∘ γ) θ ≠ 0 := fun θ e => by
    have h := (drawnTwist_spec (C.isOpen_sideSet q) (C.sideMap_smooth q) (C.sideMap_preserves q)
      ha1 (hmem θ) (hv' θ)).2
    rw [drawnTwist, e, zero_div, Complex.zero_re] at h
    exact lt_irrefl _ h
  have hne : ∀ t, F (a i t) - C.centre q ≠ 0 := fun t e => by
    have := hn t
    rw [e, norm_zero] at this
    exact (C.radius_pos q).not_ge this.ge
  have hFc : Continuous fun t => F (a i t) :=
    (C.sideMap_smooth q).continuousOn.comp_continuous (ha i) fun t => hs (mem_range_self t)
  have hK : ∀ t, F (a i t) ∈ holedPlane C.centre C.radius := fun t j => by
    rcases eq_or_ne j q with rfl | hj
    exacts [(hn t).ge, (C.radius_lt_of_rim hj (hn t)).le]
  have hh0 : ∀ t, C.drawnFun (F (a i t)) ≠ 0 := fun t => by
    rw [C.drawnFun_sideMap (hs (mem_range_self t)) (hn t).ge]
    exact drawnSection_ne_zero (C.sideMap_preserves q) (hs (mem_range_self t)) (hσ0 i t)
  have e1 := loopTurns_mul_two_pi (f := velocityRatio σ (a i))
    (continuous_velocityRatio hσ ha1 (hσ0 i)) (velocityRatio_ne_zero hv (hσ0 i)) 0
  rw [zero_add, show loopTurns (velocityRatio σ (a i)) = 0 from h0, Int.cast_zero, zero_mul] at e1
  have e2 := increment_pathRatio_drawn (a := 0) (b := 2 * π) (C.isOpen_sideSet q)
    (C.sideMap_smooth q) (C.sideMap_preserves q) hσ ha1 (fun θ _ => hmem θ) (fun θ _ => hv' θ)
    fun θ _ => hσ0 i _
  rw [increment_congr (f := pathRatio σ γ) (g := fun θ => velocityRatio σ (a i) (Circle.exp θ))
    fun θ _ => by rw [pathRatio, hpv θ]; rfl, ← e1] at e2
  have hper : deriv (F ∘ γ) (2 * π) = deriv (F ∘ γ) 0 := by
    have h : (fun θ => (F ∘ γ) (θ + 2 * π)) = F ∘ γ := funext fun θ => by
      simp only [Function.comp_apply, hγ, Circle.exp_add, Circle.exp_two_pi, mul_one]
    conv_rhs => rw [← h, deriv_comp_add_const, zero_add]
  have htw : drawnTwist F γ (2 * π) = drawnTwist F γ 0 := by
    simp only [drawnTwist, hper, hpv]
    simp only [hγ, Circle.exp_two_pi, Circle.exp_zero]
  rw [htw, sub_self, mul_zero, sub_zero] at e2
  have e3 := congrArg Complex.im e2
  rw [increment_congr (f := drawnSection F σ ∘ γ) (g := fun θ => C.drawnFun (F (a i (Circle.exp θ))))
    fun θ _ => (C.drawnFun_sideMap (hmem θ) (hn _).ge).symm] at e3
  have e4 := loopTurns_mul_two_pi (f := fun t => C.drawnFun (F (a i t)))
    ((C.continuousOn_drawnFun ha hσ).comp_continuous hFc hK) hh0 0
  have e5 := loopTurns_mul_two_pi (f := fun t => F (a i t) - C.centre q)
    (hFc.sub continuous_const) hne 0
  rw [zero_add] at e4 e5
  rw [← e4, Complex.sub_im, Complex.mul_im, im_increment_deriv_round (P := C.centre q) hF1
    (fun θ => hn _) (C.radius_pos q) hd0,
    show increment (fun θ => (F ∘ γ) θ - C.centre q) 0 (2 * π) = _ from e5.symm] at e3
  simp at e3
  refine Int.cast_injective (α := ℝ) (mul_right_cancel₀ Real.two_pi_pos.ne' ?_)
  push_cast
  linarith

variable (ha : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a i (Circle.exp θ))
  (hv : ∀ i t, velocity (a i) t ≠ 0)
  (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
  (hσ0 : ∀ i t, σ (a i t) ≠ 0) (hfin : {x | σ x = 0}.Finite)
  (h0 : ∀ i, circleTurning σ (a i) = 0)

include ha hv hσ hσ0 h0 in
omit hfin in
/-- **The turns of the function along arcs** within a distance inside which none of its zeros is
drawn. -/
theorem exists_im_increment_drawnFun_of_le (hn : 0 < n) {M : ℝ} (hfarM : C.far ≤ M)
    (hM : ∀ x ∈ cutDomain z a, σ x = 0 → M < ‖C.draw x‖) :
    ∃ f : ℂ → ℝ, ∀ (u v : ℝ) (c : ℝ → ℂ), ContinuousOn c (uIcc u v) →
      (∀ t ∈ uIcc u v, c t ∈ holedPlane C.centre C.radius ∧ ‖c t‖ ≤ M) →
      (increment (fun t => C.drawnFun (c t)) u v).im =
        f (c v) - f (c u) + 4 * ∑ q, (increment (fun t => c t - C.centre q) u v).im := by
  have hac : ∀ i, Continuous (a i) := fun i =>
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2
      (ha i).continuous
  let q₀ : Fin (n * 2) := sideA ⟨0, hn⟩
  set K := holedPlane C.centre C.radius
  have hMpos : 0 < M := by linarith [C.lt_far q₀, C.radius_pos q₀, norm_nonneg (C.centre q₀)]
  set clamp : ℂ → ℂ := fun w => ((M / max M ‖w‖ : ℝ) : ℂ) * w with hclamp
  have hcl : Continuous clamp := (Complex.continuous_ofReal.comp (continuous_const.div
    (continuous_const.max continuous_norm) fun w =>
      (lt_max_of_lt_left hMpos).ne')).mul continuous_id
  have hid : ∀ w, ‖w‖ ≤ M → clamp w = w := fun w hw => by
    simp [hclamp, max_eq_left hw, hMpos.ne']
  have hnorm : ∀ w, ‖clamp w‖ ≤ M := fun w => by
    rw [hclamp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hMpos.le
      (le_max_of_le_left hMpos.le)), div_mul_eq_mul_div, div_le_iff₀ (lt_max_of_lt_left hMpos)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hMpos.le
  have hclK : MapsTo clamp K K := fun w hw j => by
    rcases le_or_gt ‖w‖ M with h | h
    · rw [hid w h]
      exact hw j
    · have e : ‖clamp w‖ = M := by
        rw [hclamp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hMpos.le
          (le_max_of_le_left hMpos.le)), max_eq_right h.le,
          div_mul_cancel₀ _ (hMpos.trans h).ne']
      have := norm_sub_norm_le (clamp w) (C.centre j)
      linarith [C.lt_far j]
  set h : ℂ → ℂ := fun w => C.drawnFun (clamp w) with hh
  have hc : ContinuousOn h K := (C.continuousOn_drawnFun hac hσ).comp hcl.continuousOn hclK
  have hne : ∀ w ∈ K, h w ≠ 0 := fun w hw => C.drawnFun_ne_zero hac hσ0 (hclK hw)
    fun x hx e hz => (hM x hx hz).not_ge (e ▸ hnorm w)
  have hκ : ∀ q, loopTurns (fun t : Circle => h (C.centre q + C.radius q * t)) = 4 := fun q => by
    obtain ⟨i, hs, hn, hk⟩ := C.exists_circle_of_disc q
    have hgc : Continuous fun t => C.sideMap q (a i t) :=
      (C.sideMap_smooth q).continuousOn.comp_continuous (hac i) fun t => hs (mem_range_self t)
    have hgK : ∀ t, C.sideMap q (a i t) ∈ K := fun t j => by
      rcases eq_or_ne j q with rfl | hj
      exacts [(hn t).ge, (C.radius_lt_of_rim hj (hn t)).le]
    have e := loopTurns_comp_eq_sum C.radius_pos C.separated hc hne hgc hgK
    rw [Finset.sum_eq_single q (fun j _ hj => by
        rw [loopTurns_sub_eq_zero hgc (fun t => (hn t).le)
          (show C.radius q < ‖C.centre q - C.centre j‖ by
            linarith [C.separated hj.symm, C.radius_pos j]), mul_zero])
        (fun h => absurd (Finset.mem_univ q) h),
      show h ∘ (fun t => C.sideMap q (a i t)) = fun t => C.drawnFun (C.sideMap q (a i t)) from
        funext fun t => by
          show C.drawnFun (clamp _) = _
          rw [hid]
          have := norm_sub_norm_le (C.sideMap q (a i t)) (C.centre q)
          rw [hn t] at this
          exact ((sub_le_iff_le_add'.1 this).trans (C.lt_far q).le).trans hfarM,
      C.loopTurns_drawnFun_circle hac hσ hs hn (ha i) (hv i) hσ0 (h0 i)] at e
    rcases hk with hk | hk <;> rw [hk] at e <;> linarith
  obtain ⟨L, hL, hLe⟩ := exists_exp_mul_prod_eq C.radius_pos C.separated hc hne
  refine ⟨fun w => (L w).im, fun u v c hcc hcK => ?_⟩
  have hcne : ∀ q, ∀ t ∈ uIcc u v, c t - C.centre q ≠ 0 := fun q t ht e => by
    have := (hcK t ht).1 q
    rw [e, norm_zero] at this
    exact (C.radius_pos q).not_ge this
  have hlog : ∀ q, ∃ l : ℝ → ℂ, ContinuousOn l (uIcc u v) ∧
      ∀ t ∈ uIcc u v, Complex.exp (l t) = c t - C.centre q := fun q =>
    exists_log (hcc.sub continuousOn_const) (hcne q)
  choose l hl hle using hlog
  have einc : ∀ q, increment (fun t => c t - C.centre q) u v = l q v - l q u := fun q =>
    increment_eq (hl q) (hle q)
  rw [increment_eq (L := fun t => L (c t) + ∑ q, 4 * l q t)
    ((hL.comp_continuousOn hcc).add (continuousOn_finsetSum _ fun q _ =>
      continuousOn_const.mul (hl q))) fun t ht => ?_]
  · simp only [Complex.sub_im, Complex.add_im, Complex.im_sum, Finset.mul_sum, einc]
    simp [Finset.sum_sub_distrib, mul_sub]
    exact add_sub_add_comm _ _ _ _
  · have e := hLe (c t) (hcK t ht).1
    rw [show h (c t) = C.drawnFun (c t) by simp only [hh, hid _ (hcK t ht).2]] at e
    rw [e, Complex.exp_add, Complex.exp_sum]
    refine congrArg _ (Finset.prod_congr rfl fun q _ => ?_)
    rw [hκ q, ← hle q t ht, ← Complex.exp_int_mul]
    norm_num

include ha hv hσ hσ0 hfin h0 in
/-- **The turns of the function along arcs** in a disc that holds none of its zeros. -/
theorem exists_im_increment_drawnFun (hn : 0 < n) : ∃ M, C.far < M ∧
    (∀ x ∈ cutDomain z a, σ x = 0 → M < ‖C.draw x‖) ∧
    ∃ f : ℂ → ℝ, ∀ (u v : ℝ) (c : ℝ → ℂ), ContinuousOn c (uIcc u v) →
      (∀ t ∈ uIcc u v, c t ∈ holedPlane C.centre C.radius ∧ ‖c t‖ ≤ M) →
      (increment (fun t => C.drawnFun (c t)) u v).im =
        f (c v) - f (c u) + 4 * ∑ q, (increment (fun t => c t - C.centre q) u v).im := by
  obtain ⟨M, hM, hfarM⟩ : ∃ M, (∀ x ∈ {x | σ x = 0} ∩ cutDomain z a, M < ‖C.draw x‖) ∧
      C.far < M :=
    Filter.Eventually.exists (f := 𝓝[>] C.far) (((hfin.inter_of_left _).eventually_all.2
      fun x hx => nhdsWithin_le_nhds (Iio_mem_nhds (C.far_of_zero x hx.2 hx.1))).and
        self_mem_nhdsWithin)
  exact ⟨M, hfarM, fun x hx h => hM x ⟨h, hx⟩,
    C.exists_im_increment_drawnFun_of_le ha hv hσ hσ0 h0 hn hfarM.le fun x hx h => hM x ⟨h, hx⟩⟩

end CutDrawing

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
