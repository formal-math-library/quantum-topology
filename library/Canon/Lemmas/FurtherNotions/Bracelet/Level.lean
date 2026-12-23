/-
Simple closed curves given by a height over the circle.
-/
import Canon.Lemmas.FurtherNotions.Bracelet.Ring
import Canon.Lemmas.FurtherNotions.Bracelet.Surgery
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Level curves

A continuous function `G` on the circle with values in `(-1, 1)` gives a Jordan curve of the ring
`1 < ‖z‖ < 3` around the origin, the *level curve* of the points `(G u + 2) u`.  Two such curves
touch where the two functions are the minimum and the maximum of two functions whose graphs cross.

* `FurtherNotions.Bracelet.level`: the level curve.
* `FurtherNotions.Bracelet.isJordanCurve_level`, `FurtherNotions.Bracelet.zero_mem_inside_level`.
* `FurtherNotions.Bracelet.touchAt_level`: touching level curves.
-/

open Set Topology Jordan MarkedSurface
open scoped Real

namespace FurtherNotions.Bracelet

/-- The point of the plane with direction `u` and height `y` over the circle of radius `2`. -/
noncomputable def polar (q : Circle × ℝ) : ℂ := ((q.2 + 2 : ℝ) : ℂ) * q.1

/-- The level curve of the function `G`: the points with direction `u` and height `G u`. -/
def level (G : Circle → ℝ) : Set ℂ := range fun u => polar (u, G u)

variable {G G' : Circle → ℝ}

/-- The point depends continuously on the direction and the height. -/
theorem continuous_polar : Continuous polar := by
  unfold polar
  fun_prop

/-- The absolute value of a point of the height `y` is `y + 2`. -/
theorem norm_polar {q : Circle × ℝ} (hq : -2 < q.2) : ‖polar q‖ = q.2 + 2 :=
  norm_ofReal_mul_circle (by linarith) q.1

/-- The point with the direction `u` lies on the ray through `u`. -/
theorem dir_polar {q : Circle × ℝ} (hq : -2 < q.2) : dir (polar q) = q.1 :=
  dir_ofReal_mul (by linarith) q.1

/-- A point is determined by its direction and height. -/
theorem polar_injOn : InjOn polar {q | -2 < q.2} := fun q hq r hr h => by
  have h1 := norm_polar hq
  have h2 := dir_polar hq
  rw [h, norm_polar hr] at h1
  rw [h, dir_polar hr] at h2
  exact Prod.ext h2.symm (by linarith)

/-- A point is on the level curve if its height is the value of the function. -/
theorem polar_mem_level_iff (hG : ∀ u, G u ∈ Ioo (-1 : ℝ) 1) {q : Circle × ℝ} (hq : -2 < q.2) :
    polar q ∈ level G ↔ q.2 = G q.1 := by
  constructor
  · rintro ⟨u, hu⟩
    have h := polar_injOn (show -2 < G u by linarith [(hG u).1]) hq hu
    rw [← h]
  · intro h
    exact ⟨q.1, by change polar (q.1, G q.1) = polar q; rw [← h]⟩

/-- The level curve lies in the ring. -/
theorem level_subset_ring (hG : ∀ u, G u ∈ Ioo (-1 : ℝ) 1) : level G ⊆ ring := by
  rintro _ ⟨u, rfl⟩
  have h := norm_polar (q := (u, G u)) (by linarith [(hG u).1])
  exact ⟨by rw [h]; linarith [(hG u).1], by rw [h]; linarith [(hG u).2]⟩

/-- The level curve is a Jordan curve. -/
theorem isJordanCurve_level (hGc : Continuous G) (hG : ∀ u, G u ∈ Ioo (-1 : ℝ) 1) :
    IsJordanCurve (level G) :=
  ⟨_, continuous_polar.comp (continuous_id.prodMk hGc), fun u v h => congrArg Prod.fst
    (polar_injOn (show -2 < G u by linarith [(hG u).1]) (show -2 < G v by linarith [(hG v).1]) h),
    rfl⟩

/-- The origin lies inside the level curve. -/
theorem zero_mem_inside_level (hGc : Continuous G) (hG : ∀ u, G u ∈ Ioo (-1 : ℝ) 1) :
    (0 : ℂ) ∈ inside (level G) := by
  have h0 : (0 : ℂ) ∉ level G := fun h => ne_zero_of_mem_ring (level_subset_ring hG h) rfl
  have hdc : ContinuousOn (fun z : ℂ => ‖z‖ - (G (dir z) + 2)) {0}ᶜ :=
    continuous_norm.continuousOn.sub ((hGc.comp_continuousOn continuousOn_dir).add
      continuousOn_const)
  refine ⟨h0, Metric.isBounded_ball.subset (t := Metric.ball 0 3) fun z hz => ?_⟩
  by_contra hz3
  rw [mem_ball_zero_iff, not_lt] at hz3
  -- the complement of the curve falls into the points below and above it
  have hU : IsOpen ({z : ℂ | z ≠ 0 ∧ ‖z‖ - (G (dir z) + 2) < 0} ∪ Metric.ball 0 1) :=
    (hdc.isOpen_inter_preimage isOpen_compl_singleton isOpen_Iio).union Metric.isOpen_ball
  have hV : IsOpen {z : ℂ | z ≠ 0 ∧ 0 < ‖z‖ - (G (dir z) + 2)} :=
    hdc.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi
  have hcov : connectedComponentIn (level G)ᶜ 0 ⊆
      ({z : ℂ | z ≠ 0 ∧ ‖z‖ - (G (dir z) + 2) < 0} ∪ Metric.ball 0 1) ∪
        {z : ℂ | z ≠ 0 ∧ 0 < ‖z‖ - (G (dir z) + 2)} := fun w hw => by
    have hwG := connectedComponentIn_subset _ _ hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact Or.inl (Or.inr (Metric.mem_ball_self one_pos))
    rcases lt_trichotomy (‖w‖ - (G (dir w) + 2)) 0 with h | h | h
    · exact Or.inl (Or.inl ⟨hw0, h⟩)
    · refine (hwG ⟨dir w, ?_⟩).elim
      change ((G (dir w) + 2 : ℝ) : ℂ) * dir w = w
      rw [← sub_eq_zero.1 h, norm_mul_dir hw0]
    · exact Or.inr ⟨hw0, h⟩
  obtain ⟨w, -, (hw | hw), hw'⟩ := isPreconnected_connectedComponentIn _ _ hU hV hcov
    ⟨0, mem_connectedComponentIn h0, Or.inr (Metric.mem_ball_self one_pos)⟩
    ⟨z, hz, fun h => by rw [h, norm_zero] at hz3; linarith, by linarith [(hG (dir z)).2]⟩
  · exact lt_asymm hw.2 hw'.2
  · have h1 := mem_ball_zero_iff.1 hw
    have h2 := hw'.2
    linarith [(hG (dir w)).1]

/-! ### Touching level curves -/

/-- The polar coordinates embed the closed annulus. -/
theorem isEmbedding_polar : IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict polar) := by
  have : CompactSpace ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 : Set (Circle × ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  refine (Continuous.isClosedEmbedding (continuous_polar.comp continuous_subtype_val)
    fun q r h => Subtype.ext (polar_injOn ?_ ?_ h)).isEmbedding
  · change -2 < (q : Circle × ℝ).2
    linarith [q.2.2.1]
  · change -2 < (r : Circle × ℝ).2
    linarith [r.2.2.1]

/-- The image of the open annulus in the plane is open. -/
theorem isOpen_polar_image : IsOpen (polar '' univ ×ˢ Ioo (-1 : ℝ) 1) := by
  rw [← ringMap_image_ring polar, image_congr fun z hz => show ringMap polar z = z from ?_,
    image_id']
  · exact isOpen_ring
  · change ((‖z‖ - 2 + 2 : ℝ) : ℂ) * dir z = z
    rw [sub_add_cancel, norm_mul_dir (ne_zero_of_mem_ring hz)]

/-- The coordinates `(y - u x, y - v x)` near a point over which the graphs of `u` and `v` meet
with different slopes. -/
theorem exists_graphChart {u v : ℝ → ℝ} (hu : Continuous u) {x₀ d : ℝ} (hd : d ≠ 0)
    (h : HasStrictDerivAt (fun x => u x - v x) d x₀) (y₀ : ℝ) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (⟨x₀, y₀⟩ : ℂ) ∈ e.source ∧
      ∀ w, e w = ⟨w.im - u w.re, w.im - v w.re⟩ := by
  let φ := (h.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph (fun x => u x - v x)
  have hφ : ∀ x, φ x = u x - v x := fun x => rfl
  -- the shear `(x, y) ↦ (x, y - u x)` and the linear map `(t, s) ↦ (s, s + t)`
  let σ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q => (q.1, q.2 - u q.1)
      invFun := fun q => (q.1, q.2 + u q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let l : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q => (q.2, q.2 + q.1)
      invFun := fun q => (q.2 - q.1, q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let c : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  refine ⟨((c.trans σ).toOpenPartialHomeomorph.trans
    (φ.prod (OpenPartialHomeomorph.refl ℝ))).transHomeomorph (l.trans c.symm), ?_, fun w => ?_⟩
  · have h1 : x₀ ∈ φ.source := (h.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
    exact ⟨mem_univ _, h1, mem_univ _⟩
  · change c.symm (w.im - u w.re, w.im - u w.re + φ w.re) = _
    rw [hφ, sub_add_sub_cancel]
    rfl

/-- **Touching level curves.** Let the graphs of `u` and `v` meet over `x₀` with different slopes.
If near `x₀` the functions `G` and `G'` on the circle are the minimum and the maximum of `u` and
`v`, then the level curves of `G` and `G'` touch at the point over `x₀`. -/
theorem touchAt_level (hG : ∀ u, G u ∈ Ioo (-1 : ℝ) 1) (hG' : ∀ u, G' u ∈ Ioo (-1 : ℝ) 1)
    {u v : ℝ → ℝ} (hu : Continuous u) {x₀ d : ℝ} (hd : d ≠ 0)
    (h : HasStrictDerivAt (fun x => u x - v x) d x₀) (h0 : u x₀ = v x₀)
    (hmin : ∀ᶠ x in 𝓝 x₀, G (Circle.exp (2 * π * x)) = min (u x) (v x))
    (hmax : ∀ᶠ x in 𝓝 x₀, G' (Circle.exp (2 * π * x)) = max (u x) (v x)) :
    TouchAt (level G) (level G') (polar (Circle.exp (2 * π * x₀), u x₀)) := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hmin.and hmax)
  have hy : u x₀ ∈ Ioo (-1 : ℝ) 1 := by
    have h1 := (hU x₀ hxU).1
    rw [← h0, min_self] at h1
    exact h1 ▸ hG _
  obtain ⟨F, hF0, hF⟩ := exists_chart_annulusCover isEmbedding_polar isOpen_polar_image
    (w₀ := ⟨x₀, u x₀⟩) hy
  obtain ⟨e, he0, he⟩ := exists_graphChart (v := v) hu hd h (u x₀)
  set F' := F.restrOpen (Complex.re ⁻¹' U) (hUo.preimage Complex.continuous_re)
  have hF'0 : (⟨x₀, u x₀⟩ : ℂ) ∈ F'.source := ⟨hF0, hxU⟩
  have hp : F' ⟨x₀, u x₀⟩ = polar (Circle.exp (2 * π * x₀), u x₀) := (hF _ hF0).2
  -- a point near the touching point, with its coordinates
  have hz : ∀ z ∈ (F'.symm.trans e).source, ∃ w : ℂ, F'.symm z = w ∧ w.re ∈ U ∧
      w.im ∈ Ioo (-1 : ℝ) 1 ∧ z = polar (Circle.exp (2 * π * w.re), w.im) := fun z hz => by
    rw [OpenPartialHomeomorph.trans_source] at hz
    have h1 := F'.map_target hz.1
    refine ⟨_, rfl, h1.2, (hF _ h1.1).1, ?_⟩
    rw [← F'.right_inv hz.1]
    exact (hF _ h1.1).2.trans (by rw [F'.right_inv hz.1]; rfl)
  refine ⟨F'.symm.trans e, ?_, ?_, fun z hzs => ?_, fun z hzs => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, ← hp]
    refine ⟨F'.map_source hF'0, ?_⟩
    change F'.symm (F' _) ∈ e.source
    rwa [F'.left_inv hF'0]
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hp, F'.left_inv hF'0, he]
    exact Complex.ext (sub_self _) (sub_eq_zero.2 h0)
  · obtain ⟨w, hw, hwU, hwi, rfl⟩ := hz z hzs
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hw, he,
      polar_mem_level_iff hG (by linarith [hwi.1] : (-2 : ℝ) < w.im), (hU _ hwU).1]
    grind
  · obtain ⟨w, hw, hwU, hwi, rfl⟩ := hz z hzs
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hw, he,
      polar_mem_level_iff hG' (by linarith [hwi.1] : (-2 : ℝ) < w.im), (hU _ hwU).2]
    grind

end FurtherNotions.Bracelet
