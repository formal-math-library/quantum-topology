/-
A deformation of a three-manifold that moves a wall of a ball towards four radii.
-/
import Canon.Lemmas.Knot.TransverseMutation.Squeeze
import Canon.Lemmas.Manifold.InverseFunction

/-!
# Sliding the points near a sphere towards four radii

Near the unit sphere the points of `ℝ³` slide along the spheres about the origin towards the four
radii through the points `(±1/√2, ±1/√2, 0)`; away from the unit sphere they stay.  Coordinates `φ`
on an open part of a three-manifold carry this motion over to the manifold.

* `Knot.TransverseMutation.slide η u x`: the point `x` at the time `u`.
* `Knot.TransverseMutation.slideMap φ η u q`: the point `q` of the manifold at the time `u`.
-/

open scoped Manifold ContDiff Topology
open Real Set Function Filter Metric

noncomputable section

namespace Knot.TransverseMutation

/-- The point `x` at the time `u`: it slides along the sphere on which it lies if the radius of
this sphere is near `1`, and it reaches the radius at the time `1` if `|‖x‖ - 1| ≤ η`. -/
def slide (η u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  squeeze (1 - smoothTransition u * smoothTransition (2 - ((‖x‖ - 1) / η) ^ 2)) x

variable {η u : ℝ} {x : EuclideanSpace ℝ (Fin 3)}

/-- The parameter of the motion is at most one in absolute value. -/
theorem slide_rate_sq_le (u v : ℝ) : (1 - smoothTransition u * smoothTransition v) ^ 2 ≤ 1 := by
  have h1 := smoothTransition.nonneg u
  have h2 := smoothTransition.nonneg v
  have h3 := mul_le_one₀ (smoothTransition.le_one u) h2 (smoothTransition.le_one v)
  have h4 := mul_nonneg h1 h2
  nlinarith

/-- At the time `0` nothing has moved. -/
theorem slide_zero (η : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : slide η 0 x = x := by
  rw [slide, smoothTransition.zero_of_nonpos le_rfl, zero_mul, sub_zero, squeeze_one]

/-- Away from the unit sphere nothing moves. -/
theorem slide_of_far (hη : 0 < η) (h : 3 / 2 * η ≤ |‖x‖ - 1|) : slide η u x = x := by
  have h1 : 3 / 2 ≤ |(‖x‖ - 1) / η| := by rwa [abs_div, abs_of_pos hη, le_div_iff₀ hη]
  have h2 : 2 - ((‖x‖ - 1) / η) ^ 2 ≤ 0 := by
    rw [← sq_abs]
    nlinarith
  rw [slide, smoothTransition.zero_of_nonpos h2, mul_zero, sub_zero, squeeze_one]

/-- The motion commutes with the half turns. -/
theorem slide_halfTurn (η u : ℝ) (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    slide η u (halfTurn a x) = halfTurn a (slide η u x) := by
  rw [slide, norm_halfTurn, squeeze_halfTurn, slide]

/-- The motion keeps the norm. -/
theorem norm_slide (hη : 0 < η) (h : |‖x‖ - 1| < 2 * η → x 0 ≠ 0 ∧ x 1 ≠ 0) :
    ‖slide η u x‖ = ‖x‖ := by
  rcases lt_or_ge |‖x‖ - 1| (2 * η) with hx | hx
  · exact norm_squeeze (slide_rate_sq_le _ _) (h hx).1 (h hx).2
  · rw [slide_of_far hη (by linarith)]

/-- At the time `1` a point near the unit sphere has come to the radius. -/
theorem slide_one {p : EuclideanSpace ℝ (Fin 3)} (hη : 0 < η) (hx : |‖x‖ - 1| ≤ η)
    (hp : p ∈ mutationPoints) (h0 : 0 < x 0 * p 0) (h1 : 0 < x 1 * p 1) :
    slide η 1 x = ‖x‖ • p := by
  have h2 : 1 ≤ 2 - ((‖x‖ - 1) / η) ^ 2 := by
    have : |(‖x‖ - 1) / η| ≤ 1 := by rwa [abs_div, abs_of_pos hη, div_le_one hη]
    rw [← sq_abs]
    nlinarith [abs_nonneg ((‖x‖ - 1) / η)]
  rw [slide, smoothTransition.one_of_one_le le_rfl, smoothTransition.one_of_one_le h2, mul_one,
    sub_self, squeeze_zero hp h0 h1]

/-- The motion is smooth. -/
theorem contDiffAt_slide (hη : 0 < η) (hη' : 2 * η < 1)
    (h : |‖x‖ - 1| < 2 * η → x 0 ≠ 0 ∧ x 1 ≠ 0) (u : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => slide η z.1 z.2) (u, x) := by
  rcases lt_or_ge |‖x‖ - 1| (2 * η) with hx | hx
  · have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, norm_zero, zero_sub, abs_neg, abs_one] at hx
      linarith
    have hn : ContDiffAt ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => ‖z.2‖) (u, x) :=
      contDiffAt_snd.norm ℝ hx0
    have hr : ContDiffAt ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
        1 - smoothTransition z.1 * smoothTransition (2 - ((‖z.2‖ - 1) / η) ^ 2)) (u, x) :=
      contDiffAt_const.sub ((smoothTransition.contDiffAt.comp _ contDiffAt_fst).mul
        (smoothTransition.contDiffAt.comp _
          (contDiffAt_const.sub (((hn.sub contDiffAt_const).div_const η).pow 2))))
    exact ContDiffAt.comp (u, x)
      (g := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => squeeze z.1 z.2)
      (contDiffAt_squeeze (slide_rate_sq_le _ _) (h hx).1 (h hx).2) (hr.prodMk contDiffAt_snd)
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => |‖z.2‖ - 1|) (u, x) := by
      fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds (show 3 / 2 * η < |‖x‖ - 1| by linarith))]
      with z hz
    exact slide_of_far hη hz.le

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The motion carried over to a three-manifold by coordinates `φ`; points outside the range of
the coordinates do not move. -/
def slideMap (φ : EuclideanSpace ℝ (Fin 3) → M) (η u : ℝ) : M → M :=
  extend φ (fun x => φ (slide η u x)) id

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- In the coordinates the motion is that of `ℝ³`. -/
theorem slideMap_apply (hφ : Injective φ) (η u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    slideMap φ η u (φ x) = φ (slide η u x) := hφ.extend_apply _ _ _

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A point without coordinates near the unit sphere does not move. -/
theorem slideMap_of_far (hφ : Injective φ) (hη : 0 < η) {q : M}
    (h : ∀ x, φ x = q → 3 / 2 * η ≤ |‖x‖ - 1|) : slideMap φ η u q = q := by
  by_cases hq : ∃ x, φ x = q
  · obtain ⟨x, rfl⟩ := hq
    rw [slideMap_apply hφ, slide_of_far hη (h x rfl)]
  · exact extend_apply' _ _ _ hq

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- At the time `0` nothing has moved. -/
theorem slideMap_zero (hφ : Injective φ) (η : ℝ) (q : M) : slideMap φ η 0 q = q := by
  by_cases hq : ∃ x, φ x = q
  · obtain ⟨x, rfl⟩ := hq
    rw [slideMap_apply hφ, slide_zero]
  · exact extend_apply' _ _ _ hq

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Near a point without coordinates near the unit sphere nothing moves. -/
theorem eventually_slideMap_eq [T2Space M] (hφ : Continuous φ) (hinj : Injective φ) (hη : 0 < η)
    {q : M} (h : ∀ x, φ x = q → 2 * η ≤ |‖x‖ - 1|) (u : ℝ) :
    ∀ᶠ z : ℝ × M in 𝓝 (u, q), slideMap φ η z.1 z.2 = z.2 := by
  have hK : IsCompact {x : EuclideanSpace ℝ (Fin 3) | |‖x‖ - 1| ≤ 3 / 2 * η} := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 + 3 / 2 * η)).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun x hx => ?_
    have := (abs_le.1 (mem_ofPred.1 hx)).2
    rw [mem_closedBall_zero_iff]
    linarith
  have hq : q ∉ φ '' {x | |‖x‖ - 1| ≤ 3 / 2 * η} := by
    rintro ⟨x, hx, rfl⟩
    have := h x rfl
    have := mem_ofPred.1 hx
    linarith
  filter_upwards [continuousAt_snd.eventually
    ((hK.image hφ).isClosed.isOpen_compl.mem_nhds hq)] with z hz
  refine slideMap_of_far hinj hη fun x hx => ?_
  by_contra! hn
  exact hz ⟨x, hn.le, hx⟩

/-- A left inverse of coordinates on a three-manifold is smooth. -/
theorem contMDiffAt_of_leftInverse [IsManifold (𝓡 3) ∞ M] (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    {x : EuclideanSpace ℝ (Fin 3)} (hb : Bijective (mfderiv (𝓡 3) (𝓡 3) φ x))
    {g : M → EuclideanSpace ℝ (Fin 3)} (hg : LeftInverse g φ) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (φ x) := by
  have hm := Manifold.map_nhds_eq_of_bijective_mfderiv ((hφ x).of_le (by simp)) hb
  have he : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) (φ x)) (φ x) := contMDiffAt_extChartAt
  have h : ContDiffAt ℝ ∞ (extChartAt (𝓡 3) (φ x) ∘ φ) x := (he.comp x (hφ x)).contDiffAt
  have hc : Bijective (fderiv ℝ (extChartAt (𝓡 3) (φ x) ∘ φ) x) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x (he.mdifferentiableAt (by simp))
      ((hφ x).mdifferentiableAt (by simp))]
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (φ x))).bijective.comp hb
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      L = fderiv ℝ (extChartAt (𝓡 3) (φ x) ∘ φ) x :=
    ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 hc.1) (LinearMap.range_eq_top.2 hc.2), rfl⟩
  have hd := hL ▸ (h.differentiableAt (by simp)).hasFDerivAt
  have hs := h.hasStrictFDerivAt' hd (by simp)
  refine ((h.to_localInverse hd (by simp)).contMDiffAt.comp (φ x) he).congr_of_eventuallyEq ?_
  rw [EventuallyEq, ← hm, eventually_map]
  filter_upwards [hs.eventually_left_inverse] with y hy
  exact (hg y).trans hy.symm

/-- The motion is smooth. -/
theorem contMDiffAt_slideMap [IsManifold (𝓡 3) ∞ M] [T2Space M] (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Injective φ) (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x)) (hη : 0 < η)
    (hη' : 2 * η < 1) {q : M} (h : ∀ x, φ x = q → |‖x‖ - 1| < 2 * η → x 0 ≠ 0 ∧ x 1 ≠ 0) (u : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun z : ℝ × M => slideMap φ η z.1 z.2) (u, q) := by
  by_cases hq : ∃ x, φ x = q
  · obtain ⟨x, rfl⟩ := hq
    have hb : Bijective (mfderiv (𝓡 3) (𝓡 3) φ x) :=
      ⟨hd x, (LinearMap.injective_iff_surjective
        (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓡 3) (𝓡 3) φ x).toLinearMap)).1 (hd x)⟩
    have hm := Manifold.map_nhds_eq_of_bijective_mfderiv ((hφ x).of_le (by simp)) hb
    obtain ⟨g, hgφ⟩ := hinj.hasLeftInverse
    have hg := contMDiffAt_of_leftInverse hφ hb hgφ
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun z : ℝ × M => φ (slide η z.1 (g z.2))) (u, φ x) := by
      refine (hφ _).comp (u, φ x) ?_
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) (u, φ x)
        (g := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => slide η z.1 z.2)
        (f := fun z : ℝ × M => (z.1, g z.2)) ?_ ?_
      · simp only [hgφ x]
        exact (contDiffAt_slide hη hη' (h x rfl) u).contMDiffAt
      · exact contMDiffAt_fst.prodMk_space (hg.comp (u, φ x) contMDiffAt_snd)
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ z : ℝ × M in 𝓝 (u, φ x), z.2 ∈ range φ :=
      continuousAt_snd.eventually (by rw [← hm]; exact range_mem_map)
    filter_upwards [h2] with z hz
    obtain ⟨y, hy⟩ := hz
    rw [← hy, slideMap_apply hinj, hgφ]
  · exact contMDiffAt_snd.congr_of_eventuallyEq
      (eventually_slideMap_eq hφ.continuous hinj hη (fun x hx => (hq ⟨x, hx⟩).elim) u)

end Knot.TransverseMutation
