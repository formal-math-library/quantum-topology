/-
Balls of `ℝ⁴` which are centred at the origin near the cone over a cap.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.FurtherTheory.TreeChart.Squeeze
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Balls at caps

The centred ball of a radius `r < 1` is squeezed towards a cap, the image in its boundary of a
compact convex set of space.  It becomes a ball in the cone over any neighbourhood of the cap, and
the segments from the cap down to a slightly smaller radius keep their places.  The sides of a
plane of space give such neighbourhoods.

## Main definition and results

* `FurtherTheory.TreeChart.IsCapBall b P s r`: balls which are centred near the segments over the
  points of `P` between the radii `s` and `r`.
* `FurtherTheory.TreeChart.exists_isCapBall`: such a ball in an open cone over a cap.
* `FurtherTheory.TreeChart.exists_cones`: the open cones over the two sides of a plane.
-/

open Set Function Filter Metric Lasagna Knot
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherTheory.TreeChart

/-- The sides of a plane of space are the points over which two disjoint open cones lie. -/
theorem exists_cones (c : ℝ) : ∃ O O' : Set R4, IsOpen O ∧ IsOpen O' ∧ Disjoint O O' ∧
    (∀ t : ℝ, 0 < t → ∀ y ∈ O, t • y ∈ O) ∧ (∀ t : ℝ, 0 < t → ∀ y ∈ O', t • y ∈ O') ∧
    (∀ x : Space, x 0 < c → (stereoInv x : R4) ∈ O) ∧
    ∀ x : Space, c < x 0 → (stereoInv x : R4) ∈ O' := by
  set f : R4 → ℝ := fun y => y 0 - c * (‖y‖ - y 3) with hf
  have hfc : Continuous f := by fun_prop
  have hs : ∀ t : ℝ, 0 < t → ∀ y : R4, f (t • y) = t * f y := fun t ht y => by
    simp only [hf, norm_smul, Real.norm_of_nonneg ht.le, PiLp.smul_apply, smul_eq_mul]
    ring
  have hx : ∀ x : Space, f (stereoInv x) = 2 / (‖x‖ ^ 2 + 1) * (x 0 - c) := fun x => by
    have hp : 0 < ‖x‖ ^ 2 + 1 := by positivity
    simp only [hf, norm_eq_of_mem_sphere]
    simp [stereoInv_apply]
    field_simp
    ring
  have hx0 : ∀ x : Space, 0 < 2 / (‖x‖ ^ 2 + 1) := fun x => by positivity
  refine ⟨f ⁻¹' Iio 0, f ⁻¹' Ioi 0, isOpen_Iio.preimage hfc, isOpen_Ioi.preimage hfc,
    Ioi_disjoint_Iio_same.symm.preimage f, fun t ht y hy => ?_, fun t ht y hy => ?_,
    fun x hxc => ?_, fun x hxc => ?_⟩ <;> rw [mem_preimage]
  · exact hs t ht y ▸ mul_neg_of_pos_of_neg ht hy
  · exact hs t ht y ▸ mul_pos ht hy
  · exact hx x ▸ mul_neg_of_pos_of_neg (hx0 x) (sub_neg.2 hxc)
  · exact hx x ▸ mul_pos (hx0 x) (sub_pos.2 hxc)

/-- The ball `b` lies within the radius `r`, and it is the centred ball of this radius near the
segments over the points of `P` which it carries to the radii between `s` and `r`. -/
structure IsCapBall (b : Ball (Manifold.Orientation.euclidean 4)) (P : Set (sphere (0 : R4) 1))
    (s r : ℝ) : Prop where
  pos : 0 < s
  lt : s < r
  lt_one : r < 1
  injective : Injective b.toFun
  norm_le : ∀ y ∈ b.image, ‖y‖ ≤ r
  eventuallyEq : ∀ p ∈ P, ∀ t ∈ Icc (s / r) 1, b.toFun =ᶠ[𝓝 (t • (p : R4))] fun y => r • y

/-- **A ball at a cap**, in a given open cone over it. -/
theorem exists_isCapBall {Q : Set Space} (hQ : IsCompact Q) (hv : Convex ℝ Q) (hne : Q.Nonempty)
    {O : Set R4} (hO : IsOpen O) (hcone : ∀ t : ℝ, 0 < t → ∀ y ∈ O, t • y ∈ O)
    (hQO : ∀ x ∈ Q, (stereoInv x : R4) ∈ O) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ (b : Ball (Manifold.Orientation.euclidean 4)) (r : ℝ),
      IsCapBall b (stereoInv '' Q) s r ∧ b.image ⊆ O := by
  obtain ⟨W, hW, hQW, hJ⟩ := exists_supportedFamily_squeeze hQ hv hne hO hQO
  obtain ⟨Θ, hΘ, hΘW, hΘO⟩ := hJ 1 one_pos
  -- the segments lie in the fixed set down to some radius
  have hc : Continuous fun q : ℝ × Space => q.1 • (stereoInv q.2 : R4) :=
    continuous_fst.smul (continuous_subtype_val.comp (continuous_stereoInv.comp continuous_snd))
  obtain ⟨a, ⟨hsa, ha1⟩, haW⟩ := exists_Ioc_subset_of_mem_nhds'
    (hQ.eventually_forall_of_forall_eventually (x₀ := (1 : ℝ))
      (P := fun t x => t • (stereoInv x : R4) ∈ W) fun x hx =>
      (hW.preimage hc).mem_nhds (by simpa using hQW x hx)) hs1
  have ha : 0 < a := hs.trans_le hsa
  obtain ⟨r, hsr, hr⟩ := exists_between
    (lt_min hs1 ((lt_div_iff₀ ha).2 (mul_lt_of_lt_one_right hs ha1)))
  obtain ⟨hr1, hra⟩ := lt_min_iff.1 hr
  have hr0 : 0 < r := hs.trans hsr
  have hi : Injective fun y => r • Θ 1 y :=
    (smul_right_injective R4 hr0.ne').comp (hΘ.bijective 1).1
  have hd : ∀ x, fderiv ℝ (fun y => r • Θ 1 y) x = r • fderiv ℝ (Θ 1) x := fun x =>
    fderiv_const_smul (((hΘ.contDiff 1).differentiable (by simp)) x) r
  obtain ⟨b, hb⟩ := Ball.standard.exists_image (o' := Manifold.Orientation.euclidean 4)
    isOpen_univ (subset_univ _) ((hΘ.contDiff 1).const_smul r).contMDiff.contMDiffOn hi.injOn
    (fun x _ _ => Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (mfderiv_eq_fderiv.trans (hd x)) (by
        rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
        exact mul_pos (pow_pos hr0 _) (hΘ.det_fderiv_pos 1 x)))
    fun x _ _ => BoundarylessManifold.isInteriorPoint
  have hb' : ∀ y, b.toFun y = r • Θ 1 y := fun y => congrFun hb y
  refine ⟨b, r, ⟨hs, hsr, hr1, hb ▸ hi, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hb', norm_smul, Real.norm_of_nonneg hr0.le]
    exact mul_le_of_le_one_right hr0.le (hΘO y hy).2
  · rintro _ ⟨x, hx, rfl⟩ t ht
    filter_upwards [hW.mem_nhds (haW ⟨((lt_div_iff₀ hr0).2
      ((lt_div_iff₀' ha).1 hra)).trans_le ht.1, ht.2⟩ x hx)] with y hy
    rw [hb', hΘW 1 y hy]
  · rintro _ ⟨y, hy, rfl⟩
    exact hb' y ▸ hcone r hr0 _ (hΘO y hy).1

/-- The differential of a map which is a dilation near a point. -/
theorem tangentMap_of_eventuallyEq_smul {f : R4 → R4} {r : ℝ} {x : R4}
    (h : f =ᶠ[𝓝 x] fun y => r • y) (u : R4) :
    tangentMap (𝓡 4) (𝓡 4) f ⟨x, u⟩ = ⟨r • x, r • u⟩ := by
  rw [tangentMap_euclidean_apply]
  refine Bundle.TotalSpace.ext h.eq_of_nhds (heq_of_eq ?_)
  exact DFunLike.congr_fun (h.fderiv_eq.trans ((hasFDerivAt_id x).const_smul r).fderiv) u

/-- A point of the segment over a point of the unit sphere has its parameter as its norm. -/
theorem norm_smul_sphere (p : sphere (0 : R4) 1) {t : ℝ} (ht : 0 ≤ t) : ‖t • (p : R4)‖ = t := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht]

namespace IsCapBall

variable {b : Ball (Manifold.Orientation.euclidean 4)} {P : Set (sphere (0 : R4) 1)} {s r t : ℝ}
  {p : sphere (0 : R4) 1} (h : IsCapBall b P s r) (hp : p ∈ P)

include h

/-- The radius is positive. -/
theorem radius_pos : 0 < r := h.pos.trans h.lt

/-- The parameters of the segments are less than `1` at their lower ends. -/
theorem div_lt_one : s / r < 1 := (_root_.div_lt_one h.radius_pos).2 h.lt

include hp

/-- The ball is centred near the points of `P`. -/
theorem eventuallyEq_one : b.toFun =ᶠ[𝓝 (p : R4)] fun y => r • y := by
  simpa using h.eventuallyEq p hp 1 ⟨h.div_lt_one.le, le_rfl⟩

/-- The points of the segments. -/
theorem toFun_smul (ht : t ∈ Icc (s / r) 1) : b.toFun (t • (p : R4)) = (r * t) • (p : R4) := by
  rw [(h.eventuallyEq p hp t ht).eq_of_nhds, smul_smul]

/-- The points of the segments, by their radii. -/
theorem toFun_div_smul (ht : t ∈ Icc s r) : b.toFun ((t / r) • (p : R4)) = t • (p : R4) := by
  rw [h.toFun_smul hp ⟨div_le_div_of_nonneg_right ht.1 h.radius_pos.le,
    (div_le_one h.radius_pos).2 ht.2⟩, mul_div_cancel₀ _ h.radius_pos.ne']

/-- The points over `P` in the ball are those up to the radius `r`. -/
theorem smul_mem_image_iff (ht : s ≤ t) : t • (p : R4) ∈ b.image ↔ t ≤ r := by
  have ht0 := h.pos.le.trans ht
  refine ⟨fun hy => norm_smul_sphere p ht0 ▸ h.norm_le _ hy, fun htr => ?_⟩
  rw [← h.toFun_div_smul hp ⟨ht, htr⟩]
  refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_)
  rw [norm_smul_sphere p (div_nonneg ht0 h.radius_pos.le)]
  exact (div_le_one h.radius_pos).2 htr

/-- The points over `P` in the interior of the ball are those below the radius `r`. -/
theorem smul_mem_image_ball_iff (ht : s ≤ t) :
    t • (p : R4) ∈ b.toFun '' ball 0 1 ↔ t < r := by
  have key : t ≤ r → (t • (p : R4) ∈ b.toFun '' ball 0 1 ↔ t < r) := fun htr => by
    rw [← h.toFun_div_smul hp ⟨ht, htr⟩, h.injective.mem_set_image, mem_ball_zero_iff,
      norm_smul_sphere p (div_nonneg (h.pos.le.trans ht) h.radius_pos.le),
      _root_.div_lt_one h.radius_pos]
  exact ⟨fun hy => (key ((h.smul_mem_image_iff hp ht).1
    (image_mono ball_subset_closedBall hy))).1 hy, fun htr => (key htr.le).2 htr⟩

/-- The differential of the ball along the segments. -/
theorem tangentMap_smul (ht : t ∈ Icc (s / r) 1) (u : R4) :
    tangentMap (𝓡 4) (𝓡 4) b.toFun ⟨t • (p : R4), u⟩ = ⟨(r * t) • (p : R4), r • u⟩ := by
  rw [tangentMap_of_eventuallyEq_smul (h.eventuallyEq p hp t ht), smul_smul]

omit hp in
/-- The tangent vectors of the sphere of the ball. -/
theorem tangentMap_sphereMap {v : TangentBundle (𝓡 3) (sphere (0 : R4) 1)} (hv : v.proj ∈ P) :
    tangentMap (𝓡 3) (𝓡 4) b.sphereMap v = ⟨r • (v.proj : R4), r • sphereVec v⟩ := by
  have : Fact (Module.finrank ℝ R4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [show b.sphereMap = b.toFun ∘ Subtype.val from rfl, tangentMap_comp_at v
    (b.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
    ((contMDiff_coe_sphere (E := R4) (n := 3) (m := ∞)).mdifferentiableAt (by simp))]
  exact tangentMap_of_eventuallyEq_smul (h.eventuallyEq_one hv) (sphereVec v)

end IsCapBall

end FurtherTheory.TreeChart

end
