/-
Two balls of a lasagna diagram that touch the outer sphere in disjoint caps.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.FurtherTheory.TreeChart.Recapped
import Canon.Lemmas.FurtherTheory.TreeChart.SideChart
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.Twist.Base.SplitCentre

/-!
# The product of foam homology from a radial row of two balls

A diagram of two balls on the two sides of the plane `x₀ = 0` which is seen in a chart of the ball
near the product of caps with an interval has the value of the straight split diagram of the same
links: that diagram is seen in another such chart, with the same top.  Radial rows of two balls are
an example.

## Main definition and results

* `FurtherTheory.TreeChart.IsCollaredPair D K U Φ`: diagrams of two balls seen in a chart.
* `FurtherTheory.TreeChart.exists_isStraightSplit`: the straight split diagram.
* `FurtherTheory.TreeChart.eval_pair_of_isSplitUnion`: such a row multiplies as foams side by side.
-/

open Set Function Filter Metric Knot GlFoam FoamCat Lasagna
open scoped ContDiff Topology Manifold DirectSum InnerProductSpace

noncomputable section

namespace FurtherTheory.TreeChart

/-! ### Straight segments to the sphere -/

/-- The segments from the spheres of radius `r b` about `c b` to the unit sphere. -/
private def ray (c : R4) (r : ℝ) (q : R3 × ℝ) : R4 :=
  (1 - q.2) • c + ((1 - q.2) * r + q.2) • (stereoInv q.1 : R4)

private theorem contDiff_ray (c : R4) (r : ℝ) : ContDiff ℝ ∞ (ray c r) :=
  ((contDiff_const.sub contDiff_snd).smul contDiff_const).add
    ((((contDiff_const.sub contDiff_snd).mul contDiff_const).add contDiff_snd).smul
      (contDiff_coe_stereoInv.comp contDiff_fst))

private theorem fderiv_ray (c : R4) (r : ℝ) (q w : R3 × ℝ) :
    fderiv ℝ (ray c r) q w = w.2 • ((1 - r) • (stereoInv q.1 : R4) - c) +
      ((1 - q.2) * r + q.2) • fderiv ℝ (fun x : R3 => (stereoInv x : R4)) q.1 w.1 := by
  have h1 : HasFDerivAt (fun q : R3 × ℝ => 1 - q.2) (-ContinuousLinearMap.snd ℝ R3 ℝ) q :=
    hasFDerivAt_snd.const_sub 1
  have h2 : HasFDerivAt (fun q : R3 × ℝ => (stereoInv q.1 : R4))
      ((fderiv ℝ (fun x : R3 => (stereoInv x : R4)) q.1).comp (ContinuousLinearMap.fst ℝ R3 ℝ)) q :=
    (contDiff_coe_stereoInv.differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst
  have h : HasFDerivAt (ray c r) _ q :=
    (h1.smul_const c).add (((h1.mul_const r).add hasFDerivAt_snd).smul h2)
  rw [h.fderiv]
  simp
  module

variable {c : R4} {r : ℝ}

private theorem radius_pos (hr : 0 < r) (hc : ‖c‖ + r < 1) {t : ℝ} (ht : 0 ≤ t) :
    0 < (1 - t) * r + t := by
  nlinarith [norm_nonneg c, mul_nonneg ht (by linarith [norm_nonneg c] : 0 ≤ 1 - r)]

/-- The spheres are nested. -/
private theorem eq_of_ray_eq (hr : 0 < r) (hc : ‖c‖ + r < 1) {q q' : R3 × ℝ}
    (hq : q.2 ∈ Icc (0 : ℝ) 1) (hq' : q'.2 ∈ Icc (0 : ℝ) 1) (h : ray c r q = ray c r q') :
    q = q' := by
  have key : ∀ q q' : R3 × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → q'.2 ∈ Icc (0 : ℝ) 1 →
      ray c r q = ray c r q' → ¬ q.2 < q'.2 := fun q q' hq hq' h hlt => by
    have e : ((1 - q'.2) * r + q'.2) • (stereoInv q'.1 : R4) =
        (q'.2 - q.2) • c + ((1 - q.2) * r + q.2) • (stereoInv q.1 : R4) := by
      have h' := h
      simp only [ray] at h'
      rw [← sub_eq_iff_eq_add'] at h'
      rw [← h']
      module
    have h1 := congrArg norm e
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one] at h1
    have h2 := norm_add_le ((q'.2 - q.2) • c) (((1 - q.2) * r + q.2) • (stereoInv q.1 : R4))
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one] at h2
    have h3 := (radius_pos hr hc hq.1).le
    have h4 := (radius_pos hr hc hq'.1).le
    rw [Real.norm_of_nonneg h4] at h1
    rw [Real.norm_of_nonneg h3, Real.norm_of_nonneg (by linarith : 0 ≤ q'.2 - q.2), ← h1] at h2
    nlinarith
  have h2 : q.2 = q'.2 := le_antisymm (not_lt.1 (key q' q hq' hq h.symm))
    (not_lt.1 (key q q' hq hq' h))
  refine Prod.ext (stereoInv_injective (Subtype.ext ?_)) h2
  simp only [ray, h2] at h
  exact smul_right_injective _ (radius_pos hr hc hq'.1).ne' (add_left_cancel h)

private theorem bijective_fderiv_ray (hr : 0 < r) (hc : ‖c‖ + r < 1) {q : R3 × ℝ}
    (hq : q.2 ∈ Icc (0 : ℝ) 1) : Bijective (fderiv ℝ (ray c r) q) := by
  have h3 := radius_pos hr hc hq.1
  have hinj : Injective (fderiv ℝ (ray c r) q) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [fderiv_ray] at hw
    have h1 := congrArg (fun v => ⟪(stereoInv q.1 : R4), v⟫_ℝ) hw
    simp only [inner_add_right, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, inner_stereoInv_fderiv, inner_zero_right] at h1
    have h2 := real_inner_le_norm (stereoInv q.1 : R4) c
    rw [norm_eq_of_mem_sphere, one_mul] at h2
    have h4 : w.2 = 0 := by
      have : w.2 * (1 - r - ⟪(stereoInv q.1 : R4), c⟫_ℝ) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    rw [h4, zero_smul, zero_add] at hw
    have h5 := (smul_eq_zero.1 hw).resolve_left h3.ne'
    exact Prod.ext (fderiv_coe_stereoInv_injective q.1 (h5.trans (map_zero _).symm)) h4
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (ray c r) q : R3 × ℝ →ₗ[ℝ] R4)) (by simp)).1 hinj⟩

private theorem norm_ray_lt (hr : 0 < r) (hc : ‖c‖ + r < 1) {q : R3 × ℝ}
    (hq : q.2 ∈ Ico (0 : ℝ) 1) : ‖ray c r q‖ < 1 := by
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (by linarith [hq.2] : 0 ≤ 1 - q.2),
    Real.norm_of_nonneg (radius_pos hr hc hq.1).le]
  nlinarith [hq.2]

/-- The segments on both sides of the plane `x₀ = 0`. -/
private def rays (c : Bool → R4) (r : Bool → ℝ) (q : R3 × ℝ) : R4 :=
  ray (c (side q.1)) (r (side q.1)) q

private theorem inSplitHemisphere_rays {c : Bool → R4} {r : Bool → ℝ} (hr : ∀ b, 0 < r b)
    (hc : ∀ b, ‖c b‖ + r b < 1) (h0 : ∀ b, 0 ≤ ⟪splitCentre b, c b⟫_ℝ) {q : R3 × ℝ}
    (hq : q.1 0 ≠ 0) (hq' : q.2 ∈ Icc (0 : ℝ) 1) : InSplitHemisphere (side q.1) (rays c r q) := by
  rw [InSplitHemisphere, rays, ray, inner_add_right, inner_smul_right, inner_smul_right]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hq'.2]) (h0 _))
    (mul_pos (radius_pos (hr _) (hc _) hq'.1) (inSplitHemisphere_stereoInv hq))

private theorem isCollarChart_rays {Q : Set R3} (hQ : IsCompact Q) (hQ0 : ∀ x ∈ Q, x 0 ≠ 0)
    {c : Bool → R4} {r : Bool → ℝ} (hr : ∀ b, 0 < r b) (hc : ∀ b, ‖c b‖ + r b < 1)
    (h0 : ∀ b, 0 ≤ ⟪splitCentre b, c b⟫_ℝ) :
    IsCollarChart Q {q | q.1 0 ≠ 0} (rays c r) :=
  isCollarChart_of_sides hQ hQ0 (fun b => contDiff_ray (c b) (r b))
    (fun b _ hq _ hq' => eq_of_ray_eq (hr b) (hc b) hq.2 hq'.2)
    (fun b _ => bijective_fderiv_ray (hr b) (hc b)) (fun b x => by simp [ray])
    (fun b x t ht => norm_ray_lt (hr b) (hc b) (q := (x, t)) ht)
    fun _ hq => inSplitHemisphere_rays hr hc h0 hq

/-! ### The straight split diagram -/

/-- A straight segment leaves its ball at once. -/
private theorem eq_zero_of_mem_ball {c p : R4} (hc : ‖c‖ = 1 / 2) (hp : ‖p‖ = 1)
    (hcp : 0 < ⟪c, p⟫_ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ‖(1 - t) • (c + (1 / 4 : ℝ) • p) + t • p - c‖ ≤ 1 / 4) : t = 0 := by
  have e : (1 - t) • (c + (1 / 4 : ℝ) • p) + t • p - c = ((1 + 3 * t) / 4) • p - t • c := by module
  have h1 : ‖(1 - t) • (c + (1 / 4 : ℝ) • p) + t • p - c‖ ^ 2 =
      ((1 + 3 * t) / 4) ^ 2 - 2 * ((1 + 3 * t) / 4 * (t * ⟪c, p⟫_ℝ)) + (t / 2) ^ 2 := by
    rw [e, norm_sub_sq_real, norm_smul, norm_smul, hp, hc, inner_smul_left, inner_smul_right,
      real_inner_comm]
    simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_pow, conj_trivial]
    ring
  have h2 : ⟪c, p⟫_ℝ ≤ 1 / 2 := by
    have := real_inner_le_norm c p
    rwa [hp, hc, mul_one] at this
  have h3 : ‖(1 - t) • (c + (1 / 4 : ℝ) • p) + t • p - c‖ ^ 2 ≤ (1 / 4) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [h1] at h3
  have h4 : (1 + 3 * t) / 4 * (t * ⟪c, p⟫_ℝ) ≤ (1 + 3 * t) / 4 * (t * (1 / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 ht.1) (by linarith [ht.1])
  nlinarith [ht.1]

variable {N : ℕ} {k : Type} [CommRing k] {A : Theory.{0} k N}

/-- The diagram `D` of two balls is **collared** by the chart `Φ`.  Convex sets `K b` on the two
sides of the plane `x₀ = 0` hold its links; near them its spheres are the bottom of `Φ` and the
outer sphere is the top; and its surface lies over the links. -/
structure IsCollaredPair {L : Bool → SphereLink} {T : SphereLink} (D : Lasagna.Diagram L T)
    (K : Bool → Set Space) (U : Set (R3 × ℝ)) (Φ : R3 × ℝ → R4) : Prop where
  isCompact : ∀ b, IsCompact (K b)
  convex : ∀ b, Convex ℝ (K b)
  nonempty : ∀ b, (K b).Nonempty
  mem : ∀ b, ∀ p ∈ (L b).carrier, ∃ x ∈ K b, stereoInv x = p
  neg : ∀ x ∈ K false, x 0 < 0
  pos : ∀ x ∈ K true, 0 < x 0
  chart : IsCollarChart (K false ∪ K true) U Φ
  top : ∀ᶠ x in 𝓝ˢ (K false ∪ K true), Φ (x, 1) = stereoInv x
  cap : ∀ b, ∀ᶠ x in 𝓝ˢ (K b), (D.ball b).sphereMap (stereoInv x) = Φ (x, 0)
  carrier : D.surface.carrier =
    {y | ∃ b x, stereoInv x ∈ (L b).carrier ∧ ∃ t ∈ Icc (0 : ℝ) 1, y = Φ (x, t)}

/-- **A collared pair of balls straightened.** -/
theorem exists_isStraightSplit (A : Theory.{0} k N) {L : Bool → SphereLink} {T : SphereLink}
    {D : Lasagna.Diagram L T} {K : Bool → Set Space} {U : Set (R3 × ℝ)} {Φ : R3 × ℝ → R4}
    (h : IsCollaredPair D K U Φ) :
    ∃ E : Lasagna.Diagram L T, IsStraightSplit E ∧
      ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)),
        DirectSum.of (fun p => A.space T p) (E.surface.degree N d) (A.evaluate E d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  have hside : ∀ b, ∀ x ∈ K b, x 0 ≠ 0 ∧ side x = b := fun b x hx => by
    cases b
    · exact ⟨(h.neg x hx).ne, side_of_neg (h.neg x hx)⟩
    · exact ⟨(h.pos x hx).ne', side_of_pos (h.pos x hx)⟩
  have hQ0 : ∀ x ∈ K false ∪ K true, x 0 ≠ 0 := by
    rintro x (hx | hx)
    exacts [(hside _ x hx).1, (hside _ x hx).1]
  have hKQ : ∀ b, K b ⊆ K false ∪ K true := fun b => by
    cases b
    exacts [subset_union_left, subset_union_right]
  have hmem : ∀ b x, stereoInv x ∈ (L b).carrier → x ∈ K b := fun b x hx => by
    obtain ⟨y, hy, e⟩ := h.mem b _ hx
    exact stereoInv_injective e ▸ hy
  have hL : ∀ b, ∀ p ∈ (L b).carrier, InSplitHemisphere b p := fun b p hp => by
    obtain ⟨x, hx, rfl⟩ := h.mem b p hp
    have := inSplitHemisphere_stereoInv (hside b x hx).1
    rwa [(hside b x hx).2] at this
  -- the diagram is moved to straight segments
  obtain ⟨Θ, hΘ, hfix, hag⟩ := h.chart.exists_supportedFamily
    (isCollarChart_rays (c := splitCentre) (r := fun _ => 1 / 4) h.chart.isCompact hQ0 (by norm_num)
      (fun b => by rw [norm_splitCentre]; norm_num) fun b => real_inner_self_nonneg)
    (h.top.mono fun x hx => hx.trans (by simp [rays, ray]))
  rw [eventually_nhdsSet_iff_forall] at hag
  obtain ⟨D₁, hD₁, -, hv₁⟩ := exists_moved A D hΘ hfix
  have hray : ∀ b, ∀ x ∈ K b, ∀ t ∈ Icc (0 : ℝ) 1, Θ 1 (Φ (x, t)) =
        (1 - t) • (splitCentre b + (1 / 4 : ℝ) • (stereoInv x : R4)) + t • (stereoInv x : R4) :=
    fun b x hx t ht => by
      rw [(hag (x, t) ⟨hKQ b hx, ht⟩).self_of_nhds]
      simp only [rays, ray, (hside b x hx).2]
      module
  have hcar : D₁.surface.carrier = {x | ∃ b, ∃ p ∈ (L b).carrier,
      x ∈ segment ℝ (splitCentre b + (1 / 4 : ℝ) • (p : R4)) (p : R4)} := by
    rw [← hD₁.2.1, h.carrier]
    ext y
    constructor
    · rintro ⟨_, ⟨b, x, hx, t, ht, rfl⟩, rfl⟩
      exact ⟨b, _, hx, _, _, sub_nonneg.2 ht.2, ht.1, by ring, (hray b x (hmem b x hx) t ht).symm⟩
    · rintro ⟨b, p, hp, a, t, ha, ht, hat, rfl⟩
      obtain ⟨x, hx, rfl⟩ := h.mem b p hp
      obtain rfl : a = 1 - t := by linarith
      exact ⟨_, ⟨b, x, hp, t, ⟨ht, by linarith⟩, rfl⟩, hray b x hx t ⟨ht, by linarith⟩⟩
  have hcap : ∀ b, ∀ᶠ x in 𝓝ˢ (K b), (D₁.ball b).sphereMap (stereoInv x) =
      splitCentre b + (1 / 4 : ℝ) • (stereoInv x : R4) := fun b => by
    have hc := h.cap b
    rw [eventually_nhdsSet_iff_forall] at hc ⊢
    intro x hx
    have h1 : ∀ᶠ y : R3 in 𝓝 x, Θ 1 (Φ (y, 0)) = rays splitCentre (fun _ => 1 / 4) (y, 0) :=
      (Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually (hag (x, 0) ⟨hKQ b hx, by simp⟩)
    filter_upwards [hc x hx, h1, eventually_side (hside b x hx).1] with y hy h1 h2
    rw [(hside b x hx).2] at h2
    simp only [rays, ray, h2, sub_zero, one_mul, one_smul, add_zero] at h1
    rw [← h1, ← hy]
    exact hD₁.1 b _ (sphere_subset_closedBall (stereoInv y).2)
  -- its balls are squeezed to their sides
  have hO : ∀ b, IsOpen {y : R4 | InSplitHemisphere b y} := fun b =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  obtain ⟨D₂, hS₂, hi₂, hW₂, hv₂⟩ := exists_squeezed A D₁ h.isCompact h.convex h.nonempty h.mem hO
    fun b x hx => by
      rw [(eventually_nhdsSet_iff_forall.1 (hcap b) x hx).self_of_nhds]
      exact inSplitHemisphere_of_mem_ball (norm_eq_of_mem_sphere _).le
  have hcap₂ : ∀ b, ∀ᶠ x in 𝓝ˢ (K b), splitCentre b + (1 / 4 : ℝ) • (stereoInv x : R4) =
      (D₂.ball b).sphereMap (stereoInv x) := fun b => by
    obtain ⟨W, hW, hKW, hWe⟩ := hW₂ b
    have h1 : ∀ᶠ x in 𝓝ˢ (K b), (stereoInv x : R4) ∈ W :=
      (hW.preimage (continuous_subtype_val.comp continuous_stereoInv)).mem_nhdsSet.2 hKW
    filter_upwards [hcap b, h1] with x hx hxW
    exact hx.symm.trans (hWe ⟨hxW, sphere_subset_closedBall (stereoInv x).2⟩).symm
  -- and replaced by round balls
  let c : ∀ b, Ball (Manifold.Orientation.euclidean 4) := fun b =>
    Ball.affine (splitCentre b) (1 / 4) (by norm_num)
  have hc : ∀ b, ∀ y ∈ (c b).image, InSplitHemisphere b y ∧ ‖y - splitCentre b‖ ≤ 1 / 4 := by
    rintro b _ ⟨q, hq, rfl⟩
    have hq' := mem_closedBall_zero_iff.1 hq
    refine ⟨inSplitHemisphere_of_mem_ball hq', ?_⟩
    show ‖splitCentre b + (1 / 4 : ℝ) • q - splitCentre b‖ ≤ 1 / 4
    rw [add_sub_cancel_left, norm_smul]
    norm_num
    linarith
  have hc1 : ∀ b, (c b).image ⊆ ball 0 1 := fun b y hy => by
    rw [mem_ball_zero_iff, ← sub_add_cancel y (splitCentre b)]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_splitCentre]
    linarith [(hc b y hy).2]
  have hcS : ∀ b, D₁.surface.carrier ∩ (c b).image = (c b).sphereMap '' (L b).carrier := fun b => by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hyc⟩
      rw [hcar] at hy
      obtain ⟨i, p, hp, a, t, ha, ht, hat, rfl⟩ := hy
      obtain rfl : a = 1 - t := by linarith
      have hpi := hL i p hp
      have hside : InSplitHemisphere i ((1 - t) • (splitCentre i + (1 / 4 : ℝ) • (p : R4)) +
          t • (p : R4)) := by
        have h1 := inSplitHemisphere_of_mem_ball (b := i) (norm_eq_of_mem_sphere p).le
        rw [InSplitHemisphere] at hpi h1 ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        rcases ht.eq_or_lt with rfl | ht
        · simpa using h1
        · exact add_pos_of_nonneg_of_pos (mul_nonneg ha h1.le) (mul_pos ht hpi)
      obtain rfl := eq_of_inSplitHemisphere hside (hc b _ hyc).1
      obtain rfl := eq_zero_of_mem_ball (norm_splitCentre i) (norm_eq_of_mem_sphere p) hpi
        ⟨ht, by linarith⟩ (hc i _ hyc).2
      exact ⟨p, hp, by simp [c, Ball.sphereMap, Ball.affine]⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨?_, mem_image_of_mem _ (sphere_subset_closedBall p.2)⟩
      rw [hcar]
      exact ⟨b, p, hp, left_mem_segment ℝ _ _⟩
  have hdis : ∀ b (B : Set R4), B ⊆ {y | InSplitHemisphere (!b) y} → Disjoint B (c b).image :=
    fun b B hB => disjoint_left.2 fun y hy hyc => by
      have := eq_of_inSplitHemisphere (hB hy) (hc b y hyc).1
      cases b <;> simp at this
  obtain ⟨D₃, hS₃, hb₃, ho₃, hv₃⟩ := exists_recapped A D₂ false (h.isCompact _) (h.convex _)
    (h.nonempty _) (h.mem _) (c false) (hcap₂ false) (hc1 _) (fun j hj => hdis _ _ (by
      rw [Bool.eq_true_of_not_eq_false hj]
      exact (hi₂ true).trans inter_subset_right)) (hS₂ ▸ hcS false)
  obtain ⟨D₄, hS₄, hb₄, ho₄, hv₄⟩ := exists_recapped A D₃ true (h.isCompact _) (h.convex _)
    (h.nonempty _) (h.mem _) (c true) (by rw [ho₃ true (by simp)]; exact hcap₂ true) (hc1 _)
    (fun j hj => hdis _ _ (by
      rw [Bool.eq_false_of_not_eq_true hj, hb₃]
      exact fun y hy => (hc false y hy).1)) (hS₃ ▸ hS₂ ▸ hcS true)
  refine ⟨D₄, ⟨fun b p _ => ?_, by rw [hS₄, hS₃, hS₂, hcar]⟩, fun d v => by
    rw [hv₄, hv₃, hv₂, hv₁]⟩
  cases b
  · rw [ho₄ false (by simp), hb₃]
    rfl
  · rw [hb₄]
    rfl

/-- A radial row of two balls on the two sides is a collared pair. -/
theorem IsRadialRow.isCollaredPair {L : Bool → SphereLink} {T : SphereLink}
    {D : Lasagna.Diagram L T} {K : Bool → Set Space} {s : Bool → ℝ} (h : IsRadialRow D K s)
    (hK : ∀ x ∈ K false, x 0 < 0) (hK' : ∀ x ∈ K true, 0 < x 0) :
    IsCollaredPair D K {q | q.1 0 ≠ 0} (rays (fun _ => 0) s) := by
  have hside : ∀ b, ∀ x ∈ K b, x 0 ≠ 0 ∧ side x = b := fun b x hx => by
    cases b
    · exact ⟨(hK x hx).ne, side_of_neg (hK x hx)⟩
    · exact ⟨(hK' x hx).ne', side_of_pos (hK' x hx)⟩
  have hray : ∀ b, ∀ x ∈ K b, ∀ t : ℝ, rays (fun _ => 0) s (x, t) =
      ((1 - t) * s b + t) • (stereoInv x : R4) := fun b x hx t => by
    simp [rays, ray, (hside b x hx).2]
  refine ⟨h.isCompact, h.convex, h.nonempty, h.mem, hK, hK', isCollarChart_rays
    ((h.isCompact _).union (h.isCompact _)) ?_ (fun b => by linarith [h.half_lt b])
    (by simpa using h.lt_one) (by simp), Eventually.of_forall fun x => by simp [rays, ray],
    fun b => ?_, ?_⟩
  · rintro x (hx | hx)
    exacts [(hside _ x hx).1, (hside _ x hx).1]
  · have hc := h.cap b
    rw [eventually_nhdsSet_iff_forall] at hc ⊢
    intro x hx
    filter_upwards [hc x hx, eventually_side (hside b x hx).1] with y hy h2
    rw [hy]
    simp [rays, ray, h2, (hside b x hx).2]
  · rw [h.carrier]
    ext y
    constructor
    · rintro ⟨b, p, hp, t, ht, rfl⟩
      obtain ⟨x, hx, rfl⟩ := h.mem b p hp
      have h1 : 0 < 1 - s b := sub_pos.2 (h.lt_one b)
      refine ⟨b, x, hp, (t - s b) / (1 - s b), ⟨div_nonneg (sub_nonneg.2 ht.1) h1.le,
        (div_le_one h1).2 (by linarith [ht.2])⟩, ?_⟩
      rw [hray b x hx]
      congr 1
      field_simp
      ring
    · rintro ⟨b, x, hp, t, ht, rfl⟩
      obtain ⟨x', hx, e⟩ := h.mem b _ hp
      obtain rfl := stereoInv_injective e
      have h1 : 0 < 1 - s b := sub_pos.2 (h.lt_one b)
      exact ⟨b, _, hp, (1 - t) * s b + t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩,
        hray b x' hx t⟩

/-- A straight split diagram with links on the two sides is a collared pair. -/
theorem isCollaredPair_of_isStraightSplit {L : Bool → SphereLink} {T : SphereLink}
    {E : Lasagna.Diagram L T} (hE : IsStraightSplit E) {K : Bool → Set Space}
    (hKc : ∀ b, IsCompact (K b)) (hKv : ∀ b, Convex ℝ (K b)) (hKn : ∀ b, (K b).Nonempty)
    (hL : ∀ b, ∀ p ∈ (L b).carrier, ∃ x ∈ K b, stereoInv x = p)
    (hK : ∀ x ∈ K false, x 0 < 0) (hK' : ∀ x ∈ K true, 0 < x 0) :
    IsCollaredPair E K {q | q.1 0 ≠ 0} (rays splitCentre fun _ => 1 / 4) := by
  have hside : ∀ b, ∀ x ∈ K b, x 0 ≠ 0 ∧ side x = b := fun b x hx => by
    cases b
    · exact ⟨(hK x hx).ne, side_of_neg (hK x hx)⟩
    · exact ⟨(hK' x hx).ne', side_of_pos (hK' x hx)⟩
  refine ⟨hKc, hKv, hKn, hL, hK, hK', isCollarChart_rays ((hKc _).union (hKc _)) ?_
    (by norm_num) (fun b => by rw [norm_splitCentre]; norm_num) fun b => real_inner_self_nonneg,
    Eventually.of_forall fun x => by simp [rays, ray], fun b => ?_, ?_⟩
  · rintro x (hx | hx)
    exacts [(hside _ x hx).1, (hside _ x hx).1]
  · rw [eventually_nhdsSet_iff_forall]
    intro x hx
    filter_upwards [eventually_side (hside b x hx).1] with y hy
    refine (hE.1 b _ (sphere_subset_closedBall (stereoInv y).2)).trans ?_
    simp [rays, ray, hy, (hside b x hx).2]
  · rw [hE.2]
    ext y
    have hray : ∀ b, ∀ x ∈ K b, ∀ t : ℝ, rays splitCentre (fun _ => 1 / 4) (x, t) =
        (1 - t) • (splitCentre b + (1 / 4 : ℝ) • (stereoInv x : R4)) + t • (stereoInv x : R4) :=
      fun b x hx t => by
        simp only [rays, ray, (hside b x hx).2]
        module
    constructor
    · rintro ⟨b, p, hp, a, t, ha, ht, hat, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hL b p hp
      obtain rfl : a = 1 - t := by linarith
      exact ⟨b, x, hp, t, ⟨ht, by linarith⟩, (hray b x hx t).symm⟩
    · rintro ⟨b, x, hp, t, ht, rfl⟩
      obtain ⟨x', hx, e⟩ := hL b _ hp
      obtain rfl := stereoInv_injective e
      exact ⟨b, _, hp, _, _, sub_nonneg.2 ht.2, ht.1, by ring, (hray b x' hx t).symm⟩

variable {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- **Split unions.**  A radial row of two balls, the one left and the other right of the plane
`x₀ = 0`, multiplies two classes by putting their foams side by side. -/
theorem eval_pair_of_isSplitUnion (hA : IsReading A e) {L : Bool → SphereLink} {T : SphereLink}
    {D : Lasagna.Diagram L T} {K : Bool → Set Space} {s : Bool → ℝ} (h : IsRadialRow D K s)
    (hK : ∀ x ∈ K false, x 0 < 0) (hK' : ∀ x ∈ K true, 0 < x 0) {X Y Z : DrawnLink}
    (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
    (hZ : IsVerticalLink T Z.link) (hU : IsSplitUnion X Y Z) (d : Bool → ℤ × ℤ)
    (v : ∀ b, A.space (L b) (d b)) {z : KhR N k Z.diagram}
    (hz : IsSplitProduct N k (e X _ hX _ (v false)).1 (e Y _ hY _ (v true)).1 z) :
    (e Z T hZ _ (A.evaluate D d v)).1 = z := by
  obtain ⟨E, hE, hv⟩ := exists_isStraightSplit A (h.isCollaredPair hK hK')
  rw [← hA.split X Y Z L T hX hY hZ E hU hE d v z hz]
  have key : ∀ (p q : ℤ × ℤ) (x : A.space T p) (y : A.space T q),
      DirectSum.of (fun p => A.space T p) p x = DirectSum.of (fun p => A.space T p) q y →
        (e Z T hZ p x).1 = (e Z T hZ q y).1 := fun p q x y hxy => by
    rcases eq_or_ne p q with rfl | hpq
    · rw [DirectSum.of_injective p hxy]
    · have hx := congrArg (fun w => w p) hxy
      have hy := congrArg (fun w => w q) hxy
      simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hpq,
        DirectSum.of_eq_of_ne _ _ _ hpq.symm] at hx hy
      rw [hx, ← hy, map_zero, map_zero]
      rfl
  exact key _ _ _ _ (hv d v).symm

end FurtherTheory.TreeChart

end
