/-
An open set of four-space without thin solid tori around the rims of compression discs.
-/
import Canon.Lemmas.Knot.AlexanderOne.CompressModel
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Equiv

/-!
# Rims of compression discs

A *rim* for an open set `U` of `ℝ⁴` is a smooth parametrisation `ρ` of an open set by the
coordinates `(z, s, t)`, `1/2 < ‖z‖ < 2`, which meets the complement of `U` exactly in the annulus
`‖z‖ = 1, t = 0`.  Its thin torus is where `(‖z‖ - 1)² + ψ (s² + t² - 1) < 1/16`, for the flat
function `ψ x = exp (-1/x)`; over `s² + t² ≤ 1` its boundary is `‖z‖ = 3/4` and `‖z‖ = 5/4`.
Removing the thin tori of disjoint rims from `U` leaves a manifold with boundary on which discs
ending on the faces `‖z‖ = 3/4` can be sought, and this does not change the homotopy type.

## Main definitions

* `Knot.AlexanderOne.Rim.IsRim`: rims.
* `Knot.AlexanderOne.Rim.exterior`: `U` without the thin tori, as the part of `U` where
  `Knot.AlexanderOne.Rim.height` is nonnegative.

## Main results

* `Knot.AlexanderOne.Rim.exists_subdomainChart`: the exterior is a smooth domain.
* `Knot.AlexanderOne.Rim.boundary_exterior`: its boundary is the zero set of the height.
* `Knot.AlexanderOne.Rim.nonempty_homotopyEquiv_exterior`: its inclusion is a homotopy
  equivalence.
-/

open Set Filter Metric Topology TopManifold.Compression unitInterval
open scoped Manifold ContDiff ContinuousMap

noncomputable section

namespace Knot.AlexanderOne.Rim

/-- The domain `1/2 < ‖z‖ < 2` of a rim. -/
def rimDomain : Set Coords := {p | ‖p.1‖ ∈ Ioo (1 / 2 : ℝ) 2}

/-- The defining function of the thin torus. -/
def rimFun (p : Coords) : ℝ :=
  (‖p.1‖ - 1) ^ 2 + expNegInvGlue (p.2.1 ^ 2 + p.2.2 ^ 2 - 1) - 1 / 16

/-- The thin torus. -/
def thinTorus : Set Coords := {p | p ∈ rimDomain ∧ rimFun p < 0}

/-- A compact part of the rim domain outside which all constructions are trivial. -/
def rimBox : Set Coords :=
  {p | |‖p.1‖ - 1| ≤ 9 / 20 ∧ |p.2.1| ≤ 4 ∧ |p.2.2| ≤ 2}

/-- The annulus lies in the rim domain. -/
theorem modelAnnulus_subset_rimDomain : modelAnnulus ⊆ rimDomain := fun p hp => by
  simp only [rimDomain, mem_ofPred_eq, hp.1]
  norm_num

/-- The rim domain is open. -/
theorem isOpen_rimDomain : IsOpen rimDomain :=
  isOpen_Ioo.preimage (by fun_prop : Continuous fun p : Coords => ‖p.1‖)

/-- The box lies in the rim domain. -/
theorem rimBox_subset_rimDomain : rimBox ⊆ rimDomain := fun p hp => by
  obtain ⟨h1, h2⟩ := abs_le.1 hp.1
  exact ⟨by linarith, by linarith⟩

/-- The box is compact. -/
theorem isCompact_rimBox : IsCompact rimBox := by
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).prod
    ((isCompact_Icc (a := (-4 : ℝ)) (b := 4)).prod
      (isCompact_Icc (a := (-2 : ℝ)) (b := 2)))).of_isClosed_subset ?_ fun p hp => ?_
  · have h1 : Continuous fun p : Coords => |‖p.1‖ - 1| := by fun_prop
    have h2 : Continuous fun p : Coords => |p.2.1| := by fun_prop
    have h3 : Continuous fun p : Coords => |p.2.2| := by fun_prop
    exact (isClosed_le h1 continuous_const).inter
      ((isClosed_le h2 continuous_const).inter (isClosed_le h3 continuous_const))
  · obtain ⟨-, h2⟩ := abs_le.1 hp.1
    exact ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 hp.2.1, abs_le.1 hp.2.2⟩

/-- The flat function exceeds `3/16` from `1` on. -/
theorem three_sixteenths_lt_expNegInvGlue {x : ℝ} (hx : 1 ≤ x) :
    (3 : ℝ) / 16 < expNegInvGlue x := by
  refine lt_of_lt_of_le ?_ (expNegInvGlue.monotone hx)
  have h1 : expNegInvGlue 1 = (Real.exp 1)⁻¹ := by
    simp [expNegInvGlue, Real.exp_neg]
  rw [h1, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
  exact Real.exp_one_lt_d9.trans (by norm_num)

/-- Small values of the defining function are taken only well inside the box. -/
theorem bound_of_rimFun_le {p : Coords} (h : rimFun p ≤ 1 / 8) :
    |‖p.1‖ - 1| ≤ 9 / 20 ∧ |p.2.1| < 2 ∧ |p.2.2| < 2 := by
  have h0 := expNegInvGlue.nonneg (p.2.1 ^ 2 + p.2.2 ^ 2 - 1)
  have h1 : (‖p.1‖ - 1) ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by
    simp only [rimFun] at h
    nlinarith
  have hx : p.2.1 ^ 2 + p.2.2 ^ 2 - 1 < 1 := by
    by_contra! hx
    have := three_sixteenths_lt_expNegInvGlue hx
    simp only [rimFun] at h
    nlinarith [sq_nonneg (‖p.1‖ - 1)]
  exact ⟨abs_le_of_sq_le_sq h1 (by norm_num),
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.2.2]) (by norm_num),
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.2.1]) (by norm_num)⟩

/-- The defining function is positive off `‖z‖ - 1 ∈ [-1/4, 1/4]`, `|s|, |t| < 2`. -/
theorem rimFun_nonneg_of_le {p : Coords}
    (h : 1 ≤ 4 * |‖p.1‖ - 1| ∨ 2 ≤ |p.2.1| ∨ 2 ≤ |p.2.2|) : 0 ≤ rimFun p := by
  by_contra! hlt
  obtain ⟨-, h2, h3⟩ := bound_of_rimFun_le (show rimFun p ≤ 1 / 8 by linarith)
  rcases h with h | h | h
  · have h0 := expNegInvGlue.nonneg (p.2.1 ^ 2 + p.2.2 ^ 2 - 1)
    have : (1 / 4 : ℝ) ^ 2 ≤ (‖p.1‖ - 1) ^ 2 := sq_le_sq.2 (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith)
    simp only [rimFun] at hlt
    linarith
  · linarith
  · linarith

/-- Over `s² + t² ≤ 1` the torus is cut out by `‖z‖ = 3/4` and `‖z‖ = 5/4`. -/
theorem rimFun_eq_zero_of_face {p : Coords} (hz : |‖p.1‖ - 1| = 1 / 4)
    (hv : p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) : rimFun p = 0 := by
  rw [rimFun, ← sq_abs, hz, expNegInvGlue.zero_of_nonpos (by linarith)]
  norm_num

/-- Off the annulus `‖z‖ = 1` the defining function is smooth. -/
theorem contDiffAt_rimFun {p : Coords} (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ rimFun p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : Coords => ‖q.1‖) p :=
    (contDiffAt_norm ℝ hp).comp p contDiffAt_fst
  have h2 : ContDiff ℝ ∞ fun q : Coords => q.2.1 ^ 2 + q.2.2 ^ 2 - 1 := by fun_prop
  exact (((h1.sub contDiffAt_const).pow 2).add
    ((expNegInvGlue.contDiff.comp h2).contDiffAt)).sub contDiffAt_const

/-- The torus is smooth. -/
theorem fderiv_rimFun_ne_zero {p : Coords} (hp : p ∈ rimDomain) (h : rimFun p = 0) :
    fderiv ℝ rimFun p ≠ 0 := by
  have hne : p.1 ≠ 0 := fun h0 => by
    have := hp.1
    rw [h0, norm_zero] at this
    linarith
  intro h0
  have key : ∀ (v : Coords) (d : ℝ),
      HasDerivAt (fun τ : ℝ => rimFun (p + τ • v)) d 0 → d = 0 := fun v d hd => by
    have hl : HasDerivAt (fun τ : ℝ => p + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have := ((contDiffAt_rimFun hne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hl (by simp)
    rw [h0] at this
    simpa using hd.unique this
  have hz : 0 < ‖p.1‖ := norm_pos_iff.2 hne
  by_cases ha : ‖p.1‖ = 1
  · -- in the direction of `(s, t)`
    set x := p.2.1 ^ 2 + p.2.2 ^ 2 with hx
    have hψ : expNegInvGlue (x - 1) = 1 / 16 := by
      simp only [rimFun, ha, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, ← hx] at h
      linarith
    have hx1 : 0 < x - 1 := by
      by_contra! hle
      rw [expNegInvGlue.zero_of_nonpos hle] at hψ
      norm_num at hψ
    have hg : HasDerivAt expNegInvGlue (Real.exp (-(x - 1)⁻¹) * ((x - 1) ^ 2)⁻¹) (x - 1) := by
      refine (((hasDerivAt_inv hx1.ne').neg.congr_deriv (neg_neg _)).exp).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx1] with y hy
      simp [expNegInvGlue, not_le.2 hy]
    have hd : HasDerivAt (fun τ : ℝ => rimFun (p + τ • ((0 : EuclideanSpace ℝ (Fin 2)), p.2)))
        (Real.exp (-(x - 1)⁻¹) * ((x - 1) ^ 2)⁻¹ * (2 * x)) 0 := by
      have hl : HasDerivAt (fun τ : ℝ => (1 + τ) ^ 2 * x - 1) (2 * x) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const x).sub_const 1
      have := ((hg.comp_of_eq 0 hl (by simp)).const_add ((‖p.1‖ - 1) ^ 2)).sub_const (1 / 16)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
      simp only [rimFun, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_zero, add_zero,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Function.comp_apply, hx]
      ring_nf
    exact (mul_pos (mul_pos (Real.exp_pos _) (inv_pos.2 (pow_pos hx1 2)))
      (by linarith : 0 < 2 * x)).ne' (key _ _ hd)
  · -- radially
    have hd : HasDerivAt (fun τ : ℝ => rimFun (p + τ • (p.1, ((0 : ℝ), (0 : ℝ)))))
        (2 * (‖p.1‖ - 1) * ‖p.1‖) 0 := by
      have hl : HasDerivAt (fun τ : ℝ => (1 + τ) * ‖p.1‖ - 1) ‖p.1‖ 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖p.1‖).sub_const 1
      have := ((hl.pow 2).add_const (expNegInvGlue (p.2.1 ^ 2 + p.2.2 ^ 2 - 1))).sub_const
        (1 / 16)
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ
      have hn : ‖p.1 + τ • p.1‖ = (1 + τ) * ‖p.1‖ := by
        rw [show p.1 + τ • p.1 = (1 + τ) • p.1 by rw [add_smul, one_smul], norm_smul,
          Real.norm_of_nonneg (by linarith)]
      simp [rimFun, hn]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 ha)) hz.ne' (key _ _ hd)

/-- The height near a rim: the defining function, turned into `1` away from the torus. -/
def clip (x : ℝ) : ℝ := x + Real.smoothTransition ((x - 1 / 16) * 16) * (1 - x)

/-- The clip is smooth. -/
theorem contDiff_clip : ContDiff ℝ ∞ clip := by
  have h : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition ((x - 1 / 16) * 16) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact contDiff_id.add (h.mul (by fun_prop))

/-- The clip is the identity up to `1/16`. -/
theorem clip_of_le {x : ℝ} (hx : x ≤ 1 / 16) : clip x = x := by
  rw [clip, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The clip is `1` from `1/8` on. -/
theorem clip_of_ge {x : ℝ} (hx : 1 / 8 ≤ x) : clip x = 1 := by
  rw [clip, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The clip keeps the sign. -/
theorem clip_pos {x : ℝ} (hx : 0 < x) : 0 < clip x := by
  rcases le_total x (1 / 16) with h | h
  · rwa [clip_of_le h]
  rcases le_total (1 / 8) x with h' | h'
  · rw [clip_of_ge h']
    exact one_pos
  exact add_pos_of_pos_of_nonneg hx
    (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))

/-- The clip is nonnegative exactly on nonnegative numbers. -/
theorem clip_nonneg_iff {x : ℝ} : 0 ≤ clip x ↔ 0 ≤ x := by
  refine ⟨fun h => le_of_not_gt fun hx => ?_, fun hx => ?_⟩
  · rw [clip_of_le (by linarith)] at h
    linarith
  · rcases hx.lt_or_eq with hx | rfl
    · exact (clip_pos hx).le
    · rw [clip_of_le (by norm_num)]

variable {ι : Type*} {U : Set (EuclideanSpace ℝ (Fin 4))}
  {ρ : ι → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}

/-- A rim of `U`. -/
structure IsRim (ρ : OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4)))
    (U : Set (EuclideanSpace ℝ (Fin 4))) : Prop where
  /-- The rim is parametrised by the whole rim domain. -/
  source_eq : ρ.source = rimDomain
  /-- The parametrisation is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ ρ ρ.source
  /-- The inverse of the parametrisation is smooth. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ ρ.symm ρ.target
  /-- Exactly the points of the annulus are outside `U`. -/
  mem_iff : ∀ p ∈ rimDomain, ρ p ∈ U ↔ p ∉ modelAnnulus

open Classical in
/-- The height: in a rim the clipped defining function, elsewhere `1`. -/
def height (ρ : ι → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4)))
    (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  if h : ∃ i, y ∈ (ρ i).target then clip (rimFun ((ρ h.choose).symm y)) else 1

/-- `U` without the thin tori. -/
def exterior (U : Set (EuclideanSpace ℝ (Fin 4)))
    (ρ : ι → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {y ∈ U | 0 ≤ height ρ y}

section

variable (hρ : ∀ i, IsRim (ρ i) U)
  (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)

include hd in
/-- Inside a rim the height is the clipped defining function. -/
theorem height_of_mem {i : ι} {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ (ρ i).target) :
    height ρ y = clip (rimFun ((ρ i).symm y)) := by
  have h : ∃ j, y ∈ (ρ j).target := ⟨i, hy⟩
  rw [height, dif_pos h]
  obtain rfl : h.choose = i := by_contra fun hne => disjoint_left.1 (hd hne) h.choose_spec hy
  rfl

include hρ in
/-- The image of a point of the rim domain is in the target. -/
theorem map_mem_target {i : ι} {p : Coords} (hp : p ∈ rimDomain) : ρ i p ∈ (ρ i).target :=
  (ρ i).map_source ((hρ i).source_eq.symm ▸ hp)

include hρ in
/-- A point of a rim target comes from the rim domain. -/
theorem symm_mem_rimDomain {i : ι} {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ (ρ i).target) :
    (ρ i).symm y ∈ rimDomain :=
  (hρ i).source_eq ▸ (ρ i).map_target hy

include hρ hd in
/-- The height at the image of a point of the rim domain. -/
theorem height_apply {i : ι} {p : Coords} (hp : p ∈ rimDomain) :
    height ρ (ρ i p) = clip (rimFun p) := by
  rw [height_of_mem hd (map_mem_target hρ hp), (ρ i).left_inv ((hρ i).source_eq.symm ▸ hp)]

include hρ in
/-- The union of the images of the boxes is closed. -/
theorem isClosed_iUnion_image_rimBox [Finite ι] : IsClosed (⋃ i, ρ i '' rimBox) :=
  isClosed_iUnion_of_finite fun i => (isCompact_rimBox.image_of_continuousOn
    ((ρ i).continuousOn.mono ((hρ i).source_eq.symm ▸ rimBox_subset_rimDomain))).isClosed

include hd in
/-- Off the boxes the height is `1`. -/
theorem height_eq_one {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∉ ⋃ i, ρ i '' rimBox) :
    height ρ y = 1 := by
  by_cases h : ∃ i, y ∈ (ρ i).target
  · obtain ⟨i, hi⟩ := h
    rw [height_of_mem hd hi]
    refine clip_of_ge (le_of_not_gt fun hlt => hy (mem_iUnion.2 ⟨i, _, ?_, (ρ i).right_inv hi⟩))
    obtain ⟨h1, h2, h3⟩ := bound_of_rimFun_le hlt.le
    exact ⟨h1, by linarith, h3.le⟩
  · rw [height, dif_neg h]

include hρ in
/-- In the rim domain the disc coordinate does not vanish. -/
theorem fst_symm_ne_zero {i : ι} {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ (ρ i).target) :
    ((ρ i).symm y).1 ≠ 0 := fun h => by
  have := (symm_mem_rimDomain hρ hy).1
  rw [h, norm_zero] at this
  linarith

include hρ in
/-- In a rim target the defining function is smooth. -/
theorem contDiffAt_rimFun_symm {i : ι} {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ (ρ i).target) :
    ContDiffAt ℝ ∞ (fun z => rimFun ((ρ i).symm z)) y :=
  (contDiffAt_rimFun (fst_symm_ne_zero hρ hy)).comp y
    ((hρ i).contDiffOn_symm.contDiffAt ((ρ i).open_target.mem_nhds hy))

include hρ hd in
/-- The height is smooth. -/
theorem contDiff_height [Finite ι] : ContDiff ℝ ∞ (height ρ) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ ⋃ i, ρ i '' rimBox
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
    have ht := map_mem_target hρ (i := i) (rimBox_subset_rimDomain hp)
    refine ((contDiff_clip.contDiffAt).comp _ (contDiffAt_rimFun_symm hρ ht)).congr_of_eventuallyEq
      ?_
    filter_upwards [(ρ i).open_target.mem_nhds ht] with z hz using height_of_mem hd hz
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_iUnion_image_rimBox hρ).isOpen_compl.mem_nhds hy] with z hz
      using height_eq_one hd hz

include hρ hd in
/-- The zeros of the height are regular. -/
theorem fderiv_height_ne_zero {y : EuclideanSpace ℝ (Fin 4)} (hy : height ρ y = 0) :
    fderiv ℝ (height ρ) y ≠ 0 := by
  by_cases h : ∃ i, y ∈ (ρ i).target
  · obtain ⟨i, hi⟩ := h
    set p := (ρ i).symm y
    have hp : p ∈ rimDomain := symm_mem_rimDomain hρ hi
    have hp0 : rimFun p = 0 := by
      rw [height_of_mem hd hi] at hy
      refine le_antisymm (le_of_not_gt fun h' => (clip_pos h').ne' hy) ?_
      exact clip_nonneg_iff.1 hy.ge
    intro h0
    refine fderiv_rimFun_ne_zero hp hp0 ?_
    have hev : (fun z => rimFun ((ρ i).symm z)) =ᶠ[𝓝 y] height ρ := by
      have h1 : ∀ᶠ z in 𝓝 y, rimFun ((ρ i).symm z) < 1 / 16 :=
        (contDiffAt_rimFun_symm hρ hi).continuousAt.eventually
          (gt_mem_nhds (show rimFun p < 1 / 16 by rw [hp0]; norm_num))
      filter_upwards [(ρ i).open_target.mem_nhds hi, h1] with z hz hz'
      rw [height_of_mem hd hz, clip_of_le hz'.le]
    have hs : p ∈ (ρ i).source := (ρ i).map_target hi
    have hyp : ρ i p = y := (ρ i).right_inv hi
    have hev' : rimFun =ᶠ[𝓝 p] (fun z => rimFun ((ρ i).symm z)) ∘ ρ i := by
      filter_upwards [(ρ i).open_source.mem_nhds hs] with q hq
      rw [Function.comp_apply, (ρ i).left_inv hq]
    rw [hev'.fderiv_eq, fderiv_comp p
      (((contDiffAt_rimFun_symm hρ (hyp.symm ▸ hi)).differentiableAt (by simp)))
      (((hρ i).contDiffOn.contDiffAt ((ρ i).open_source.mem_nhds hs)).differentiableAt (by simp)),
      hyp, hev.fderiv_eq, h0, ContinuousLinearMap.zero_comp]
  · rw [height, dif_neg h] at hy
    exact absurd hy one_ne_zero

include hρ hd in
/-- The exterior is `U` without the thin tori. -/
theorem mem_exterior_iff {y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ exterior U ρ ↔ y ∈ U ∧ ∀ i, y ∉ ρ i '' thinTorus := by
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro h i ⟨p, ⟨hp, hp'⟩, rfl⟩
    rw [height_apply hρ hd hp, clip_nonneg_iff] at h
    linarith
  · by_cases ht : ∃ i, y ∈ (ρ i).target
    · obtain ⟨i, hi⟩ := ht
      rw [height_of_mem hd hi, clip_nonneg_iff]
      exact le_of_not_gt fun hlt => h i ⟨_, ⟨symm_mem_rimDomain hρ hi, hlt⟩, (ρ i).right_inv hi⟩
    · rw [height, dif_neg ht]
      exact zero_le_one

include hρ hd in
/-- A point of the rim domain off the annulus and outside the thin torus is in the exterior. -/
theorem apply_mem_exterior {i : ι} {p : Coords} (hp : p ∈ rimDomain) (hpa : p ∉ modelAnnulus)
    (h : 0 ≤ rimFun p) : ρ i p ∈ exterior U ρ :=
  ⟨((hρ i).mem_iff p hp).2 hpa, by rw [height_apply hρ hd hp]; exact clip_nonneg_iff.2 h⟩

include hρ hd in
/-- The exterior is a smooth domain of `ℝ⁴`. -/
theorem exists_subdomainChart [Finite ι] (hU : IsOpen U) (x : exterior U ρ) :
    ∃ c : Manifold.SubdomainChart 4 (exterior U ρ), (x : EuclideanSpace ℝ (Fin 4)) ∈
      c.toFlat.source := by
  have hH := contDiff_height hρ hd
  have hreg : ∀ y, height ρ y = 0 → Function.Surjective
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (height ρ) y) := fun y hy => by
    rw [mfderiv_eq_fderiv]
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (height ρ) y v ≠ 0 := by
      by_contra! hall
      exact fderiv_height_ne_zero hρ hd hy (ContinuousLinearMap.ext hall)
    intro (r : ℝ)
    exact ⟨(r / fderiv ℝ (height ρ) y v) • v,
      (map_smul _ _ _).trans (div_mul_cancel₀ r hv)⟩
  rcases x.2.2.lt_or_eq with h | h
  · exact Manifold.SubdomainChart.exists_of_mem_interior (mem_interior.2
      ⟨U ∩ {y | 0 < height ρ y}, fun y hy => ⟨hy.1, le_of_lt hy.2⟩,
        hU.inter (isOpen_lt continuous_const hH.continuous), x.2.1, h⟩)
  · obtain ⟨c, hc, -⟩ := Manifold.exists_subdomainChart_superlevel (m := 3)
      (K := {y | 0 ≤ height ρ y}) hH.contMDiff (fun _ => Iff.rfl) hreg h.symm
    refine ⟨⟨c.toFlat.restrOpen U hU, c.contMDiffOn.mono fun z hz => hz.1,
      c.contMDiffOn_symm.mono fun z hz => hz.1, fun z hz => ?_⟩, hc, x.2.1⟩
    exact ⟨fun h => (c.mem_iff z hz.1).1 h.2, fun h => ⟨hz.2, (c.mem_iff z hz.1).2 h⟩⟩

include hρ hd in
/-- The boundary of the exterior is the zero set of the height. -/
theorem boundary_exterior [Finite ι] (hU : IsOpen U) :
    letI := Manifold.SubdomainChart.chartedSpace (exists_subdomainChart hρ hd hU)
    (𝓡∂ 4).boundary (exterior U ρ) = {x : exterior U ρ | height ρ x = 0} := by
  let hc := exists_subdomainChart hρ hd hU
  let _ := Manifold.SubdomainChart.chartedSpace hc
  have hH := contDiff_height hρ hd
  ext x
  show (𝓡∂ 4).IsBoundaryPoint x ↔ height ρ x = 0
  have hpos : 0 < height ρ x → (x : EuclideanSpace ℝ (Fin 4)) ∈ interior (exterior U ρ) :=
    fun h => mem_interior.2 ⟨U ∩ {y | 0 < height ρ y}, fun y hy => ⟨hy.1, le_of_lt hy.2⟩,
      hU.inter (isOpen_lt continuous_const hH.continuous), x.2.1, h⟩
  refine ⟨fun hb => ?_, fun h => ?_⟩
  · by_contra hne
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (Manifold.SubdomainChart.isInteriorPoint_of_mem_interior hc
        (hpos (lt_of_le_of_ne x.2.2 (Ne.symm hne)))) hb
  · obtain ⟨c, hcx⟩ := hc x
    refine (Manifold.SubdomainChart.isBoundaryPoint_iff hc c x hcx).2
      (le_antisymm (le_of_not_gt fun hlt => ?_) ((c.mem_iff x hcx).1 x.2))
    -- otherwise the height has a local minimum at `x`
    have hmin : IsLocalMin (height ρ) x := by
      have h1 : ∀ᶠ z in 𝓝 (x : EuclideanSpace ℝ (Fin 4)), 0 < c.toFlat z 0 :=
        (((EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous
          ).continuousAt.comp (c.toFlat.continuousAt hcx)).eventually (lt_mem_nhds hlt)
      filter_upwards [h1, c.toFlat.open_source.mem_nhds hcx] with z hz hzs
      rw [h]
      exact ((c.mem_iff z hzs).2 hz.le).2
    exact fderiv_height_ne_zero hρ hd h hmin.fderiv_eq_zero

/-- The gauge in which pushing away from the annulus is linear. -/
def gauge (p : Coords) : ℝ := max (4 * |‖p.1‖ - 1|) (|p.2.2| / 2)

/-- The cutoff along the annulus. -/
def cutoff (s : ℝ) : ℝ := max 0 (min 1 (2 - |s| / 2))

/-- The factor of the push at time `τ`. -/
def pushFactor (τ : ℝ) (p : Coords) : ℝ := max 1 (τ * cutoff p.2.1 / gauge p)

/-- The point pushed away from the annulus by the factor `c`. -/
def pushPoint (c : ℝ) (p : Coords) : Coords :=
  (((1 + c * (‖p.1‖ - 1)) / ‖p.1‖) • p.1, p.2.1, c * p.2.2)

/-- The gauge vanishes only on the annulus. -/
theorem gauge_pos {p : Coords} (hp : p ∉ modelAnnulus) : 0 < gauge p := by
  by_contra! h
  obtain ⟨h1, h2⟩ := max_le_iff.1 h
  have h1' : |‖p.1‖ - 1| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  have h2' : |p.2.2| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  exact hp ⟨by linarith [abs_eq_zero.1 h1'], abs_eq_zero.1 h2'⟩

/-- The properties of one push. -/
theorem pushPoint_spec {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {p : Coords} (hp : p ∈ rimDomain)
    (hpa : p ∉ modelAnnulus) :
    pushPoint (pushFactor τ p) p ∈ rimDomain ∧ pushPoint (pushFactor τ p) p ∉ modelAnnulus ∧
      (0 ≤ rimFun p → 0 ≤ rimFun (pushPoint (pushFactor τ p) p)) ∧
      (p ∉ rimBox → pushPoint (pushFactor τ p) p = p) ∧
      (τ = 1 → 0 ≤ rimFun (pushPoint (pushFactor τ p) p)) := by
  have hz : 0 < ‖p.1‖ := by linarith [hp.1]
  have hg := gauge_pos hpa
  set c := pushFactor τ p with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  have hq0 : τ * cutoff p.2.1 ≤ 1 := by
    have h1 : cutoff p.2.1 ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h0 : 0 ≤ cutoff p.2.1 := le_max_left _ _
    nlinarith
  have hid : c = 1 → pushPoint c p = p := fun h => by simp [pushPoint, h, hz.ne']
  have hbound : c = 1 ∨ c * gauge p ≤ 1 := by
    rcases max_choice (1 : ℝ) (τ * cutoff p.2.1 / gauge p) with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [hc, pushFactor, h, div_mul_cancel₀ _ hg.ne']; exact hq0)
  have hnorm : ‖(pushPoint c p).1‖ = 1 + c * (‖p.1‖ - 1) := by
    have h0 : 0 ≤ 1 + c * (‖p.1‖ - 1) := by
      rcases hbound with h | h
      · rw [h]; linarith
      · have h4 : 4 * |‖p.1‖ - 1| ≤ gauge p := le_max_left _ _
        have : -1 ≤ c * (‖p.1‖ - 1) := by
          nlinarith [neg_abs_le (‖p.1‖ - 1), abs_nonneg (‖p.1‖ - 1)]
        linarith
    show ‖((1 + c * (‖p.1‖ - 1)) / ‖p.1‖) • p.1‖ = _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg h0 hz.le), div_mul_cancel₀ _ hz.ne']
  have ha : |‖(pushPoint c p).1‖ - 1| = c * |‖p.1‖ - 1| := by
    rw [hnorm, add_sub_cancel_left, abs_mul, abs_of_pos (by linarith : 0 < c)]
  have ht : |(pushPoint c p).2.2| = c * |p.2.2| := by
    show |c * p.2.2| = _
    rw [abs_mul, abs_of_pos (by linarith : 0 < c)]
  have hgauge : gauge (pushPoint c p) = c * gauge p := by
    rw [gauge, gauge, ha, ht, mul_max_of_nonneg _ _ (by linarith : 0 ≤ c)]
    ring_nf
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => hid ?_, fun h1 => ?_⟩
  · rcases hbound with h | h
    · rwa [hid h]
    · rw [← hgauge] at h
      obtain ⟨h', -⟩ := max_le_iff.1 h
      obtain ⟨h1, h2⟩ := abs_le.1 (show |‖(pushPoint c p).1‖ - 1| ≤ 1 / 4 by linarith)
      exact ⟨by linarith, by linarith⟩
  · have h0 : gauge (pushPoint c p) = 0 := by simp [gauge, h.1, h.2]
    rw [hgauge] at h0
    exact (mul_pos (by linarith : 0 < c) hg).ne' h0
  · have h1 : (‖p.1‖ - 1) ^ 2 ≤ (‖(pushPoint c p).1‖ - 1) ^ 2 :=
      sq_le_sq.2 (by rw [ha]; exact le_mul_of_one_le_left (abs_nonneg _) hc1)
    have h2 : p.2.2 ^ 2 ≤ (pushPoint c p).2.2 ^ 2 :=
      sq_le_sq.2 (by rw [ht]; exact le_mul_of_one_le_left (abs_nonneg _) hc1)
    have h3 := expNegInvGlue.monotone (show p.2.1 ^ 2 + p.2.2 ^ 2 - 1 ≤
      (pushPoint c p).2.1 ^ 2 + (pushPoint c p).2.2 ^ 2 - 1 from
        by simp only [pushPoint] at h2 ⊢; linarith)
    simp only [rimFun] at h ⊢
    linarith
  · rw [hc, pushFactor, max_eq_left]
    rw [div_le_one hg]
    simp only [rimBox, mem_ofPred_eq, not_and_or, not_le] at h
    rcases h with h | h | h
    · exact hq0.trans (le_max_of_le_left (by linarith))
    · have hs : cutoff p.2.1 = 0 :=
        max_eq_left (min_le_of_right_le (by linarith))
      rw [hs, mul_zero]
      exact hg.le
    · exact hq0.trans (le_max_of_le_right (by linarith))
  · refine rimFun_nonneg_of_le ?_
    by_contra! hlt
    obtain ⟨h4, h5, h6⟩ := hlt
    have hs : |p.2.1| < 2 := h5
    have hcut : cutoff p.2.1 = 1 := by
      rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]
    have hlt' : gauge (pushPoint c p) < 1 := max_lt h4 (by linarith)
    have hge : 1 ≤ c * gauge p := by
      rw [← div_le_iff₀ hg]
      refine le_max_of_le_right ?_
      rw [h1, hcut, one_mul]
    linarith [hgauge]

include hρ hd in
/-- The exterior has the homotopy type of `U`. -/
theorem nonempty_homotopyEquiv_exterior [Finite ι] :
    ∃ e : ↥(exterior U ρ) ≃ₕ ↥U, ∀ x, (e x : EuclideanSpace ℝ (Fin 4)) = x := by
  classical
  -- the homotopy
  let push : I → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun τ y =>
    if h : ∃ i, y ∈ (ρ i).target then
      ρ h.choose (pushPoint (pushFactor τ ((ρ h.choose).symm y)) ((ρ h.choose).symm y)) else y
  have hpush : ∀ (τ : I) {i : ι} {y}, y ∈ (ρ i).target →
      push τ y = ρ i (pushPoint (pushFactor τ ((ρ i).symm y)) ((ρ i).symm y)) := by
    intro τ i y hy
    have h : ∃ j, y ∈ (ρ j).target := ⟨i, hy⟩
    simp only [push, dif_pos h]
    obtain rfl : h.choose = i := by_contra fun hne => disjoint_left.1 (hd hne) h.choose_spec hy
    rfl
  have hna : ∀ {i : ι} {y}, y ∈ U → y ∈ (ρ i).target → (ρ i).symm y ∉ modelAnnulus := by
    intro i y hy hi
    refine ((hρ i).mem_iff _ (symm_mem_rimDomain hρ hi)).1 ?_
    rwa [(ρ i).right_inv hi]
  have hspec : ∀ (τ : I) {i : ι} {y}, y ∈ U → y ∈ (ρ i).target → _ := fun τ i y hy hi =>
    pushPoint_spec τ.2.1 τ.2.2 (symm_mem_rimDomain hρ hi) (hna hy hi)
  have hU' : ∀ (τ : I) (y : U), push τ y ∈ U := by
    intro τ y
    by_cases h : ∃ i, (y : EuclideanSpace ℝ (Fin 4)) ∈ (ρ i).target
    · obtain ⟨i, hi⟩ := h
      obtain ⟨h1, h2, -⟩ := hspec τ y.2 hi
      rw [hpush τ hi]
      exact ((hρ i).mem_iff _ h1).2 h2
    · simp only [push, dif_neg h]
      exact y.2
  have hfix : ∀ (τ : I) (y : U), (y : EuclideanSpace ℝ (Fin 4)) ∉ ⋃ i, ρ i '' rimBox →
      push τ y = y := by
    intro τ y hy
    by_cases h : ∃ i, (y : EuclideanSpace ℝ (Fin 4)) ∈ (ρ i).target
    · obtain ⟨i, hi⟩ := h
      rw [hpush τ hi, (hspec τ y.2 hi).2.2.2.1 fun hb =>
        hy (mem_iUnion.2 ⟨i, _, hb, (ρ i).right_inv hi⟩), (ρ i).right_inv hi]
    · simp only [push, dif_neg h]
  have hE : ∀ (τ : I) (y : U), ((y : EuclideanSpace ℝ (Fin 4)) ∈ exterior U ρ ∨ (τ : ℝ) = 1) →
      push τ y ∈ exterior U ρ := by
    intro τ y hy
    by_cases h : ∃ i, (y : EuclideanSpace ℝ (Fin 4)) ∈ (ρ i).target
    · obtain ⟨i, hi⟩ := h
      obtain ⟨h1, h2, h3, -, h5⟩ := hspec τ y.2 hi
      rw [hpush τ hi]
      refine apply_mem_exterior hρ hd h1 h2 ?_
      rcases hy with hy | hy
      · refine h3 (clip_nonneg_iff.1 ?_)
        rw [← height_of_mem hd hi]
        exact hy.2
      · exact h5 hy
    · simp only [push, dif_neg h]
      refine ⟨y.2, ?_⟩
      rw [height, dif_neg h]
      exact zero_le_one
  have hcont : Continuous fun z : I × U => push z.1 z.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨τ, y⟩ => ?_
    have hsnd : ContinuousAt (fun z : I × U => (z.2 : EuclideanSpace ℝ (Fin 4))) (τ, y) := by
      fun_prop
    by_cases hy : (y : EuclideanSpace ℝ (Fin 4)) ∈ ⋃ i, ρ i '' rimBox
    · obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 hy
      have hi : (y : EuclideanSpace ℝ (Fin 4)) ∈ (ρ i).target :=
        hpy ▸ map_mem_target hρ (rimBox_subset_rimDomain hp)
      have hp' : ContinuousAt (fun z : I × U => (ρ i).symm (z.2 : EuclideanSpace ℝ (Fin 4)))
          (τ, y) :=
        ((ρ i).continuousAt_symm hi).comp_of_eq hsnd rfl
      have hne := fst_symm_ne_zero hρ hi
      have hg : ContinuousAt (fun q : I × Coords => pushPoint (pushFactor q.1 q.2) q.2)
          (τ, (ρ i).symm y) := by
        have hgc : Continuous fun q : Coords => gauge q := by unfold gauge; fun_prop
        have hcc : Continuous fun q : Coords => cutoff q.2.1 := by unfold cutoff; fun_prop
        have hf : ContinuousAt (fun q : I × Coords => pushFactor q.1 q.2) (τ, (ρ i).symm y) :=
          continuousAt_const.max ((((continuous_subtype_val.comp continuous_fst).mul
            (hcc.comp continuous_snd)).continuousAt).div
              (hgc.comp continuous_snd).continuousAt (gauge_pos (hna y.2 hi)).ne')
        have hz : ContinuousAt (fun q : I × Coords => q.2.1) (τ, (ρ i).symm y) := by fun_prop
        have hn : ContinuousAt (fun q : I × Coords => ‖q.2.1‖) (τ, (ρ i).symm y) := hz.norm
        have hs : ContinuousAt (fun q : I × Coords => q.2.2.1) (τ, (ρ i).symm y) := by fun_prop
        have ht : ContinuousAt (fun q : I × Coords => q.2.2.2) (τ, (ρ i).symm y) := by fun_prop
        exact (((continuousAt_const.add (hf.mul (hn.sub continuousAt_const))).div hn
          (norm_ne_zero_iff.2 hne)).smul hz).prodMk (hs.prodMk (hf.mul ht))
      have hs : pushPoint (pushFactor τ ((ρ i).symm y)) ((ρ i).symm y) ∈ (ρ i).source :=
        (hρ i).source_eq.symm ▸ (hspec τ y.2 hi).1
      refine (((ρ i).continuousAt hs).comp_of_eq
        (hg.comp_of_eq (continuousAt_fst.prodMk hp') rfl) rfl).congr ?_
      filter_upwards [hsnd.eventually ((ρ i).open_target.mem_nhds hi)] with z hz
      exact (hpush z.1 hz).symm
    · refine hsnd.congr ?_
      filter_upwards [hsnd.eventually
        ((isClosed_iUnion_image_rimBox hρ).isOpen_compl.mem_nhds hy)] with z hz
      exact (hfix z.1 z.2 hz).symm
  have h0 : ∀ y : U, push 0 y = y := by
    intro y
    by_cases h : ∃ i, (y : EuclideanSpace ℝ (Fin 4)) ∈ (ρ i).target
    · obtain ⟨i, hi⟩ := h
      have hz : ((ρ i).symm y).1 ≠ 0 := fst_symm_ne_zero hρ hi
      rw [hpush 0 hi]
      conv_rhs => rw [← (ρ i).right_inv hi]
      simp [pushPoint, pushFactor, hz]
    · simp only [push, dif_neg h]
  let incl : C(↥(exterior U ρ), ↥U) :=
    ⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩
  let f : C(↥U, ↥(exterior U ρ)) := ⟨fun y => ⟨push 1 y, hE 1 y (Or.inr rfl)⟩,
    (hcont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥U) (incl.comp f) :=
    { toFun := fun z => ⟨push z.1 z.2, hU' z.1 z.2⟩
      continuous_toFun := hcont.subtype_mk _
      map_zero_left := fun y => Subtype.ext (h0 y)
      map_one_left := fun y => rfl }
  let H' : ContinuousMap.Homotopy (ContinuousMap.id ↥(exterior U ρ)) (f.comp incl) :=
    { toFun := fun z => ⟨push z.1 (incl z.2), hE z.1 _ (Or.inl z.2.2)⟩
      continuous_toFun := (hcont.comp
        (continuous_fst.prodMk (incl.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 (incl x))
      map_one_left := fun x => rfl }
  exact ⟨⟨incl, f, ⟨H'.symm⟩, ⟨H.symm⟩⟩, fun x => rfl⟩

end

end Knot.AlexanderOne.Rim
