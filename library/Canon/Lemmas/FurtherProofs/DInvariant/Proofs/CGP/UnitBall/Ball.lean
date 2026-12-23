import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CGP.UnitBall.PolarMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RibbonGraph.SpaceChart

/-!
# The unit ball as a bordism

The closed unit ball of space is made into a bordism from the empty surface to the sphere by
cutting the 3-sphere along its equator (`BordismB.BicollarCut`): stereographic projection
carries a closed hemisphere onto the ball, and the bicollar of the equator to the radial
collar of the unit sphere.

## Main results

* `FurtherProofs.DInvariant.CGP.UnitBall.exists_ballCut`: the cut of the 3-sphere along its
  equator.
* `FurtherProofs.DInvariant.CGP.UnitBall.exists_ballBordism`: a bordism `W` from the empty surface
  to the sphere with a smooth injective orientation-preserving map `ι` of `W` onto the closed unit
  ball, radial on the collar, and its inverse `σ`, smooth and orientation-preserving on the open
  ball. -/

open scoped Manifold ContDiff Topology

open RibbonGraphB FurtherProofs.DInvariant.RibbonGraphB Set BordismB
  FurtherProofs.DInvariant.BordismB

noncomputable section

namespace FurtherProofs.DInvariant.CGP.UnitBall

/-- The bicollar of the equator of the 3-sphere: the point at depth `s` under the point `y`
of the unit sphere of space, reflected in the origin and sent to the 3-sphere. -/
def ballβ (p : ℝ × (ClosedOrientedManifold.sphere 2).carrier) : (BordismB.sphere 2).carrier :=
  Knot.stereoInv (-(polarMap p))

/-- The point of `ℝ⁴` under a point of the 3-sphere charted over the half-space. -/
def ballVal (y : (BordismB.sphere 2).carrier) : EuclideanSpace ℝ (Fin 4) :=
  Subtype.val (p := fun z => z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) y

/-- The height function on the 3-sphere: `1 - ‖stereoProj y‖`, cut off below at `-1/2`,
written so that it is continuous at the pole. -/
def ballg (y : (BordismB.sphere 2).carrier) : ℝ :=
  max (-1 / 2) (1 - Real.sqrt ((1 + ballVal y 3) / max (1 - ballVal y 3) (1 / 4)))

/-- The last coordinate of the point of the 3-sphere over the point `x` of space. -/
theorem ballVal_stereoInv_three (x : EuclideanSpace ℝ (Fin 3)) :
    ballVal (Knot.stereoInv x) 3 = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  change (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 = _
  rw [Knot.stereoInv_apply]
  rfl

/-- Over the point `x` of space the height function is `1 - ‖x‖`, cut off below at `-1/2`. -/
theorem ballg_stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
    ballg (Knot.stereoInv x) = max (-1 / 2) (1 - ‖x‖) := by
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have h1 : 1 + (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) = 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1) := by
    field_simp
    ring
  have h2 : 1 - (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) = 2 / (‖x‖ ^ 2 + 1) := by
    field_simp
    ring
  unfold ballg
  rw [ballVal_stereoInv_three, h1, h2]
  rcases le_or_gt (‖x‖ ^ 2 + 1) 8 with h | h
  · have h3 : (1 : ℝ) / 4 ≤ 2 / (‖x‖ ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hpos]
      linarith
    have h4 : 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1) / (2 / (‖x‖ ^ 2 + 1)) = ‖x‖ ^ 2 := by
      field_simp
    rw [max_eq_left h3, h4, Real.sqrt_sq hn]
  · have h3 : 2 / (‖x‖ ^ 2 + 1) ≤ (1 : ℝ) / 4 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      linarith
    have h4 : (3 / 2 : ℝ) ≤ Real.sqrt (2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1) / (1 / 4)) := by
      rw [Real.le_sqrt' (by norm_num), div_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h5 : (3 / 2 : ℝ) ≤ ‖x‖ := by nlinarith
    rw [max_eq_right h3, max_eq_left (by linarith), max_eq_left (by linarith)]

/-- The norm of the point at depth `s` under a point of the unit sphere is `|1 - s|`. -/
theorem norm_polarMap_abs (p : ℝ × (ClosedOrientedManifold.sphere 2).carrier) :
    ‖polarMap p‖ = |1 - p.1| := by
  have h : ‖(p.2.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2.2
  rw [polarMap, norm_smul, h, mul_one, Real.norm_eq_abs]

/-- On the bicollar the height function is the depth. -/
theorem ballg_ballβ {p : ℝ × (ClosedOrientedManifold.sphere 2).carrier} (hp : |p.1| < 1 / 2) :
    ballg (ballβ p) = p.1 := by
  rw [abs_lt] at hp
  rw [ballβ, ballg_stereoInv, norm_neg, norm_polarMap_abs, abs_of_pos (by linarith),
    max_eq_right (by linarith)]
  ring

/-- The coordinates in `ℝ⁴` of a point of the 3-sphere depend continuously on the point. -/
theorem continuous_ballVal : Continuous ballVal :=
  continuous_subtype_val

/-- The height function is continuous. -/
theorem continuous_ballg : Continuous ballg := by
  have h3 : Continuous fun y : (BordismB.sphere 2).carrier => ballVal y 3 :=
    (EuclideanSpace.proj (3 : Fin 4)).continuous.comp continuous_ballVal
  have hpos : ∀ y : (BordismB.sphere 2).carrier, max (1 - ballVal y 3) (1 / 4) ≠ 0 := fun y =>
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  exact continuous_const.max (continuous_const.sub (Real.continuous_sqrt.comp
    ((continuous_const.add h3).div ((continuous_const.sub h3).max continuous_const) hpos)))

/-- A point of the 3-sphere is determined by its coordinates in `ℝ⁴`. -/
theorem ballVal_injective : Function.Injective ballVal :=
  Subtype.val_injective

/-- The coordinates in `ℝ⁴` of a point of the 3-sphere form a unit vector. -/
theorem norm_ballVal (y : (BordismB.sphere 2).carrier) : ‖ballVal y‖ = 1 :=
  mem_sphere_zero_iff_norm.1
    (Subtype.property (p := fun z => z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) y)

/-- At the pole the height function takes its least value `-1/2`. -/
theorem ballg_of_three_eq_one {y : (BordismB.sphere 2).carrier} (h : ballVal y 3 = 1) :
    ballg y = -1 / 2 := by
  have h4 : (3 / 2 : ℝ) ≤ Real.sqrt ((1 + 1) / max (1 - 1) (1 / 4)) := by
    rw [Real.le_sqrt' (by norm_num)]
    norm_num
  unfold ballg
  rw [h]
  exact max_eq_left (by linarith)

/-- Every point of the 3-sphere other than the pole lies over a point of space. -/
theorem eq_stereoInv_of_three_ne_one {y : (BordismB.sphere 2).carrier} (h : ballVal y 3 ≠ 1) :
    y = Knot.stereoInv (Knot.stereoProj (ballVal y)) :=
  ballVal_injective (Knot.stereoInv_stereoProj (norm_ballVal y) h).symm

/-- Every point of the 3-sphere of height less than `1/2` in absolute value lies on the
bicollar. -/
theorem mem_image_ballβ {x : (BordismB.sphere 2).carrier} (hx : |ballg x| < 1 / 2) :
    x ∈ ballβ '' {p | |p.1| < 1 / 2} := by
  have h3 : ballVal x 3 ≠ 1 := by
    intro h
    rw [ballg_of_three_eq_one h] at hx
    norm_num at hx
  have hxz := eq_stereoInv_of_three_ne_one h3
  set z := Knot.stereoProj (ballVal x) with hz
  rw [hxz, ballg_stereoInv, abs_lt] at hx
  obtain ⟨ha, hb⟩ := hx
  have h1 : -1 / 2 < 1 - ‖z‖ := by
    by_contra hcon
    rw [max_eq_left (not_lt.1 hcon)] at ha
    linarith
  rw [max_eq_right h1.le] at hb
  have hz0 : ‖z‖ ≠ 0 := by
    intro h0
    rw [h0] at hb
    linarith
  refine ⟨(1 - ‖z‖, ⟨-(‖z‖⁻¹ • z), ?_⟩), ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0]
  · change |1 - ‖z‖| < 1 / 2
    rw [abs_lt]
    constructor <;> linarith
  · rw [hxz, ballβ]
    congr 1
    simp only [polarMap]
    rw [sub_sub_cancel, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hz0, one_smul]

/-- The bicollar is injective on the depths less than `1/2` in absolute value. -/
theorem injOn_ballβ : InjOn ballβ {p | |p.1| < 1 / 2} := by
  intro p hp q hq h
  have hp1 : p.1 < 1 := (abs_lt.1 hp).2.trans (by norm_num)
  have hq1 : q.1 < 1 := (abs_lt.1 hq).2.trans (by norm_num)
  exact injOn_polarMap hp1 hq1 (neg_injective (Knot.stereoInv_injective h))

/-- The inverse stereographic projection, with values in the 3-sphere charted over the
half-space, is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞
      (Manifold.OverHalfSpace.diffeomorph (2 + 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞ ∘ Knot.stereoInv) x := by
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Knot.stereoInv x :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
      (Filter.Eventually.of_forall fun y => Knot.contMDiff_stereoInv y)
      (Knot.mfderiv_stereoInv_bijective x)
  exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) (Manifold.OverHalfSpace (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1)) h1
    ((Manifold.OverHalfSpace.diffeomorph (2 + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞).isLocalDiffeomorph _)

/-- The bicollar is a local diffeomorphism at the depths less than `1`. -/
theorem isLocalDiffeomorphAt_ballβ {p : ℝ × (ClosedOrientedManifold.sphere 2).carrier}
    (hp : p.1 < 1) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ ballβ p := by
  have h1 := isLocalDiffeomorphAt_polarMap hp
  have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun v : EuclideanSpace ℝ (Fin 3) => -v)
      (polarMap p) :=
    ((ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 3))).toDiffeomorph
      ).isLocalDiffeomorph _
  exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier
    (IsLocalDiffeomorphAt.comp (𝓡 3) (EuclideanSpace ℝ (Fin 3)) h1 h2)
    (isLocalDiffeomorphAt_stereoInv _)

/-- The reflection of space in the origin reverses orientation. -/
theorem preservesAt_neg_euclidean (x : EuclideanSpace ℝ (Fin 3)) :
    (-(Manifold.Orientation.euclidean 3)).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun v : EuclideanSpace ℝ (Fin 3) => -v) x := by
  have h : (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3)
      (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 3))) := by
    rw [Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff]
    have h2 : ((ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 3))).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = (-1 : ℝ) • LinearMap.id := by
      ext v
      simp
    rw [h2, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    norm_num
  exact Manifold.Orientation.preservesAt_neg_left_iff.2 (h x)

/-- Read on the half-line, the bicollar preserves orientation at the depths less than `1`. -/
theorem preservesAt_ballβ
    {p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier} (hp : p.1.1 0 < 1) :
    (halfLine.prod (ClosedOrientedManifold.sphere 2).orientation).PreservesAt
      (BordismB.sphere 2).orientation
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        ballβ (q.1.1 0, q.2)) p := by
  have hd1 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3)
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        polarMap (q.1.1 0, q.2)) p :=
    (contMDiff_polarMap.comp ((Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).prodMk
      contMDiff_snd)).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt (𝓡 3) (𝓡 3) (fun v : EuclideanSpace ℝ (Fin 3) => -v)
      (polarMap (p.1.1 0, p.2)) :=
    (ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 3))).toDiffeomorph.mdifferentiable
      (n := ∞) (by simp) _
  have hd3 : MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv (-(polarMap (p.1.1 0, p.2))) :=
    Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)
  have h12 := Manifold.Orientation.PreservesAt.comp (preservesAt_neg_euclidean _)
    (preservesAt_neg_polarMap hp) hd2 hd1
  have h123 := Manifold.Orientation.PreservesAt.comp (Knot.preserves_stereoInv _) h12 hd3
    (hd2.comp p hd1)
  exact (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _
    (MDifferentiableAt.comp p (g := Knot.stereoInv) hd3 (hd2.comp p hd1))).2 h123

/-- The cut of the 3-sphere along its equator, with the bicollar `ballβ` and the height
`ballg`. -/
theorem exists_ballCut :
    ∃ D : BicollarCut (BordismB.sphere 2) (ClosedOrientedManifold.sphere 2),
      D.β = ballβ ∧ D.g = ballg ∧ D.δ = 1 / 2 ∧ D.a = 1 / 8 := by
  obtain ⟨κ, hκ, hd, hκ0, hκlt⟩ := Manifold.exists_contDiff_squeeze (c := 1 / 2) (by norm_num)
  refine ⟨{
    β := ballβ
    g := ballg
    δ := 1 / 2
    κ := κ
    a := 1 / 8
    δ_pos := by norm_num
    continuous_g := continuous_ballg
    isLocalDiffeomorphAt_β := fun p hp =>
      isLocalDiffeomorphAt_ballβ ((abs_lt.1 hp).2.trans (by norm_num))
    injOn_β := injOn_ballβ
    preservesAt_β := fun p hp => preservesAt_ballβ (hp.trans (by norm_num))
    g_β := fun p hp => ballg_ballβ hp
    cover := fun x hx => mem_image_ballβ hx
    g_inCollar := fun p _ => isEmptyElim p.2
    g_outCollar := fun p => isEmptyElim p.2
    contDiff_κ := hκ
    deriv_κ_pos := hd
    a_pos := by norm_num
    κ_of_le := fun t ht => hκ0 t (by linarith)
    κ_lt := hκlt }, rfl, rfl, rfl, rfl⟩

/-! ### The ball from the cut -/

open Knot (stereoInv stereoProj coords3)

open FurtherProofs.DInvariant.Skein (ofCoords3)

/-- The last coordinate of a point of the 3-sphere is at most `1`. -/
theorem ballVal_three_le_one (y : (BordismB.sphere 2).carrier) : ballVal y 3 ≤ 1 := by
  have h := Knot.norm_sq_eq_sum_four (ballVal y)
  rw [norm_ballVal] at h
  nlinarith [sq_nonneg (ballVal y 0), sq_nonneg (ballVal y 1), sq_nonneg (ballVal y 2),
    sq_nonneg (ballVal y 3 - 1)]

/-- The height function is nonnegative exactly on the lower hemisphere. -/
theorem ballg_nonneg_iff (y : (BordismB.sphere 2).carrier) : 0 ≤ ballg y ↔ ballVal y 3 ≤ 0 := by
  have hm : (0 : ℝ) < max (1 - ballVal y 3) (1 / 4) := lt_max_of_lt_right (by norm_num)
  unfold ballg
  rw [le_max_iff]
  have h0 : ¬ (0 : ℝ) ≤ -1 / 2 := by norm_num
  simp only [h0, false_or, sub_nonneg]
  rw [Real.sqrt_le_iff, one_pow, div_le_one hm, le_max_iff]
  simp only [zero_le_one, true_and]
  constructor
  · rintro (h | h) <;> linarith [ballVal_three_le_one y]
  · intro h
    exact Or.inl (by linarith)

/-- The height function is positive exactly on the open lower hemisphere. -/
theorem ballg_pos_iff (y : (BordismB.sphere 2).carrier) : 0 < ballg y ↔ ballVal y 3 < 0 := by
  have hm : (0 : ℝ) < max (1 - ballVal y 3) (1 / 4) := lt_max_of_lt_right (by norm_num)
  unfold ballg
  rw [lt_max_iff]
  have h0 : ¬ (0 : ℝ) < -1 / 2 := by norm_num
  simp only [h0, false_or, sub_pos]
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one hm, lt_max_iff]
  constructor
  · rintro (h | h) <;> linarith [ballVal_three_le_one y]
  · intro h
    exact Or.inl (by linarith)

/-- The point of space under a point of the 3-sphere: minus its stereographic projection. -/
def ballProj (y : (BordismB.sphere 2).carrier) : ℝ × ℝ × ℝ :=
  coords3 (-(stereoProj (ballVal y)))

/-- The point of the 3-sphere over a point of space: the inverse stereographic projection of
the opposite point. -/
def ballLift (p : ℝ × ℝ × ℝ) : (BordismB.sphere 2).carrier :=
  stereoInv (-(ofCoords3 p))

/-- The point of `ℝ⁴` under the lift of a point of space. -/
theorem ballVal_ballLift (p : ℝ × ℝ × ℝ) :
    ballVal (ballLift p) = (stereoInv (-(ofCoords3 p)) : EuclideanSpace ℝ (Fin 4)) := rfl

/-- The lift of a point of space lies over it. -/
theorem ballProj_ballLift (p : ℝ × ℝ × ℝ) : ballProj (ballLift p) = p := by
  unfold ballProj
  rw [ballVal_ballLift, Knot.stereoProj_stereoInv, neg_neg, Skein.coords3_ofCoords3]

/-- A point of the 3-sphere other than the pole is the lift of the point under it. -/
theorem ballLift_ballProj {y : (BordismB.sphere 2).carrier} (hy : ballVal y 3 ≠ 1) :
    ballLift (ballProj y) = y := by
  apply ballVal_injective
  rw [ballVal_ballLift]
  unfold ballProj
  rw [Skein.ofCoords3_coords3, neg_neg, Knot.stereoInv_stereoProj (norm_ballVal y) hy]

/-- The square of the norm of the point of Euclidean space with given coordinates. -/
theorem norm_sq_neg_ofCoords3 (p : ℝ × ℝ × ℝ) :
    ‖-(ofCoords3 p)‖ ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  rw [norm_neg, Knot.norm_sq_eq_sum_three, Skein.ofCoords3_apply]
  rfl

/-- The last coordinate of the lift of a point of space. -/
theorem ballVal_ballLift_three (p : ℝ × ℝ × ℝ) :
    ballVal (ballLift p) 3 =
      (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 1) / (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1) := by
  rw [ballVal_ballLift, Knot.stereoInv_apply, norm_sq_neg_ofCoords3]
  rfl

/-- The height of the lift of a point of space is nonnegative exactly on the closed ball. -/
theorem ballg_ballLift_nonneg_iff (p : ℝ × ℝ × ℝ) :
    0 ≤ ballg (ballLift p) ↔ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 := by
  have hpos : (0 : ℝ) < p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1 := by positivity
  rw [ballg_nonneg_iff, ballVal_ballLift_three, div_le_iff₀ hpos, zero_mul, sub_nonpos]

/-- The height of the lift of a point of space is positive exactly on the open ball. -/
theorem ballg_ballLift_pos_iff (p : ℝ × ℝ × ℝ) :
    0 < ballg (ballLift p) ↔ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1 := by
  have hpos : (0 : ℝ) < p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1 := by positivity
  rw [ballg_pos_iff, ballVal_ballLift_three, div_lt_iff₀ hpos, zero_mul, sub_neg]

/-- The identity from the 3-sphere to the 3-sphere charted over the half-space. -/
def s3Diffeo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯
    (BordismB.sphere 2).carrier :=
  Manifold.OverHalfSpace.diffeomorph (2 + 1) _ ∞

/-- The lift of the points of space to the 3-sphere is smooth. -/
theorem contMDiff_ballLift : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ ballLift :=
  s3Diffeo.contMDiff.comp (Knot.contMDiff_stereoInv.comp (-ofCoords3).contMDiff)

/-- The point of `ℝ⁴` under a point of the 3-sphere depends smoothly on it. -/
theorem contMDiff_ballVal :
    ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ ballVal := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_coe_sphere.comp s3Diffeo.symm.contMDiff

/-- The stereographic projection is smooth at every point of `ℝ⁴` with `y₃ ≠ 1`. -/
theorem contDiffAt_stereoProj {v : EuclideanSpace ℝ (Fin 4)} (hv : v 3 ≠ 1) :
    ContDiffAt ℝ ∞ stereoProj v := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  have h1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) => (1 - z 3)⁻¹) v :=
    (contDiffAt_const.sub (hc 3).contDiffAt).inv (sub_ne_zero.2 (Ne.symm hv))
  have h2 : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 4) => (!₂[z 0, z 1, z 2] : EuclideanSpace ℝ (Fin 3))) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
  exact h1.smul h2.contDiffAt

/-- The point of space under a point of the 3-sphere other than the pole depends smoothly on
it. -/
theorem contMDiffAt_ballProj {y : (BordismB.sphere 2).carrier} (hy : ballVal y 3 ≠ 1) :
    ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ballProj y := by
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun v : EuclideanSpace ℝ (Fin 4) => coords3 (-(stereoProj v))) (ballVal y) :=
    (coords3.contDiff.contDiffAt.comp _ (contDiffAt_stereoProj hy).neg).contMDiffAt
  exact h1.comp y (contMDiff_ballVal y)

/-- The lift of the points of space to the 3-sphere reverses orientation. -/
theorem preserves_neg_ballLift :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (-(BordismB.sphere 2).orientation) ballLift := by
  intro p
  have h1 := preserves_ofCoords3 p
  have h2 := (preservesAt_neg_euclidean (ofCoords3 p)).of_neg_left
  have h3 := (Knot.preserves_stereoInv (-(ofCoords3 p))).neg
  have h4 : (-(Manifold.sphereOrientation 3)).PreservesAt (-(BordismB.sphere 2).orientation)
      s3Diffeo (stereoInv (-(ofCoords3 p))) :=
    (Manifold.ModelChange.preserves_equiv _ _ (Manifold.sphereOrientation 3) _).neg
  have d1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ofCoords3 p :=
    (ofCoords3.contMDiff (n := ∞)).mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt (𝓡 3) (𝓡 3) (fun x : EuclideanSpace ℝ (Fin 3) => -x)
      (ofCoords3 p) :=
    ((ContinuousLinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 3))).contDiff.contMDiff
      (n := ∞)).mdifferentiableAt (by simp)
  have d3 : MDifferentiableAt (𝓡 3) (𝓡 3) stereoInv (-(ofCoords3 p)) :=
    Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)
  have d4 : MDifferentiableAt (𝓡 3) (𝓡∂ (2 + 1)) s3Diffeo (stereoInv (-(ofCoords3 p))) :=
    s3Diffeo.contMDiff.mdifferentiableAt (by simp)
  have h12 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (-(Manifold.Orientation.euclidean 3)) (fun q : ℝ × ℝ × ℝ => -(ofCoords3 q)) p :=
    Manifold.Orientation.PreservesAt.comp (g := fun x : EuclideanSpace ℝ (Fin 3) => -x)
      (f := ofCoords3) h2 h1 d2 d1
  have d12 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q : ℝ × ℝ × ℝ => -(ofCoords3 q)) p :=
    MDifferentiableAt.comp p (g := fun x : EuclideanSpace ℝ (Fin 3) => -x) (f := ofCoords3)
      d2 d1
  have h123 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (-(Manifold.sphereOrientation 3)) (fun q : ℝ × ℝ × ℝ => stereoInv (-(ofCoords3 q))) p :=
    Manifold.Orientation.PreservesAt.comp (g := stereoInv)
      (f := fun q : ℝ × ℝ × ℝ => -(ofCoords3 q)) h3 h12 d3 d12
  exact Manifold.Orientation.PreservesAt.comp (g := s3Diffeo)
    (f := fun q : ℝ × ℝ × ℝ => stereoInv (-(ofCoords3 q))) h4 h123 d4
    (MDifferentiableAt.comp p (g := stereoInv) (f := fun q : ℝ × ℝ × ℝ => -(ofCoords3 q))
      d3 d12)

/-- The point of space under a point of the 3-sphere other than the pole: the passage to it
reverses orientation. -/
theorem preservesAt_neg_ballProj {y : (BordismB.sphere 2).carrier} (hy : ballVal y 3 ≠ 1) :
    (-(BordismB.sphere 2).orientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ballProj y := by
  have hy' : ballVal (ballLift (ballProj y)) 3 ≠ 1 := by rw [ballLift_ballProj hy]; exact hy
  have h1 := preserves_neg_ballLift (ballProj y)
  have h2 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (ballProj ∘ ballLift)
      (ballProj y) := by
    have h : ballProj ∘ ballLift = id := funext ballProj_ballLift
    rw [h]
    exact Manifold.Orientation.preservesAt_id _ _
  have h3 := Manifold.Orientation.PreservesAt.of_comp_right (j := ballLift) (ψ := ballProj) h1 h2
    ((contMDiffAt_ballProj hy').mdifferentiableAt (by simp))
    (contMDiff_ballLift.mdifferentiableAt (by simp))
  rwa [ballLift_ballProj hy] at h3

/-- The coordinates of Euclidean 3-space carry its standard orientation to that of space. -/
theorem preserves_coords3 :
    (Manifold.Orientation.euclidean 3).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) coords3 := by
  intro v
  have h1 := preserves_ofCoords3 (coords3 v)
  have h2 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (coords3 ∘ ofCoords3)
      (coords3 v) := by
    have h : (coords3 ∘ ofCoords3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = id :=
      funext Skein.coords3_ofCoords3
    rw [h]
    exact Manifold.Orientation.preservesAt_id _ _
  have h3 := Manifold.Orientation.PreservesAt.of_comp_right (j := ofCoords3) (ψ := coords3) h1 h2
    ((coords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))
    ((ofCoords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))
  rwa [Skein.ofCoords3_coords3] at h3

/-- The point of space under a point of the bicollar. -/
theorem ballProj_ballβ (p : ℝ × (ClosedOrientedManifold.sphere 2).carrier) :
    ballProj (ballβ p) = coords3 (polarMap p) := by
  have h : ballVal (ballβ p) = (stereoInv (-(polarMap p)) : EuclideanSpace ℝ (Fin 4)) := rfl
  unfold ballProj
  rw [h, Knot.stereoProj_stereoInv, neg_neg]

section Cut

variable (D : BicollarCut (BordismB.sphere 2) (ClosedOrientedManifold.sphere 2))

/-- The map of the upper part of the cut of the 3-sphere to space. -/
def ballMap (w : D.Carrier) : ℝ × ℝ × ℝ := ballProj (D.incl w)

variable {D}

/-- The points of the upper part of the cut lie on the lower hemisphere. -/
theorem ballVal_incl_le (hg : D.g = ballg) (w : D.Carrier) : ballVal (D.incl w) 3 ≤ 0 := by
  have h := D.g_incl_nonneg w
  rw [hg] at h
  exact (ballg_nonneg_iff _).1 h

/-- The points of the upper part of the cut are not the pole. -/
theorem ballVal_incl_ne (hg : D.g = ballg) (w : D.Carrier) : ballVal (D.incl w) 3 ≠ 1 := by
  have h := ballVal_incl_le hg w
  intro h1
  rw [h1] at h
  norm_num at h

/-- The map of the upper part of the cut to space is smooth. -/
theorem contMDiff_ballMap (hg : D.g = ballg) :
    ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ballMap D) := fun w =>
  (contMDiffAt_ballProj (ballVal_incl_ne hg w)).comp w (D.contMDiff_incl w)

/-- A point of the upper part of the cut is the lift of its image in space. -/
theorem ballLift_ballMap (hg : D.g = ballg) (w : D.Carrier) :
    ballLift (ballMap D w) = D.incl w :=
  ballLift_ballProj (ballVal_incl_ne hg w)

/-- The map of the upper part of the cut to space is injective. -/
theorem injective_ballMap (hg : D.g = ballg) : Function.Injective (ballMap D) := by
  intro w w' h
  apply D.injective_incl
  rw [← ballLift_ballMap hg w, ← ballLift_ballMap hg w', h]

/-- The image of the upper part of the cut lies in the closed unit ball. -/
theorem ballMap_mem (hg : D.g = ballg) (w : D.Carrier) :
    (ballMap D w).1 ^ 2 + (ballMap D w).2.1 ^ 2 + (ballMap D w).2.2 ^ 2 ≤ 1 := by
  rw [← ballg_ballLift_nonneg_iff, ballLift_ballMap hg, ← hg]
  exact D.g_incl_nonneg w

/-- The image of the upper part of the cut is the closed unit ball. -/
theorem range_ballMap (hg : D.g = ballg) :
    range (ballMap D) = {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    exact ballMap_mem hg w
  · intro hp
    have h : 0 ≤ D.g (ballLift p) := by
      rw [hg]
      exact (ballg_ballLift_nonneg_iff p).2 hp
    exact ⟨D.point (ballLift p) h, ballProj_ballLift p⟩

/-- Near the new end, the map of the upper part of the cut to space is given in the collar by
polar coordinates. -/
theorem ballMap_inCollar (hβ : D.β = ballβ)
    {q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier}
    (hq : Manifold.halfLineCoord q.1 ≤ D.a) :
    ballMap D (D.inCollar q) = coords3 (polarMap (q.1.1 0, q.2)) := by
  unfold ballMap
  rw [D.incl_inCollar_of_le hq, hβ, ballProj_ballβ]

/-- The map of the upper part of the cut to space carries the opposite of the orientation of
the cut to the standard orientation of space. -/
theorem preserves_neg_ballMap (hβ : D.β = ballβ) (hg : D.g = ballg) :
    (-D.orientation).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (ballMap D) := by
  intro w
  have hd : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (ballMap D) w :=
    (contMDiff_ballMap hg w).mdifferentiableAt (by simp)
  rcases (D.g_incl_nonneg w).lt_or_eq with hx | hx
  · have hA := (D.preservesAt_incl hx).neg
    have hB := preservesAt_neg_ballProj (ballVal_incl_ne hg w)
    exact Manifold.Orientation.PreservesAt.comp (g := ballProj) (f := D.incl) hB hA
      ((contMDiffAt_ballProj (ballVal_incl_ne hg w)).mdifferentiableAt (by simp))
      ((D.contMDiff_incl w).mdifferentiableAt (by simp))
  · obtain ⟨y, rfl⟩ := D.exists_inCollar_eq hx.symm
    set p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier :=
      (Manifold.halfLineMk 0, y) with hp
    have hp0 : p.1.1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
    have hE := preservesAt_neg_polarMap (p := p) (by rw [hp0]; exact one_pos)
    have hC := (preserves_coords3 (polarMap (p.1.1 0, p.2))).neg
    have d1 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3)
        (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
          polarMap (q.1.1 0, q.2)) p := by
      have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
          (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
            (Manifold.halfLineCoord q.1, q.2)) :=
        (Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
      exact (contMDiff_polarMap.comp h1).mdifferentiableAt (by simp)
    have hEC : (halfLine.prod (ClosedOrientedManifold.sphere 2).orientation).PreservesAt
        (-(Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation))
        (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
          coords3 (polarMap (q.1.1 0, q.2))) p :=
      Manifold.Orientation.PreservesAt.comp (g := coords3)
        (f := fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
          polarMap (q.1.1 0, q.2)) hC hE
        ((coords3.contMDiff (n := ∞)).mdifferentiableAt (by simp)) d1
    have hev : (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        coords3 (polarMap (q.1.1 0, q.2))) =ᶠ[𝓝 p] ballMap D ∘ D.inCollar := by
      have hopen : IsOpen {q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier |
          Manifold.halfLineCoord q.1 < D.a} :=
        isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
      have hmem : p ∈ {q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier |
          Manifold.halfLineCoord q.1 < D.a} := by
        change p.1.1 0 < D.a
        rw [hp0]
        exact D.a_pos
      filter_upwards [hopen.mem_nhds hmem] with q hq
      exact (ballMap_inCollar hβ (le_of_lt hq)).symm
    have hcomp := hEC.congr_of_eventuallyEq hev
    have h3 := Manifold.Orientation.PreservesAt.of_comp_right (j := D.inCollar) (ψ := ballMap D)
      (D.preserves_inCollar p) hcomp hd
      ((D.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp))
    exact h3.of_neg_right

/-- The collar of the new end is radial: the image in space of the point at depth `t < 1/8`
under the point `x` of the sphere is `(1 - t) x`. -/
theorem ballMap_inCollar_radial (hβ : D.β = ballβ) (ha : D.a = 1 / 8)
    (u : EuclideanHalfSpace 1) (hu : u.1 0 < 1 / 8)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    ballMap D (D.inCollar (u, x)) =
      ((1 - u.1 0) * x.1 0, (1 - u.1 0) * x.1 1, (1 - u.1 0) * x.1 2) := by
  have hq : Manifold.halfLineCoord (u, x).1 ≤ D.a := by
    rw [ha]
    exact le_of_lt hu
  rw [ballMap_inCollar hβ hq]
  simp [polarMap, Knot.coords3_apply]

/-- The inverse of the map of the upper part of the cut onto the closed unit ball; outside the
ball its value is the centre. -/
def ballInv (hg : D.g = ballg) (p : ℝ × ℝ × ℝ) : D.Carrier :=
  if h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 then
    D.point (ballLift p) (by rw [hg]; exact (ballg_ballLift_nonneg_iff p).2 h)
  else
    D.point (ballLift 0) (by rw [hg]; exact (ballg_ballLift_nonneg_iff 0).2 (by norm_num))

/-- On the closed ball, the inverse map followed by the inclusion into the 3-sphere is the
lift. -/
theorem incl_ballInv (hg : D.g = ballg) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) : D.incl (ballInv hg p) = ballLift p := by
  unfold ballInv
  rw [dif_pos hp]
  rfl

/-- The inverse map is a left inverse of the map to space. -/
theorem ballInv_ballMap (hg : D.g = ballg) (w : D.Carrier) : ballInv hg (ballMap D w) = w := by
  apply D.injective_incl
  rw [incl_ballInv hg (ballMap_mem hg w), ballLift_ballMap hg]

/-- On the closed ball, the inverse map is a right inverse of the map to space. -/
theorem ballMap_ballInv (hg : D.g = ballg) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) : ballMap D (ballInv hg p) = p := by
  unfold ballMap
  rw [incl_ballInv hg hp, ballProj_ballLift]

/-- The inverse map is smooth at the points of the open ball. -/
theorem contMDiffAt_ballInv (hg : D.g = ballg) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (ballInv hg) p := by
  have hopen : IsOpen {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hev : D.incl ∘ ballInv hg =ᶠ[𝓝 p] ballLift := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact incl_ballInv hg (le_of_lt hq)
  have hpos : 0 < D.g (D.incl (ballInv hg p)) := by
    rw [incl_ballInv hg (le_of_lt hp), hg]
    exact (ballg_ballLift_pos_iff p).2 hp
  have hcont : ContinuousAt (ballInv hg) p := by
    rw [D.isEmbedding_incl.continuousAt_iff]
    exact (contMDiff_ballLift.continuous.continuousAt).congr hev.symm
  refine ((D.isLocalDiffeomorphAt_incl hpos).contMDiffAt_comp_iff_left hcont).1 ?_
  exact (contMDiff_ballLift p).congr_of_eventuallyEq hev

/-- The inverse map carries the standard orientation of space to the opposite of the
orientation of the cut, at the points of the open ball. -/
theorem preservesAt_neg_ballInv (hβ : D.β = ballβ) (hg : D.g = ballg) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (-D.orientation) (ballInv hg) p := by
  have h1 := preserves_neg_ballMap hβ hg (ballInv hg p)
  have h2 : (-D.orientation).PreservesAt (-D.orientation) (ballInv hg ∘ ballMap D)
      (ballInv hg p) := by
    have h : ballInv hg ∘ ballMap D = id := funext (ballInv_ballMap hg)
    rw [h]
    exact Manifold.Orientation.preservesAt_id _ _
  have hp' := ballMap_ballInv hg (le_of_lt hp)
  have h3 := Manifold.Orientation.PreservesAt.of_comp_right (j := ballMap D) (ψ := ballInv hg)
    h1 h2 (by rw [hp']; exact (contMDiffAt_ballInv hg hp).mdifferentiableAt (by simp))
    ((contMDiff_ballMap hg _).mdifferentiableAt (by simp))
  rwa [hp'] at h3

end Cut

/-- The closed unit ball of space is a bordism from the empty surface to the sphere, with a
radial collar: there are a bordism `W`, a map `ι` of `W` onto the ball and its inverse `σ`. -/
theorem exists_ballBordism :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2))
      (ι : W.carrier → ℝ × ℝ × ℝ) (σ : ℝ × ℝ × ℝ → W.carrier),
      (ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι ∧ Function.Injective ι ∧
        range ι = {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} ∧
        W.orientation.Preserves
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι) ∧
      (∀ u : EuclideanHalfSpace 1, u.1 0 < 1 / 8 →
        ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
          ι (W.outCollar (u, x)) =
            ((1 - u.1 0) * x.1 0, (1 - u.1 0) * x.1 1, (1 - u.1 0) * x.1 2)) ∧
      (∀ w, σ (ι w) = w) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ σ
        {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} ∧
      ∀ p : ℝ × ℝ × ℝ, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1 →
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          W.orientation σ p := by
  obtain ⟨D, hβ, hg, -, ha⟩ := exists_ballCut
  exact ⟨D.bordism.reverse, ballMap D, ballInv hg,
    ⟨contMDiff_ballMap hg, injective_ballMap hg, range_ballMap hg, preserves_neg_ballMap hβ hg⟩,
    fun u hu x => ballMap_inCollar_radial hβ ha u hu x, ballInv_ballMap hg,
    fun p hp => (contMDiffAt_ballInv hg hp).contMDiffWithinAt,
    fun p hp => preservesAt_neg_ballInv hβ hg hp⟩

end FurtherProofs.DInvariant.CGP.UnitBall
