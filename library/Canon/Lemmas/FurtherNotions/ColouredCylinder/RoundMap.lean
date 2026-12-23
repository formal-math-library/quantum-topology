/-
The rounded piece of the cylinder over a superlevel set.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.HeightChange
import Canon.Lemmas.FurtherNotions.ColouredCylinder.RegularRegion
import Canon.Lemmas.FurtherNotions.CylinderAction.Slice
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The rounded piece of a cylinder

Let `u ≤ 1` be a smooth function on a closed surface `S` with `0` as a regular value.  The region
`(4 t - 2)² ≤ u x` of the cylinder `[0, 1] × S` is a bordism whose boundary is the double of the
surface `0 ≤ u`, and its interior is the thickened surface `0 < u`.

## Main definitions

* `FurtherNotions.ColouredCylinder.roundHeight S u`: the function `u x - (4 t - 2)²`.
* `FurtherNotions.ColouredCylinder.roundMap S u`: the thickened surface in the region.

## Main results

* `FurtherNotions.ColouredCylinder.exists_isOutgoingRegion_round`: the region is a bordism.
-/

open scoped Manifold ContDiff
open BordismB Manifold Set Skein

noncomputable section

namespace FurtherNotions.ColouredCylinder

variable (S : ClosedOrientedManifold 2) (u : S.carrier → ℝ)

/-- The height function of the rounded piece, positive inside. -/
def roundHeight (z : (cylinder S).carrier) : ℝ :=
  u (cylinderDiffeomorph S z).2 - (4 * ((cylinderDiffeomorph S z).1 : ℝ) - 2) ^ 2

variable {S u}

/-- The height function at the point of height `t` over `x`. -/
theorem roundHeight_cylinderPoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : S.carrier) :
    roundHeight S u (CGP.cylinderPoint S t x) = u x - (4 * t - 2) ^ 2 := by
  rw [roundHeight, CGP.cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ ht]

/-- The height function is smooth. -/
theorem contMDiff_roundHeight (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ (roundHeight S u) := by
  have h1 : ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) ∞ (cylinderDiffeomorph S) :=
    (cylinderDiffeomorph S).contMDiff
  have h2 : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞
      fun z => ((cylinderDiffeomorph S z).1 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp h1)
  have h3 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => (4 * s - 2) ^ 2 :=
    (((contDiff_const.mul contDiff_id).sub contDiff_const).pow 2).contMDiff
  exact (hu.comp (contMDiff_snd.comp h1)).sub (h3.comp h2)

/-- The points of the cylinder above height `-3` are interior points. -/
theorem exists_cylinderPoint_of_roundHeight (h1 : ∀ x, u x ≤ 1) {z : (cylinder S).carrier}
    (hz : -3 < roundHeight S u z) :
    ∃ t ∈ Ioo (0 : ℝ) 1, z = CGP.cylinderPoint S t (CGP.cylinderProj S z) := by
  obtain ⟨t, ht, e⟩ := CGP.exists_eq_cylinderPoint S z
  rw [e, roundHeight_cylinderPoint ht] at hz
  have h2 := h1 (CGP.cylinderProj S z)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, e⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

/-- A point of the cylinder strictly between the ends is an interior point. -/
theorem isInteriorPoint_cylinderPoint {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : S.carrier) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (CGP.cylinderPoint S t x) := by
  obtain ⟨s, rfl⟩ := Real.range_sigmoid ▸ ht
  exact CylinderAction.isInteriorPoint_slice S CylinderAction.isHeight_sigmoid (x, s)

/-- The height function has no critical point at height `0`. -/
theorem not_isCriticalPoint_roundHeight (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u) (h1 : ∀ x, u x ≤ 1)
    (hreg : ∀ x, u x = 0 → ¬ IsCriticalPoint (𝓡 2) u x) {z : (cylinder S).carrier}
    (hz : roundHeight S u z = 0) : ¬ IsCriticalPoint (𝓡∂ (2 + 1)) (roundHeight S u) z := by
  rintro ⟨hd, hc⟩
  obtain ⟨t, ht, e⟩ := exists_cylinderPoint_of_roundHeight h1 (z := z) (by rw [hz]; norm_num)
  set x := CGP.cylinderProj S z
  have ht' := Ioo_subset_Icc_self ht
  -- along the line
  have hv : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (fun s : ℝ => CGP.cylinderPoint S s x) t :=
    ((CGP.contMDiffOn_cylinderPoint S).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hh : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ (CGP.cylinderPoint S t) :=
    CGP.contMDiff_cylinderPoint_right S ht
  have hD : HasMFDerivAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (roundHeight S u) (CGP.cylinderPoint S t x) 0 := by
    rw [← e]
    exact hc ▸ hd.hasMFDerivAt
  have e1 : HasDerivAt (fun s : ℝ => u x - (4 * s - 2) ^ 2) 0 t := by
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun s : ℝ => roundHeight S u (CGP.cylinderPoint S s x)) t (0 : ℝ →L[ℝ] ℝ) := by
      have h3 := HasMFDerivAt.comp t hD (hv.mdifferentiableAt (by simp)).hasMFDerivAt
      rwa [ContinuousLinearMap.zero_comp] at h3
    have h4 : HasFDerivAt (fun s : ℝ => roundHeight S u (CGP.cylinderPoint S s x))
        (0 : ℝ →L[ℝ] ℝ) t := hasMFDerivAt_iff_hasFDerivAt.1 h2
    refine HasDerivAt.congr_of_eventuallyEq (by simpa using h4.hasDerivAt) ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (roundHeight_cylinderPoint (Ioo_subset_Icc_self hs) x).symm
  have e2 : HasDerivAt (fun s : ℝ => u x - (4 * s - 2) ^ 2) (-(2 * (4 * t - 2) * 4)) t := by
    have h2 : HasDerivAt (fun s : ℝ => 4 * s - 2) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).sub_const 2
    simpa using (h2.pow 2).const_sub (u x)
  have ht2 : 4 * t - 2 = 0 := by linarith [e1.unique e2]
  have hux : u x = 0 := by
    rw [e, roundHeight_cylinderPoint ht', ht2] at hz
    simpa using hz
  -- along the surface
  refine hreg x hux ⟨(hu x).mdifferentiableAt (by simp), ?_⟩
  have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) u x
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    have h3 := HasMFDerivAt.comp x hD ((hh x).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h3
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    rw [Function.comp_apply, roundHeight_cylinderPoint ht', ht2]
    simp
  exact h2.mfderiv

/-- **The rounded piece is a bordism** from the empty manifold to its boundary, with the points of
positive height as its interior. -/
theorem exists_isOutgoingRegion_round (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u) (h1 : ∀ x, u x ≤ 1)
    (hreg : ∀ x, u x = 0 → ¬ IsCriticalPoint (𝓡 2) u x) :
    ∃ (T : ClosedOrientedManifold 2) (H : BordismB (ClosedOrientedManifold.empty 2) T)
      (j : H.carrier → (cylinder S).carrier),
      IsOutgoingRegion (cylinder S).orientation {z | 0 ≤ roundHeight S u z} H j ∧
        ∀ w, 0 < roundHeight S u (j w) ↔ w ∈ (𝓡∂ (2 + 1)).interior H.carrier :=
  exists_isOutgoingRegion_of_regular (cylinder S) (contMDiff_roundHeight hu) (a := -3)
    (by norm_num) (fun z hz => by
      obtain ⟨t, ht, e⟩ := exists_cylinderPoint_of_roundHeight h1 hz
      rw [e]
      exact isInteriorPoint_cylinderPoint ht _)
    fun z hz => not_isCriticalPoint_roundHeight hu h1 hreg hz

variable (u) in
/-- The height in the cylinder of the point `(x, t)` of the thickened surface. -/
def roundLevel (q : S.carrier × ℝ) : ℝ := (2 + √(u q.1) * (2 * Real.sigmoid q.2 - 1)) / 4

variable (S u) in
/-- The thickened surface in the rounded piece. -/
def roundMap (q : S.carrier × ℝ) : (cylinder S).carrier :=
  CGP.cylinderPoint S (roundLevel u q) q.1

/-- The heights lie between the ends of the cylinder. -/
theorem roundLevel_mem (h1 : ∀ x, u x ≤ 1) (q : S.carrier × ℝ) :
    roundLevel u q ∈ Ioo (0 : ℝ) 1 := by
  have h2 : √(u q.1) ≤ 1 := Real.sqrt_le_one.2 (h1 q.1)
  have h3 := Real.sqrt_nonneg (u q.1)
  have h4 := Real.sigmoid_pos q.2
  have h5 := Real.sigmoid_lt_one q.2
  constructor <;> rw [roundLevel] <;> nlinarith

/-- The height function on the thickened surface. -/
theorem roundHeight_roundMap (h1 : ∀ x, u x ≤ 1) {q : S.carrier × ℝ} (h0 : 0 ≤ u q.1) :
    roundHeight S u (roundMap S u q) = u q.1 * (1 - (2 * Real.sigmoid q.2 - 1) ^ 2) := by
  rw [roundMap, roundHeight_cylinderPoint (Ioo_subset_Icc_self (roundLevel_mem h1 q)), roundLevel]
  linear_combination -(2 * Real.sigmoid q.2 - 1) ^ 2 * Real.sq_sqrt h0

/-- The thickened surface lies inside the rounded piece. -/
theorem roundHeight_roundMap_pos (h1 : ∀ x, u x ≤ 1) {q : S.carrier × ℝ} (h0 : 0 < u q.1) :
    0 < roundHeight S u (roundMap S u q) := by
  rw [roundHeight_roundMap h1 h0.le]
  refine mul_pos h0 ?_
  nlinarith [Real.sigmoid_pos q.2, Real.sigmoid_lt_one q.2]

/-- The thickened surface lies injectively in the rounded piece. -/
theorem injOn_roundMap (h1 : ∀ x, u x ≤ 1) : InjOn (roundMap S u) {q | 0 < u q.1} := by
  rintro ⟨x, t⟩ (hx : 0 < u x) ⟨y, s⟩ - e
  obtain ⟨e1, e2⟩ := CGP.cylinderPoint_inj S (Ioo_subset_Icc_self (roundLevel_mem h1 _))
    (Ioo_subset_Icc_self (roundLevel_mem h1 _)) e
  obtain rfl : x = y := e2
  refine Prod.ext rfl (Real.sigmoid_injective ?_)
  have h2 := (Real.sqrt_pos.2 hx).ne'
  simp only [roundLevel] at e1
  have h3 : √(u x) * (Real.sigmoid t - Real.sigmoid s) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h2)

/-- The thickened surface fills the inside of the rounded piece. -/
theorem exists_roundMap_eq {z : (cylinder S).carrier}
    (hz : 0 < roundHeight S u z) : ∃ q : S.carrier × ℝ, 0 < u q.1 ∧ roundMap S u q = z := by
  obtain ⟨t, ht, e⟩ := CGP.exists_eq_cylinderPoint S z
  set x := CGP.cylinderProj S z
  rw [e, roundHeight_cylinderPoint ht] at hz
  have hx : 0 < u x := by nlinarith [sq_nonneg (4 * t - 2)]
  have h2 := Real.sqrt_pos.2 hx
  have h3 : |4 * t - 2| < √(u x) :=
    (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; linarith)
  have h4 : (1 + (4 * t - 2) / √(u x)) / 2 ∈ Ioo (0 : ℝ) 1 := by
    have h5 : |(4 * t - 2) / √(u x)| < 1 := by
      rw [abs_div, abs_of_pos h2, div_lt_one h2]
      exact h3
    rw [abs_lt] at h5
    constructor <;> linarith
  obtain ⟨s, hs⟩ := Real.range_sigmoid ▸ h4
  refine ⟨(x, s), hx, ?_⟩
  rw [e, roundMap, roundLevel]
  congr 1
  simp only [hs]
  field_simp
  ring

/-- The thickened surface keeps its orientation in the cylinder. -/
theorem preservesAt_cylinderPoint {q : S.carrier × ℝ} (hq : q.2 ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞
      (fun q : S.carrier × ℝ => CGP.cylinderPoint S q.2 q.1) q ∧
    (thickenedOrientation S.orientation).PreservesAt (cylinder S).orientation
      (fun q => CGP.cylinderPoint S q.2 q.1) q := by
  have hc : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞
      (fun q : S.carrier × ℝ => CGP.cylinderPoint S q.2 q.1) q :=
    ((CGP.contMDiffOn_cylinderPoint S).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hq, mem_univ q.1⟩)).comp q
      (contMDiffAt_snd.prodMk contMDiffAt_fst)
  refine ⟨hc, ?_⟩
  obtain ⟨x, t⟩ := q
  obtain ⟨s, rfl⟩ := Real.range_sigmoid ▸ hq
  have hσ := CylinderAction.isHeight_sigmoid
  have hd : Differentiable ℝ Real.sigmoid := hσ.contDiff.differentiable (by simp)
  exact Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id Real.sigmoid) (w := (x, s))
    (thickenedOrientation_preserves_prodMap_id S.orientation hd hσ.deriv_pos (x, s))
    (CylinderAction.preserves_slice S hσ (x, s)) (hc.mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap hd.mdifferentiable.mdifferentiableAt)

/-- The thickened surface keeps its orientation in the rounded piece, and lies smoothly in it. -/
theorem preservesAt_roundMap (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u) (h1 : ∀ x, u x ≤ 1)
    {q : S.carrier × ℝ} (h0 : 0 < u q.1) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ (roundMap S u) q ∧
      (thickenedOrientation S.orientation).PreservesAt (cylinder S).orientation
        (roundMap S u) q := by
  have hσ : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  -- the level
  have hk : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (roundLevel u) q := by
    have h2 : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : S.carrier × ℝ => √(u q.1)) q :=
      (Real.contDiffAt_sqrt h0.ne').contMDiffAt.comp q ((hu.comp contMDiff_fst) q)
    have h3 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : S.carrier × ℝ => 2 * Real.sigmoid q.2 - 1) :=
      ((contDiff_const.mul hσ).sub contDiff_const).contMDiff.comp contMDiff_snd
    have h4 : ContDiff ℝ ∞ fun s : ℝ => (2 + s) / 4 :=
      (contDiff_const.add contDiff_id).div_const 4
    exact h4.contMDiff.contMDiffAt.comp q (h2.mul (h3 q))
  have hb : HasDerivAt (fun t => roundLevel u (q.1, t))
      (√(u q.1) * (2 * (Real.sigmoid q.2 * (1 - Real.sigmoid q.2))) / 4) q.2 :=
    (((((Real.hasDerivAt_sigmoid q.2).const_mul 2).sub_const 1).const_mul
      (√(u q.1))).const_add 2).div_const 4
  have hb0 : 0 < √(u q.1) * (2 * (Real.sigmoid q.2 * (1 - Real.sigmoid q.2))) / 4 := by
    have h2 := Real.sqrt_pos.2 h0
    have h3 := Real.sigmoid_pos q.2
    have h4 := sub_pos.2 (Real.sigmoid_lt_one q.2)
    positivity
  have hc := preservesAt_cylinderPoint (S := S) (q := (q.1, roundLevel u q)) (roundLevel_mem h1 q)
  have hK : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : S.carrier × ℝ => (q.1, roundLevel u q)) q := contMDiffAt_fst.prodMk hk
  exact ⟨ContMDiffAt.comp (g := fun q : S.carrier × ℝ => CGP.cylinderPoint S q.2 q.1) q hc.1 hK,
    Manifold.Orientation.PreservesAt.comp
      (f := fun q : S.carrier × ℝ => (q.1, roundLevel u q)) hc.2
      (preservesAt_heightChange S.orientation (hk.mdifferentiableAt (by simp)) hb hb0)
      (hc.1.mdifferentiableAt (by simp)) (hK.mdifferentiableAt (by simp))⟩

end FurtherNotions.ColouredCylinder
