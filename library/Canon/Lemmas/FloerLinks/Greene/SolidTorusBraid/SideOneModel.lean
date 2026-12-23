/-
The plane without two points as a picture of the side of the tube with the tunnel.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Angles
import Canon.Lemmas.Knot.DoublyPrimitiveTorusKnot

/-!
# The plane without two points seen from the side of the tube with the tunnel

The first two coordinates of the sphere carry `sideOne` to the plane without the points
`(0, ± 1/2)`, and after moving the middle of the tunnel to `1/2` to the plane without `0`, `1`.
The model of a path around the meridian depends on the meridian angle alone; between two feet of
the tunnel its class is `b (a b) ^ n` for the loops `a`, `b` around the two points.

## Main results

* `sideOneMap`: the map of the first side to the plane without two points.
* `pantsEquiv_modelClass`: the class of the model over `n` turns of the meridian angle.
-/

open Set Complex Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped unitInterval Manifold

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

/-! ### The map to the plane without two points -/

/-- The height of the middle of the tunnel over the core. -/
def seamLevel : ℝ := (surfaceNorm (-seamAngle) 0)⁻¹ * axial (-seamAngle)

/-- The image of the level of the middle before it is moved to `1/2`. -/
def seamRe : ℝ := 1 / 2 + seamLevel

/-- At the angle of the seam the meridian radius is at its lower end. -/
theorem meridRadius_neg_seamAngle : meridRadius (-seamAngle) = lowEnd :=
  (meridRadius_eq_lowEnd_iff _).2 (by rw [Real.cos_neg, cos_seamAngle])

/-- The axial coordinate at the seam is between `-2/5` and `0`. -/
theorem axial_neg_seamAngle_bounds : -2 / 5 < axial (-seamAngle) ∧ axial (-seamAngle) < 0 := by
  have hd := denom_meridRadius_pos (-seamAngle)
  obtain ⟨l1, l2⟩ := lowEnd_bounds
  obtain ⟨c1, c2⟩ := holeCentre_bounds
  rw [axial, meridRadius_neg_seamAngle] at *
  have h1 : lowEnd ^ 2 < holeCentre ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  refine ⟨?_, div_neg_of_neg_of_pos (by linarith) hd⟩
  rw [lt_div_iff₀ hd]
  have hs := slope_bounds
  have hslope : 1 - holeCentre ^ 2 + 1 / 5 * (1 - lowEnd ^ 2) ≤ denom (lowEnd ^ 2) := by
    unfold denom offset
    have := mul_le_mul_of_nonneg_right (le_of_lt hs.2) (show 0 ≤ 1 - lowEnd ^ 2 by nlinarith)
    linarith
  nlinarith

/-- The level of the seam is between `-2/5` and `0`. -/
theorem seamLevel_bounds : -2 / 5 < seamLevel ∧ seamLevel < 0 := by
  obtain ⟨h1, h2⟩ := axial_neg_seamAngle_bounds
  have hN := surfaceNorm_pos (-seamAngle) 0
  have hN1 : 1 ≤ surfaceNorm (-seamAngle) 0 := Real.one_le_sqrt.2 (by
    nlinarith [sq_nonneg (surfaceHeight (-seamAngle) 0), sq_nonneg (axial (-seamAngle))])
  have hi : 0 < (surfaceNorm (-seamAngle) 0)⁻¹ := inv_pos.2 hN
  have hi1 : (surfaceNorm (-seamAngle) 0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  unfold seamLevel
  constructor <;> nlinarith

/-- The real part of the seam is between `1/10` and `1/2`. -/
theorem seamRe_bounds : 1 / 10 < seamRe ∧ seamRe < 1 / 2 := by
  obtain ⟨h1, h2⟩ := seamLevel_bounds
  unfold seamRe
  constructor <;> linarith

/-- The increasing map of the line which fixes `0` and `1` and moves `seamRe` to `1/2`. -/
def bendReal (r : ℝ) : ℝ :=
  if r ≤ seamRe then r / (2 * seamRe) else 1 / 2 + (r - seamRe) / (2 * (1 - seamRe))

/-- The bend of the real axis is continuous. -/
theorem continuous_bendReal : Continuous bendReal := by
  obtain ⟨h1, h2⟩ := seamRe_bounds
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun r hr => ?_
  rw [show r = seamRe from hr]
  field_simp
  ring

/-- The bend takes the seam to `1/2`, fixes `0` and `1` and keeps the sides of both. -/
theorem bendReal_spec :
    bendReal seamRe = 1 / 2 ∧ (∀ r, bendReal r = 0 ↔ r = 0) ∧ (∀ r, bendReal r = 1 ↔ r = 1) ∧
      (∀ r, r < 0 → bendReal r < 0) ∧ ∀ r, 1 < r → 1 < bendReal r := by
  obtain ⟨h1, h2⟩ := seamRe_bounds
  have hp : 0 < 2 * seamRe := by linarith
  have hq : 0 < 2 * (1 - seamRe) := by linarith
  refine ⟨?_, fun r => ?_, fun r => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [bendReal, if_pos le_rfl, div_eq_iff hp.ne']; ring
  · rw [bendReal]
    split_ifs with h
    · simp [hp.ne']
    · have : 0 < (r - seamRe) / (2 * (1 - seamRe)) := div_pos (by linarith) hq
      constructor <;> intro <;> linarith
  · rw [bendReal]
    split_ifs with h
    · rw [div_eq_one_iff_eq hp.ne']
      constructor <;> intro <;> linarith
    · constructor <;> intro h'
      · have e : (r - seamRe) / (2 * (1 - seamRe)) = 1 / 2 := by linarith
        rw [div_eq_iff hq.ne'] at e
        linarith
      · subst h'
        rw [show (1 - seamRe) / (2 * (1 - seamRe)) = 1 / 2 by rw [div_eq_iff hq.ne']; ring]
        norm_num
  · rw [bendReal, if_pos (by linarith)]
    exact div_neg_of_neg_of_pos hr hp
  · rw [bendReal, if_neg (by linarith)]
    have : 1 - seamRe < r - seamRe := by linarith
    have h := (div_lt_div_iff_of_pos_right hq).2 this
    rw [show (1 - seamRe) / (2 * (1 - seamRe)) = 1 / 2 by
      rw [div_eq_iff hq.ne']; ring] at h
    linarith

/-- The value of the map at the first two coordinates. -/
def planeValue (u v : ℝ) : ℂ := ⟨bendReal (1 / 2 + v), u⟩

/-- The value in the plane is continuous. -/
theorem continuous_planeValue : Continuous fun p : ℝ × ℝ => planeValue p.1 p.2 := by
  have h : (fun p : ℝ × ℝ => planeValue p.1 p.2) =
      fun p => ((bendReal (1 / 2 + p.2) : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp [planeValue]
  rw [h]
  exact (Complex.continuous_ofReal.comp (continuous_bendReal.comp (by fun_prop))).add (by fun_prop)

/-- Off the two circles the value avoids both punctures. -/
theorem planeValue_mem {u v : ℝ} (h : u = 0 → v ^ 2 ≠ 1 / 4) :
    planeValue u v ∈ twicePuncturedPlane := by
  obtain ⟨-, h0, h1, -, -⟩ := bendReal_spec
  refine mem_twicePuncturedPlane.2 ⟨fun e => ?_, fun e => ?_⟩ <;>
    obtain ⟨er, ei⟩ := Complex.ext_iff.1 e <;> simp [planeValue] at er ei
  · exact h ei (by rw [show v = -1 / 2 by linarith [(h0 _).1 (by simpa using er)]]; norm_num)
  · exact h ei (by rw [show v = 1 / 2 by linarith [(h1 _).1 (by simpa using er)]]; norm_num)

/-- The first side goes to the plane without two points. -/
def sideOneMap : C(↥sideOne, ↥twicePuncturedPlane) :=
  ⟨fun y => ⟨planeValue (y.1.1 0) (y.1.1 1), planeValue_mem (sideOne_bounds y.2)⟩,
    (continuous_planeValue.comp (f := fun y : sideOne => (y.1.1 0, y.1.1 1))
      (by fun_prop)).subtype_mk _⟩

/-- The middle of the tunnel. -/
def seamPoint : S3 := surfacePoint (-seamAngle) 0

/-- The seam lies on the rim of the hole. -/
theorem holeFn_seam_zero : holeFn (-seamAngle) 0 = 0 := by
  rw [holeFn_seam meridRadius_neg_seamAngle]; simp

/-- The seam lies in the first side. -/
theorem seamPoint_mem : seamPoint ∈ sideOne :=
  surfacePoint_mem_sideOne holeFn_seam_zero.ge

/-- At whole turns both feet give the middle of the tunnel. -/
theorem surfacePoint_seam (m j : ℤ) :
    surfacePoint (-seamAngle + 2 * Real.pi * m) j = seamPoint ∧
      surfacePoint (seamAngle + 2 * Real.pi * m) j = seamPoint := by
  have key : ∀ a : ℝ, Real.cos a = Real.cos (-seamAngle) → surfacePoint a j = seamPoint := by
    intro a ha
    have hr : meridRadius a = meridRadius (-seamAngle) := by rw [meridRadius, meridRadius, ha]
    have hs : ∀ i : ℤ, Real.sin (Real.pi * i) = 0 := fun i => by
      rw [mul_comm]; exact Real.sin_int_mul_pi i
    have hh : ∀ (b : ℝ) (i : ℤ), meridRadius b = lowEnd → surfaceHeight b i = 0 := fun b i hb => by
      rw [surfaceHeight, holeFn_seam hb, hs]; simp
    have e1 : surfaceHeight a j = surfaceHeight (-seamAngle) 0 := by
      rw [hh a j (hr.trans meridRadius_neg_seamAngle)]
      exact_mod_cast (hh _ 0 meridRadius_neg_seamAngle).symm
    have e2 : axial a = axial (-seamAngle) := by rw [axial, axial, hr]
    apply Subtype.ext
    show surfaceUnit a j = surfaceUnit (-seamAngle) 0
    rw [surfaceUnit, surfaceUnit, surfaceNorm, surfaceNorm, surfaceVec, surfaceVec, e1, e2]
    have hc : Real.cos (2 * Real.pi * (j : ℝ)) = 1 ∧ Real.sin (2 * Real.pi * (j : ℝ)) = 0 := by
      rw [mul_comm]; exact ⟨Real.cos_int_mul_two_pi j, by
        rw [show (j : ℝ) * (2 * Real.pi) = ((2 * j : ℤ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi _⟩
    rw [hc.1, hc.2, mul_zero, Real.cos_zero, Real.sin_zero]
  constructor <;> refine key _ ?_ <;>
    rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
  rw [Real.cos_neg]

/-- The seam goes to `1/2`. -/
theorem planeValue_seam : planeValue 0 seamLevel = 1 / 2 := by
  apply Complex.ext <;> simp [planeValue, show (2 : ℝ)⁻¹ + seamLevel = seamRe by
    rw [seamRe, one_div], bendReal_spec.1]

/-- The map of the first side takes the seam to the base point. -/
theorem sideOneMap_seamPoint : sideOneMap ⟨seamPoint, seamPoint_mem⟩ = pantsBase := by
  apply Subtype.ext
  show planeValue _ _ = 1 / 2
  obtain ⟨e0, e1, -, -⟩ := surfacePoint_coords (-seamAngle) 0
  show planeValue ((surfacePoint (-seamAngle) 0).1 0) ((surfacePoint (-seamAngle) 0).1 1) = 1 / 2
  rw [e0, e1, surfaceHeight, holeFn_seam_zero, Real.sqrt_zero, mul_zero, mul_zero,
    ← seamLevel, planeValue_seam]

/-! ### The loops of the model -/

/-- The model of the seam paths. -/
def modelValue (a : ℝ) : ℂ :=
  planeValue (Real.sin a * |Real.cos a - seamCos|) (seamLevel + 2 * (Real.cos a - seamCos))

/-- The model avoids both punctures. -/
theorem modelValue_mem (a : ℝ) : modelValue a ∈ twicePuncturedPlane := by
  refine planeValue_mem fun h => ?_
  obtain ⟨s1, s2⟩ := seamCos_bounds
  obtain ⟨l1, l2⟩ := seamLevel_bounds
  rcases mul_eq_zero.1 h with h' | h'
  · rcases Real.sin_eq_zero_iff_cos_eq.1 h' with e | e <;> rw [e] <;> intro h'' <;> nlinarith
  · rw [abs_eq_zero] at h'
    rw [h', mul_zero, add_zero]
    intro h''; nlinarith

/-- The model as a map of the line. -/
def modelMap : C(ℝ, ↥twicePuncturedPlane) :=
  ⟨fun a => ⟨modelValue a, modelValue_mem a⟩, (continuous_planeValue.comp
    (f := fun a : ℝ => (Real.sin a * |Real.cos a - seamCos|,
      seamLevel + 2 * (Real.cos a - seamCos))) (by fun_prop)).subtype_mk _⟩

/-- Every foot of the seam goes to the base point in the model. -/
theorem modelMap_seam {a : ℝ} (h : Real.cos a = seamCos) : modelMap a = pantsBase := by
  apply Subtype.ext
  show modelValue a = 1 / 2
  simp only [modelValue, h, sub_self, abs_zero, mul_zero, add_zero, planeValue_seam]

/-- Both families of feet have the cosine of the seam. -/
theorem cos_foot (m : ℤ) : Real.cos (-seamAngle + 2 * Real.pi * m) = seamCos ∧
    Real.cos (seamAngle + 2 * Real.pi * m) = seamCos := by
  constructor <;> rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
  · rw [Real.cos_neg, cos_seamAngle]
  · exact cos_seamAngle

/-- The segment of the line. -/
def linePath (a b : ℝ) : Path a b := Path.segment a b

/-- The class of the model along a segment between feet. -/
def modelClass {a b : ℝ} (ha : Real.cos a = seamCos) (hb : Real.cos b = seamCos) :
    FundamentalGroup ↥twicePuncturedPlane pantsBase :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((linePath a b).map modelMap.continuous).cast (modelMap_seam ha).symm
      (modelMap_seam hb).symm))

/-- Classes of successive segments between feet compose. -/
theorem modelClass_mul {a b c : ℝ} (ha : Real.cos a = seamCos) (hb : Real.cos b = seamCos)
    (hc : Real.cos c = seamCos) :
    modelClass hb hc * modelClass ha hb = modelClass ha hc := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic ((linePath a b).trans (linePath b c))
    (linePath a c)
  refine Eq.trans (congrArg FundamentalGroup.fromPath (Quotient.sound ?_)) rfl
  have h1 : ((((linePath a b).map modelMap.continuous).cast (modelMap_seam ha).symm
      (modelMap_seam hb).symm).trans (((linePath b c).map modelMap.continuous).cast
      (modelMap_seam hb).symm (modelMap_seam hc).symm)) =
      (((linePath a b).trans (linePath b c)).map modelMap.continuous).cast
      (modelMap_seam ha).symm (modelMap_seam hc).symm := by
    ext t
    simp only [Path.map_trans, Path.cast_coe, Path.trans_apply]
  show Path.Homotopic (Path.trans _ _) _
  rw [h1]
  exact ⟨(H.map modelMap).cast rfl rfl⟩

/-- The model is periodic in whole turns. -/
theorem modelValue_add (a : ℝ) (m : ℤ) : modelValue (a + 2 * Real.pi * m) = modelValue a := by
  rw [mul_comm (2 * Real.pi)]
  simp only [modelValue, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The segment in coordinates. -/
theorem linePath_apply (a b : ℝ) (t : I) : linePath a b t = (1 - t) * a + t * b := by
  simp [linePath, Path.segment_apply, AffineMap.lineMap_apply_ring]

/-- A segment shifted by whole turns has the same class. -/
theorem modelClass_shift {a b c d : ℝ} (ha : Real.cos a = seamCos) (hb : Real.cos b = seamCos)
    (hc : Real.cos c = seamCos) (hd : Real.cos d = seamCos) {m : ℤ}
    (h1 : c = a + 2 * Real.pi * m) (h2 : d = b + 2 * Real.pi * m) :
    modelClass hc hd = modelClass ha hb := by
  unfold modelClass
  congr 2
  ext t
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, linePath_apply]
  show modelValue _ = modelValue _
  rw [h1, h2, ← modelValue_add ((1 - (t : ℝ)) * a + t * b) m]
  congr 1
  ring

/-- The half turn over the upper point goes around `1`. -/
theorem modelClass_upper :
    modelClass (a := -seamAngle) (b := seamAngle) (by rw [Real.cos_neg, cos_seamAngle])
        cos_seamAngle =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne) := by
  refine congrArg FundamentalGroup.fromPath (Quotient.sound ?_)
  obtain ⟨s1, s2⟩ := seamAngle_bounds
  obtain ⟨c1, c2⟩ := seamCos_bounds
  obtain ⟨l1, l2⟩ := seamLevel_bounds
  refine TunnelOne.homotopic_of_segments id continuous_id rfl rfl (fun u => u.2) (fun u => ?_)
    fun u hz hw => ?_
  · obtain ⟨-, -, -, p4⟩ := pantsLoop_coords u
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, id, linePath_apply, p4]
    show 0 ≤ (Real.sin _ * |_|) * _
    rcases le_total (u : ℝ) (1 / 2) with hu | hu
    · refine mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith [u.2.1]))
        (abs_nonneg _)) (neg_nonpos.2 (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [u.2.1, Real.pi_pos]) (by nlinarith [Real.pi_pos])) zero_le_two))
    · refine mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith)
        (by nlinarith [u.2.2])) (abs_nonneg _)) (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg ?_
          zero_le_two))
      rw [← neg_neg (Real.sin _), ← Real.sin_sub_pi]
      exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [u.2.2, Real.pi_pos]))
  · obtain ⟨-, -, p3, p4⟩ := pantsLoop_coords u
    rw [p4] at hw
    rw [p3]
    have hsin : Real.sin (2 * Real.pi * (u : ℝ)) = 0 := by linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
    have hk' : (k : ℝ) = 2 * u := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have h0 : 0 ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by rw [hk']; linarith [u.2.1])
    have h2 : k ≤ 2 := by exact_mod_cast (show (k : ℝ) ≤ 2 by rw [hk']; linarith [u.2.2])
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, id, linePath_apply]
    show 0 < bendReal _ * _ ∧ 0 < (bendReal _ - 1) * _
    interval_cases k
    · have hu : (u : ℝ) = 0 := by push_cast at hk'; linarith
      rw [hu, mul_zero, Real.cos_zero]
      simp [cos_seamAngle, show (2 : ℝ)⁻¹ + seamLevel = seamRe by rw [seamRe, one_div],
        bendReal_spec.1]
      norm_num
    · have hu : (u : ℝ) = 1 / 2 := by push_cast at hk'; linarith
      rw [hu, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi,
        show (1 - 1 / 2 : ℝ) * -seamAngle + 1 / 2 * seamAngle = 0 by ring, Real.cos_zero]
      have := bendReal_spec.2.2.2.2 (1 / 2 + (seamLevel + 2 * (1 - seamCos))) (by linarith)
      constructor <;> nlinarith
    · have hu : (u : ℝ) = 1 := by push_cast at hk'; linarith
      rw [hu, mul_one, Real.cos_two_pi]
      simp [cos_seamAngle, show (2 : ℝ)⁻¹ + seamLevel = seamRe by rw [seamRe, one_div],
        bendReal_spec.1]
      norm_num

/-- The half turn over the lower point goes around `0`. -/
theorem modelClass_lower :
    modelClass (a := seamAngle) (b := -seamAngle + 2 * Real.pi) cos_seamAngle
        (by rw [Real.cos_add_two_pi, Real.cos_neg, cos_seamAngle]) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopZero) := by
  refine congrArg FundamentalGroup.fromPath (Quotient.sound ?_)
  obtain ⟨s1, s2⟩ := seamAngle_bounds
  obtain ⟨c1, c2⟩ := seamCos_bounds
  obtain ⟨l1, l2⟩ := seamLevel_bounds
  refine TunnelOne.homotopic_of_segments id continuous_id rfl rfl (fun u => u.2) (fun u => ?_)
    fun u hz hw => ?_
  · obtain ⟨-, p2, -, -⟩ := pantsLoop_coords u
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, id, linePath_apply, p2]
    show 0 ≤ (Real.sin _ * |_|) * _
    rcases le_total (u : ℝ) (1 / 2) with hu | hu
    · exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [u.2.1, Real.pi_pos]) (by nlinarith [u.2.1])) (abs_nonneg _))
        (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith [u.2.1, Real.pi_pos]) (by nlinarith [Real.pi_pos])) zero_le_two)
    · refine mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ?_ (abs_nonneg _))
        (div_nonpos_of_nonpos_of_nonneg ?_ zero_le_two)
      · rw [← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [u.2.2, Real.pi_pos])
          (by nlinarith)
      · rw [← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [u.2.2, Real.pi_pos])
          (by nlinarith [Real.pi_pos])
  · obtain ⟨p1, p2, -, -⟩ := pantsLoop_coords u
    rw [p2] at hw
    rw [p1]
    have hsin : Real.sin (2 * Real.pi * (u : ℝ)) = 0 := by linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
    have hk' : (k : ℝ) = 2 * u := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have h0 : 0 ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by rw [hk']; linarith [u.2.1])
    have h2 : k ≤ 2 := by exact_mod_cast (show (k : ℝ) ≤ 2 by rw [hk']; linarith [u.2.2])
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, id, linePath_apply]
    show 0 < bendReal _ * _ ∧ 0 < (bendReal _ - 1) * _
    interval_cases k
    · have hu : (u : ℝ) = 0 := by push_cast at hk'; linarith
      rw [hu, mul_zero, Real.cos_zero]
      simp [cos_seamAngle, show (2 : ℝ)⁻¹ + seamLevel = seamRe by rw [seamRe, one_div],
        bendReal_spec.1]
      norm_num
    · have hu : (u : ℝ) = 1 / 2 := by push_cast at hk'; linarith
      rw [hu, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi,
        show (1 - 1 / 2 : ℝ) * seamAngle + 1 / 2 * (-seamAngle + 2 * Real.pi) = Real.pi by ring,
        Real.cos_pi]
      have := bendReal_spec.2.2.2.1 (1 / 2 + (seamLevel + 2 * (-1 - seamCos))) (by linarith)
      constructor <;> nlinarith
    · have hu : (u : ℝ) = 1 := by push_cast at hk'; linarith
      rw [hu, mul_one, Real.cos_two_pi]
      simp [cos_seamAngle, show (2 : ℝ)⁻¹ + seamLevel = seamRe by rw [seamRe, one_div],
        bendReal_spec.1]
      norm_num

/-- The reading of the fundamental group of the plane in the free group. -/
def pantsEquiv : FundamentalGroup ↥twicePuncturedPlane pantsBase ≃* FreeGroup (Fin 2) :=
  exists_mulEquiv_freeGroup_pantsLoop.choose

/-- The word of a seam path of `n` turns. -/
def seamWord (n : ℤ) : FreeGroup (Fin 2) :=
  FreeGroup.of 1 * (FreeGroup.of 0 * FreeGroup.of 1) ^ n

/-- The class of the whole model between the feet. -/
theorem pantsEquiv_modelClass (n : ℤ) :
    pantsEquiv (modelClass (a := -seamAngle) (b := seamAngle + 2 * Real.pi * n)
      (by rw [Real.cos_neg, cos_seamAngle]) (cos_foot n).2) = seamWord n := by
  obtain ⟨e0, e1⟩ := exists_mulEquiv_freeGroup_pantsLoop.choose_spec
  have c0 : Real.cos (-seamAngle) = seamCos := by rw [Real.cos_neg, cos_seamAngle]
  set U := modelClass c0 cos_seamAngle
  set L := modelClass (b := -seamAngle + 2 * Real.pi) cos_seamAngle
    (by rw [Real.cos_add_two_pi, c0])
  have hU : pantsEquiv U = FreeGroup.of 1 := by
    show pantsEquiv (modelClass _ _) = _
    rw [modelClass_upper]; exact e1
  have hL : pantsEquiv L = FreeGroup.of 0 := by
    show pantsEquiv (modelClass _ _) = _
    rw [modelClass_lower]; exact e0
  set X : ℤ → FundamentalGroup ↥twicePuncturedPlane pantsBase :=
    fun m => modelClass c0 (cos_foot m).1
  have hstep : ∀ m : ℤ, modelClass (cos_foot m).1 (cos_foot (m + 1)).1 = L * U := fun m => by
    rw [show L * U = modelClass c0 _ from modelClass_mul c0 cos_seamAngle _]
    exact modelClass_shift c0 _ _ _ (m := m) (by ring) (by push_cast; ring)
  have hsucc : ∀ m : ℤ, X (m + 1) = L * U * X m := fun m => by
    rw [← hstep m]
    exact (modelClass_mul c0 _ _).symm
  have hzero : X 0 = 1 := by
    have h := modelClass_mul c0 (cos_foot 0).1 (cos_foot 0).1
    rw [mul_eq_right] at h
    refine Eq.trans ?_ h
    exact (modelClass_shift (cos_foot 0).1 (cos_foot 0).1 c0 (cos_foot 0).1 (m := 0)
      (by push_cast; ring) (by push_cast; ring))
  have hturn : ∀ m : ℤ, X m = (L * U) ^ m := by
    intro m
    induction m using Int.induction_on with
    | zero => rw [hzero, zpow_zero]
    | succ i hi => rw [hsucc, hi, ← zpow_one_add, add_comm]
    | pred i hi =>
      have h := hsucc (-(i : ℤ) - 1)
      rw [sub_add_cancel, hi] at h
      rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one, eq_inv_mul_iff_mul_eq,
        show -1 + -(i : ℤ) = -(i : ℤ) - 1 by ring]
      exact h.symm
  rw [← modelClass_mul c0 (cos_foot n).1 (cos_foot n).2,
    modelClass_shift c0 cos_seamAngle (cos_foot n).1 (cos_foot n).2 rfl rfl,
    show modelClass c0 (cos_foot n).1 = (L * U) ^ n from hturn n, map_mul, map_zpow, map_mul,
    hU, hL]
  rfl

end FloerLinks.Greene.SolidTorusBraid

end
