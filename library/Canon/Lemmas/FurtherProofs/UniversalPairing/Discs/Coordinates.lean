/-
Polar coordinates as parametrisations of the halves of a band.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.BandCaps

/-!
# The two systems of polar coordinates

The plane without the origin and the half space without the origin are parametrised by the halves
of a band of circles and of a band of discs; on the boundary plane of the half space the parameters
agree.

## Main definitions and results

* `UniversalPairing.planePolar`, `UniversalPairing.isPolar_planePolar`: the plane.
* `UniversalPairing.halfPolar`, `UniversalPairing.isPolar_halfPolar`: the half space.
* `UniversalPairing.floor`, `UniversalPairing.halfPolar_floor`: the boundary plane.
-/

open Set Metric Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- The complex number of a point of the plane. -/
def planeNumber (v : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨v 0, v 1⟩

theorem norm_planeNumber (v : EuclideanSpace ℝ (Fin 2)) : ‖planeNumber v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs, planeNumber]
  ring

theorem planeNumber_injective : Injective planeNumber := fun v w h => by
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- Polar coordinates of the plane, the distance having the sign of the side. -/
def planePolar (b : Bool) (v : EuclideanSpace ℝ (Fin 2)) : Circle × ℝ :=
  (Circle.exp (planeNumber v).arg, sideSign b * ‖v‖)

theorem norm_mul_planePolar_fst (b : Bool) (v : EuclideanSpace ℝ (Fin 2)) :
    (‖v‖ : ℂ) * (planePolar b v).1 = planeNumber v := by
  rw [← norm_planeNumber]
  exact Complex.norm_mul_exp_arg_mul_I _

/-- Polar coordinates of the plane. -/
theorem isPolar_planePolar : IsPolar (0 : EuclideanSpace ℝ (Fin 2)) norm planePolar where
  continuous := continuous_norm
  isCompact := by simpa [closedBall] using isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  apply_centre := norm_zero
  pos _ hx := norm_pos_iff.2 hx
  snd_eq _ _ := rfl
  injOn b v hv w hw h := by
    have h2 : ‖v‖ = ‖w‖ := by
      have := congrArg (fun q : Circle × ℝ => sideSign b * q.2) h
      simpa only [planePolar, ← mul_assoc, sideSign_mul_self, one_mul] using this
    refine planeNumber_injective ?_
    rw [← norm_mul_planePolar_fst b v, ← norm_mul_planePolar_fst b w, h, h2]
  exists_eq b q hq := by
    have hr : 0 < |q.2| := (abs_eq_sideSign_mul hq).symm ▸ hq
    let v : EuclideanSpace ℝ (Fin 2) := !₂[|q.2| * (q.1 : ℂ).re, |q.2| * (q.1 : ℂ).im]
    have hv : planeNumber v = ((|q.2| : ℝ) : ℂ) * q.1 :=
      Complex.ext (by simp [v, planeNumber]) (by simp [v, planeNumber])
    have hn : ‖v‖ = |q.2| := by
      rw [← norm_planeNumber, hv, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_abs]
    refine ⟨v, fun h => ?_, Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [h, norm_zero] at hn
      exact hr.ne hn
    · have h := norm_mul_planePolar_fst b v
      rw [hv, hn] at h
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h
    · rw [planePolar, hn, abs_eq_sideSign_mul hq, ← mul_assoc, sideSign_mul_self, one_mul]

/-- In the closed half space directions are projected to the closed disc. -/
theorem norm_spherical_le (b : Bool) {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 ≤ x 0) :
    ‖(spherical b x).1‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [spherical, h, lastTwo]
  have h1 : 0 < ‖x‖ + x 0 := add_pos_of_pos_of_nonneg (norm_pos_iff.2 h) hx
  have h2 := (one_add_norm_sq_spherical (b := b) h1).2
  have h3 : 0 ≤ 1 - ‖(spherical b x).1‖ ^ 2 :=
    nonneg_of_mul_nonneg_left (h2 ▸ mul_nonneg zero_le_two hx) h1
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (sub_nonneg.1 h3)

/-- Polar coordinates of the half space, the distance having the sign of the side. -/
def halfPolar (b : Bool) (x : EuclideanHalfSpace 3) : Disc × ℝ :=
  (⟨(spherical b x.1).1, mem_closedBall_zero_iff.2 (norm_spherical_le b x.2)⟩, (spherical b x.1).2)

theorem coe_halfPolar (b : Bool) (x : EuclideanHalfSpace 3) :
    (((halfPolar b x).1 : ℂ), (halfPolar b x).2) = spherical b x.1 := rfl

theorem norm_add_pos {x : EuclideanHalfSpace 3} (hx : x ≠ 0) : 0 < ‖x.1‖ + x.1 0 :=
  add_pos_of_pos_of_nonneg (norm_pos_iff.2 fun h => hx (Subtype.ext h)) x.2

/-- Polar coordinates of the half space. -/
theorem isPolar_halfPolar : IsPolar (0 : EuclideanHalfSpace 3) (fun x => ‖x.1‖) halfPolar where
  continuous := continuous_norm.comp continuous_subtype_val
  isCompact := by
    have h : IsClosedEmbedding (Subtype.val : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3)) :=
      (isClosed_le continuous_const
        (EuclideanSpace.proj (0 : Fin 3)).continuous).isClosedEmbedding_subtypeVal
    have h' := h.isCompact_preimage (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    rwa [show Subtype.val ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =
      {x : EuclideanHalfSpace 3 | ‖x.1‖ ≤ 1} from
        Set.ext fun x => mem_closedBall_zero_iff] at h'
  apply_centre := norm_zero
  pos _ hx := norm_pos_iff.2 fun h => hx (Subtype.ext h)
  snd_eq _ _ := rfl
  injOn b x hx y hy h := by
    have h' : spherical b x.1 = spherical b y.1 := by rw [← coe_halfPolar, ← coe_halfPolar, h]
    refine Subtype.ext ?_
    rw [← sphericalPoint_spherical (b := b) (norm_add_pos hx), h',
      sphericalPoint_spherical (norm_add_pos hy)]
  exists_eq b q hq := by
    obtain ⟨h1, h2⟩ := spherical_sphericalPoint (b := b) (q := ((q.1 : ℂ), q.2)) hq
    have h3 : 0 ≤ sphericalPoint ((q.1 : ℂ), q.2) 0 := by
      rw [sphericalPoint_zero]
      have : ‖(q.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.2
      have : ‖(q.1 : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) this
      exact mul_nonneg (abs_nonneg _) (div_nonneg (sub_nonneg.2 this) (by positivity))
    refine ⟨⟨_, h3⟩, fun h => ?_, ?_⟩
    · have h0 : sphericalPoint ((q.1 : ℂ), q.2) = 0 := congrArg Subtype.val h
      rw [h0] at h1
      simp at h1
    · exact Prod.ext (Subtype.ext (congrArg (fun r : ℂ × ℝ => r.1) h2))
        (congrArg (fun r : ℂ × ℝ => r.2) h2)

/-- The boundary plane of the half space. -/
def floor (v : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 3 :=
  ⟨!₂[0, v 0, v 1], by simp⟩

theorem norm_floor (v : EuclideanSpace ℝ (Fin 2)) : ‖(floor v).1‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_add, ← norm_planeNumber]
  simp [floor, lastTwo, planeNumber]

theorem floor_injective : Injective floor := fun v w h => by
  ext i
  fin_cases i
  · exact congrArg (fun x : EuclideanHalfSpace 3 => x.1 1) h
  · exact congrArg (fun x : EuclideanHalfSpace 3 => x.1 2) h

theorem exists_floor_eq {x : EuclideanHalfSpace 3} (hx : x.1 0 = 0) : ∃ v, floor v = x :=
  ⟨!₂[x.1 1, x.1 2], Subtype.ext (by ext i; fin_cases i <;> simp [floor, hx])⟩

/-- On the boundary plane the two systems of polar coordinates agree. -/
theorem halfPolar_floor (b : Bool) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    halfPolar b (floor v) = (rimPoint (planePolar b v).1, (planePolar b v).2) := by
  have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
  refine Prod.ext (Subtype.ext ?_) ?_
  · change (‖(floor v).1‖ + (floor v).1 0)⁻¹ • lastTwo (floor v).1 = (planePolar b v).1
    refine mul_left_cancel₀ hn ?_
    rw [norm_mul_planePolar_fst, norm_floor, show (floor v).1 0 = 0 from rfl, add_zero,
      Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ hn]
    rfl
  · change sideSign b * ‖(floor v).1‖ = _
    rw [norm_floor]
    rfl

end UniversalPairing
