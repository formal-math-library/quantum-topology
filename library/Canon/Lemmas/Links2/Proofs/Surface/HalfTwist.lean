/-
The twists of the plane with three marked points as squares of official half twists.
-/
import Canon.Lemmas.Links2.MarkedMod.PlaneTurn
import Canon.Lemmas.Links2.Proofs.Surface.MarkedMappingClassGroup
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.HalfTurnClass
import Canon.Published2.MarkedMod.HalfTwist

/-!
# Half twists of the plane with three marked points

The proofs describe the pure mapping classes of the plane with the marked points `-1`, `0` and `1`
as words in two twists, the squares of the half turns about the left and the right pair of points.
The half turn about two neighbours is the inverse of an official half twist along the segment
between them, so the two twists are the squares of these inverses.  The official half twist is
left-handed; for the reversed orientation of the plane it is the half turn itself.

## Main results

* `Published2.Links.MarkedHalfTwist.exists_isHalfTwist_halfTurn`: the half turns.
* `Published2.Links.MarkedHalfTwist.exists_isHalfTwist_rightTwist`: the twist about the right pair.
* `Published2.Links.MarkedHalfTwist.exists_isHalfTwist_leftTwist`: the twist about the left pair.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.MarkedHalfTwist

open Canon.FourPuncturedSphere Published2.MarkedMod MarkedMappingClassGroup
open PlanarDomain (planeOrientation)

variable {c : ℝ}

/-- Finitely many points of the plane form a totally disconnected set. -/
theorem isTotallyDisconnected_points : IsTotallyDisconnected (points : Set ℂ) := by
  intro t ht htc x hx y hy
  by_contra hxy
  have hf : (t \ {x}).Finite := points.finite_toSet.subset fun _ h => ht h.1
  obtain ⟨z, hz, hzu, hzv⟩ := htc (t \ {x})ᶜ {x}ᶜ hf.isClosed.isOpen_compl
    isClosed_singleton.isOpen_compl
    (fun z _ => (eq_or_ne z x).elim (fun h => Or.inl fun hz => hz.2 h) fun h => Or.inr h)
    ⟨x, hx, fun h => h.2 rfl⟩ ⟨y, hy, fun h => hxy (Eq.symm h)⟩
  exact hzu ⟨hz, hzv⟩

/-- The small turns about two of the marked points are isotopic to the identity. -/
theorem isSmoothlyIsotopicToId_spins (hc : IsTurnCentre c) (t : ℝ) :
    Canon.IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) (points : Set ℂ) (spins c t) := by
  have hS := fun side => contDiff_rotation (c := pairPoint c side) contDiff_spinProfile
  have hS' := fun side => contDiff_rotation_symm (c := pairPoint c side) contDiff_spinProfile
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℂ => -(p.1 * t) := (contDiff_fst.mul contDiff_const).neg
  have h := isotopic_of_family (K := fun s => spins c (s * t))
    ((hS false).comp (hm.prodMk ((hS true).comp (hm.prodMk contDiff_snd))))
    ((hS' true).comp (hm.prodMk ((hS' false).comp (hm.prodMk contDiff_snd))))
    (P := (points : Set ℂ)) fun s _ p hp => spins_apply_point hc hp _
  have h0 : spins c (0 * t) = Homeomorph.refl ℂ := Homeomorph.ext fun z => by
    simp [spins_apply, rotation, phase]
  rwa [h0, one_mul] at h

/-- The angle by which the half turn of the disc about `c` turns the circle of radius `r`. -/
def discAngle (r : ℝ) : ℝ := if r ≤ 1 / 2 then Real.pi else Real.pi * discProfile (r ^ 2)

/-- The angle at a nonnegative radius in terms of the profile. -/
theorem discAngle_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    discAngle r = Real.pi * discProfile (r ^ 2) := by
  rw [discAngle, ite_eq_right_iff]
  exact fun h => by rw [discProfile_of_le (by nlinarith), mul_one]

/-- The angle is a smooth function of the radius. -/
theorem contDiff_discAngle : ContDiff ℝ ∞ discAngle := by
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  rcases lt_or_ge r (3 / 4) with hr | hr
  · refine (contDiffAt_const (c := Real.pi)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with s hs
    rw [discAngle, ite_eq_left_iff]
    exact fun h => by rw [discProfile_of_le (by nlinarith [mem_Iio.1 hs]), mul_one]
  · refine (contDiff_const.mul (contDiff_discProfile.comp
      (contDiff_id.pow 2))).contDiffAt.congr_of_eventuallyEq (f := fun r : ℝ =>
        Real.pi * discProfile (r ^ 2)) ?_
    filter_upwards [Ioi_mem_nhds (show 0 < r by linarith)] with s hs
    exact discAngle_of_nonneg (mem_Ioi.1 hs).le

/-- The turn of the disc by half a turn in terms of its angle function. -/
theorem rotation_disc_add (c z : ℂ) :
    rotation c discProfile contDiff_discProfile (1 / 2) (c + z) =
      c + Circle.exp (discAngle ‖z‖) * z := by
  show c + (c + z - c) * phase discProfile (1 / 2) (c + z - c) = _
  rw [add_sub_cancel_left, mul_comm, phase, Complex.normSq_eq_norm_sq, Circle.coe_exp,
    discAngle_of_nonneg (norm_nonneg z)]
  congr 5
  ring

/-- A marked point is at distance `1 / 2` or `3 / 2` from the centre of a half turn. -/
theorem norm_of_mem_points (hc : IsTurnCentre c) {z : ℂ} (h : (c : ℂ) + z ∈ (points : Set ℂ)) :
    ‖z‖ = 1 / 2 ∨ ‖z‖ = 3 / 2 := by
  rcases pairPoint_or_far hc (Finset.mem_coe.1 h) with ⟨side, h⟩ | h
  · rw [← add_sub_cancel_left (c : ℂ) z, h]
    exact Or.inl (norm_pairPoint_sub c side).2
  · rw [add_sub_cancel_left] at h
    exact Or.inr h

/-- The differential of a translation of the plane is invertible. -/
theorem bijective_mfderiv_add (c z : ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => c + z) z) := by
  rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
  exact Function.bijective_id

/-- **The half turn** about two neighbours among the three marked points is the class of every
diffeomorphism which turns the circles about the midpoint by a smooth angle, half a turn at the two
points and zero from the radius one on. -/
theorem mk_eq_halfTurn (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (hc : IsTurnCentre c) {α : C(ℝ, ℝ)}
    (hα : ContDiff ℝ ∞ α) {r₀ : ℝ} (hr₀ : 0 < r₀) (h0 : ∀ r ≤ r₀, α r = α 0)
    (h2 : α (1 / 2) = Real.pi) (h1 : ∀ r, 1 ≤ r → α r = 0)
    {T : Surface.markedDiffeoGroup o (points : Set ℂ)}
    (hT : ∀ z, (T : ℂ ≃ₜ ℂ) (c + z) = c + Circle.exp (α ‖z‖) * z) :
    markedModEquiv o isTotallyDisconnected_points (QuotientGroup.mk T) =
      Canon.MappingClassGroup.mk o.toOther _ (halfTurn o.toOther hc) := by
  have hinj : Function.Injective fun z : ℂ => (c : ℂ) + z := add_right_injective _
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => (c : ℂ) + z :=
    (contDiff_const.add contDiff_id).contMDiff
  have hout (f : ℂ ≃ₜ ℂ) (x : ℂ) (hx : x ∉ range fun z : ℂ => (c : ℂ) + z) : f x = x :=
    absurd ⟨x - c, add_sub_cancel _ _⟩ hx
  have hβ1 {r : ℝ} (hr : 1 ≤ r) : discAngle r = 0 := by
    rw [discAngle_of_nonneg (by linarith), discProfile_of_ge (by nlinarith), mul_zero]
  have hβ0 {r : ℝ} (hr : r ≤ 1 / 2) : discAngle r = Real.pi := if_pos hr
  have hβ {z : ℂ} (hz : ‖z‖ = 1 / 2 ∨ ‖z‖ = 3 / 2) : α ‖z‖ = discAngle ‖z‖ := by
    rcases hz with hz | hz <;> rw [hz]
    · rw [h2, hβ0 le_rfl]
    · rw [h1 _ (by norm_num), hβ1 (by norm_num)]
  have hmem (x : ℂ) : (T : ℂ ≃ₜ ℂ) x ∈ (points : Set ℂ) ↔ x ∈ (points : Set ℂ) := by
    have h := (T : ℂ ≃ₜ ℂ).injective.mem_set_image (s := (points : Set ℂ)) (a := x)
    rwa [show (T : ℂ ≃ₜ ℂ) '' (points : Set ℂ) = points from T.2.2] at h
  let β : C(ℝ, ℝ) := ⟨discAngle, contDiff_discAngle.continuous⟩
  have hsmooth : ContDiff ℝ ∞ β := contDiff_discAngle
  obtain ⟨T', hT', -⟩ := exists_turn o (P := (points : Set ℂ)) hinj hsm
    (bijective_mfderiv_add (c : ℂ)) hsmooth (r₀ := 1 / 2) (R := 1) (by norm_num)
    (fun r hr => (hβ0 hr).trans (hβ0 (by norm_num)).symm)
    (fun r hr => (congrArg _ (hβ1 hr)).trans Circle.exp_zero) (fun z => by
      change (c : ℂ) + (Circle.exp (discAngle ‖z‖) : ℂ) * z ∈ (points : Set ℂ) ↔
        (c : ℂ) + z ∈ (points : Set ℂ)
      by_cases hz : ‖z‖ = 1 / 2 ∨ ‖z‖ = 3 / 2
      · rw [← hβ hz, ← hT, hmem]
      · refine iff_of_false (fun h => hz ?_) fun h => hz (norm_of_mem_points hc h)
        have h' := norm_of_mem_points hc h
        rwa [norm_mul, Circle.norm_coe, one_mul] at h')
  have hR : (T' : ℂ ≃ₜ ℂ) = rotation (c : ℂ) discProfile contDiff_discProfile (1 / 2) :=
    Homeomorph.ext fun x => by
      rw [← add_sub_cancel (c : ℂ) x, rotation_disc_add]
      exact hT' _
  rw [mk_eq_mk_of_turn o hinj hsm (bijective_mfderiv_add (c : ℂ)) hα hsmooth
      (r₀ := min r₀ (1 / 2)) (R := 1) (lt_min hr₀ (by norm_num))
      (fun r hr => h0 r (hr.trans (min_le_left _ _)))
      (fun r hr => (hβ0 (hr.trans (min_le_right _ _))).trans (hβ0 (by norm_num)).symm)
      (fun r hr => (h1 r hr).trans (hβ1 hr).symm) (fun r hr => by rw [h1 r hr, Circle.exp_zero])
      (fun z hz => hβ (norm_of_mem_points hc hz)) hT (hout _) hT' (hout _),
    markedModEquiv_mk, Canon.MappingClassGroup.mk_eq_mk_iff, coe_markedDiffeoGroupEquiv, hR,
    coe_halfTurn]
  convert isSmoothlyIsotopicToId_spins hc (1 / 2) using 1
  funext x
  exact Homeomorph.symm_apply_apply _ _

/-- A diffeomorphism which turns the circles about the midpoint of two neighbours as the half twist
does, in a chart of the plane by an isometry, is in the class of a half twist along the segment
between them. -/
theorem isHalfTwist_of_isometry (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (hc : IsTurnCentre c)
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) (hL : L (1 / 2) = 1 / 2) (hor : planeOrientation.Preserves o fun z => c + L z)
    {T : Surface.markedDiffeoGroup o (points : Set ℂ)}
    (hT : ∀ z, (T : ℂ ≃ₜ ℂ) (c + L z) = c + L (Circle.exp (angle ‖z‖) * z)) :
    IsHalfTwist o points (segment ℝ (pairPoint c false) (pairPoint c true))
      (QuotientGroup.mk T) := by
  have h1 : (c : ℂ) + L (1 / 2) = pairPoint c true := by
    rw [hL]
    simp [pairPoint]
  have h2 : (c : ℂ) + L (-1 / 2) = pairPoint c false := by
    rw [neg_div, map_neg, hL]
    simp [pairPoint]
  refine ⟨fun z => c + L z, T, (L.toHomeomorph.trans (Homeomorph.addLeft (c : ℂ))).isEmbedding,
    (contDiff_const.add L.contDiff).contMDiff, hor, ?_, ?_, hT,
    fun x hx => absurd ⟨L.symm (x - c), by simp⟩ hx, rfl⟩
  · rw [← h1, ← h2, ← segment_translate_image]
    exact (image_image _ _ _).symm.trans
      (congrArg _ (image_segment ℝ L.toLinearEquiv.toLinearMap.toAffineMap _ _))
  · change _ = {(c : ℂ) + L (-1 / 2), (c : ℂ) + L (1 / 2)}
    rw [h1, h2]
    refine subset_antisymm ?_ (insert_subset_iff.2 ⟨?_, singleton_subset_iff.2 ?_⟩)
    · rintro _ ⟨⟨z, hz, rfl⟩, hx⟩
      rcases pairPoint_or_far hc (Finset.mem_coe.1 hx) with ⟨side, h⟩ | h
      · cases side
        exacts [Or.inl h, Or.inr h]
      · rw [add_sub_cancel_left, L.norm_map] at h
        linarith [mem_closedBall_zero_iff.1 hz]
    · exact ⟨⟨-1 / 2, by norm_num, h2⟩, pairPoint_mem_points hc _⟩
    · exact ⟨⟨1 / 2, by norm_num, h1⟩, pairPoint_mem_points hc _⟩

/-- The diffeomorphism of the half twist, for both orientations of the plane, and the class of its
inverse. -/
theorem exists_turn_eq_halfTurn (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (hc : IsTurnCentre c) :
    ∃ T : Surface.markedDiffeoGroup o (points : Set ℂ),
      (∀ z, (T : ℂ ≃ₜ ℂ) (c + z) = c + Circle.exp (angle ‖z‖) * z) ∧
      markedModEquiv o isTotallyDisconnected_points (QuotientGroup.mk T)⁻¹ =
        Canon.MappingClassGroup.mk o.toOther _ (halfTurn o.toOther hc) := by
  have hneg {z : ℂ} (hz : ‖z‖ = 1 / 2) (h : (c : ℂ) + z ∈ (points : Set ℂ)) :
      (c : ℂ) + -z ∈ (points : Set ℂ) := by
    rcases pairPoint_or_far hc (Finset.mem_coe.1 h) with ⟨side, h⟩ | h
    · have h' := pairPoint_half c side rfl
      rw [← h, add_sub_cancel_left, mul_neg_one] at h'
      rw [h']
      exact pairPoint_mem_points hc _
    · rw [add_sub_cancel_left, hz] at h
      norm_num at h
  obtain ⟨T, hT, -⟩ := exists_turn o (P := (points : Set ℂ)) (add_right_injective (c : ℂ))
    (contDiff_const.add contDiff_id).contMDiff (bijective_mfderiv_add (c : ℂ)) contDiff_angle
    (r₀ := 1 / 3) (R := 1) (by norm_num)
    (fun r hr => by rw [angle_of_le hr, angle_of_le (by norm_num)])
    (fun r hr => by rw [angle_of_ge (by linarith), Circle.exp_two_pi]) fun z => by
      by_cases hz : ‖z‖ = 1 / 2 ∨ ‖z‖ = 3 / 2
      · rcases hz with hz | hz <;> rw [hz]
        · rw [angle_half, exp_pi, Circle.coe_neg, Circle.coe_one, neg_one_mul]
          exact ⟨fun h => neg_neg z ▸ hneg ((norm_neg z).trans hz) h, hneg hz⟩
        · rw [angle_of_ge (by norm_num), Circle.exp_two_pi, Circle.coe_one, one_mul]
      · refine iff_of_false (fun h => hz ?_) fun h => hz (norm_of_mem_points hc h)
        have h' := norm_of_mem_points hc h
        rwa [norm_mul, Circle.norm_coe, one_mul] at h'
  refine ⟨T, hT, mk_eq_halfTurn o hc (T := T⁻¹) (α := ContinuousMap.const ℝ (2 * Real.pi) - angle)
    (contDiff_const.sub contDiff_angle) (r₀ := 1 / 3) (by norm_num) (fun r hr => ?_) ?_
    (fun r hr => ?_) fun z => ?_⟩
  · rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, angle_of_le hr,
      angle_of_le (by norm_num)]
    rfl
  · rw [ContinuousMap.sub_apply, angle_half, ContinuousMap.const_apply]
    ring
  · rw [ContinuousMap.sub_apply, angle_of_ge (by linarith), ContinuousMap.const_apply, sub_self]
  · change (T : ℂ ≃ₜ ℂ).symm _ = _
    rw [Homeomorph.symm_apply_eq]
    refine Eq.trans ?_ (hT _).symm
    rw [norm_mul, Circle.norm_coe, one_mul, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add,
      ContinuousMap.sub_apply, ContinuousMap.const_apply, add_sub_cancel, Circle.exp_two_pi,
      Circle.coe_one, one_mul]

/-- **The half turn about two neighbours** among the three marked points of the plane is the inverse
of an official half twist along the segment between them: it turns the disc around the segment
counterclockwise, while the official twist for the standard orientation is left-handed. -/
theorem exists_isHalfTwist_halfTurn (hc : IsTurnCentre c) :
    ∃ φ : Surface.MarkedMod planeOrientation (points : Set ℂ),
      IsHalfTwist planeOrientation points (segment ℝ (pairPoint c false) (pairPoint c true)) φ ∧
      markedModEquiv planeOrientation isTotallyDisconnected_points φ⁻¹ =
        Canon.MappingClassGroup.mk _ _ (halfTurn planeOrientation.toOther hc) := by
  obtain ⟨T, hT, h⟩ := exists_turn_eq_halfTurn planeOrientation hc
  refine ⟨_, isHalfTwist_of_isometry _ hc (LinearIsometryEquiv.refl ℝ ℂ) rfl (fun x => ?_) hT, h⟩
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (D := ContinuousLinearMap.id ℝ ℂ) ?_ (by simp)
  exact mfderiv_eq_fderiv.trans ((fderiv_const_add _).trans fderiv_fun_id)

/-- For the reversed orientation of the plane the half turn itself is an official half twist. -/
theorem exists_isHalfTwist_neg_halfTurn (hc : IsTurnCentre c) :
    ∃ φ : Surface.MarkedMod (-planeOrientation) (points : Set ℂ),
      IsHalfTwist (-planeOrientation) points
        (segment ℝ (pairPoint c false) (pairPoint c true)) φ ∧
      markedModEquiv (-planeOrientation) isTotallyDisconnected_points φ =
        Canon.MappingClassGroup.mk _ _ (halfTurn (-planeOrientation).toOther hc) := by
  obtain ⟨T, hT, h⟩ := exists_turn_eq_halfTurn (-planeOrientation) hc
  refine ⟨_, isHalfTwist_of_isometry _ hc (T := T⁻¹) Complex.conjLIE (by simp [map_ofNat])
    (fun x => ?_) fun z => ?_, h⟩
  · refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
      (D := (Complex.conjCLE : ℂ →L[ℝ] ℂ)) ?_ ?_
    · exact mfderiv_eq_fderiv.trans ((fderiv_const_add _).trans
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).fderiv)
    · rw [show LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 from
        Complex.det_conjAe]
      norm_num
  · change (T : ℂ ≃ₜ ℂ).symm _ = _
    rw [Homeomorph.symm_apply_eq]
    refine Eq.trans ?_ (hT _).symm
    rw [Complex.conjLIE_apply, Complex.conjLIE_apply, Complex.norm_conj,
      map_mul (starRingEnd ℂ) _ z, norm_mul, Circle.norm_coe, one_mul, ← mul_assoc,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]

/-- **The twist about the right pair of points**, for the standard orientation of the plane with the
marked points `-1`, `0` and `1`, is the square of the inverse of an official half twist along the
segment from `0` to `1`. -/
theorem exists_isHalfTwist_rightTwist :
    ∃ φ : Surface.MarkedMod planeOrientation (points : Set ℂ),
      IsHalfTwist planeOrientation points (segment ℝ 0 1) φ ∧
      markedModEquiv planeOrientation isTotallyDisconnected_points (φ⁻¹ ^ 2) =
        rightTwist planeOrientation.toOther := by
  obtain ⟨φ, hφ, h⟩ := exists_isHalfTwist_halfTurn (isTurnCentre_twistCentre true)
  refine ⟨φ, ?_, ?_⟩
  · convert hφ <;> (simp [pairPoint, twistCentre]; try norm_num)
  · rw [map_pow, h, ← twistHom_eq_halfTurn_sq]
    simp [twistHom]

/-- The twist about the left pair of points is the square of the inverse of an official half twist
along the segment from `-1` to `0`. -/
theorem exists_isHalfTwist_leftTwist :
    ∃ φ : Surface.MarkedMod planeOrientation (points : Set ℂ),
      IsHalfTwist planeOrientation points (segment ℝ (-1) 0) φ ∧
      markedModEquiv planeOrientation isTotallyDisconnected_points (φ⁻¹ ^ 2) =
        leftTwist planeOrientation.toOther := by
  obtain ⟨φ, hφ, h⟩ := exists_isHalfTwist_halfTurn (isTurnCentre_twistCentre false)
  refine ⟨φ, ?_, ?_⟩
  · convert hφ <;> (simp [pairPoint, twistCentre]; try norm_num)
  · rw [map_pow, h, ← twistHom_eq_halfTurn_sq]
    simp [twistHom]

end Published2.Links.MarkedHalfTwist
