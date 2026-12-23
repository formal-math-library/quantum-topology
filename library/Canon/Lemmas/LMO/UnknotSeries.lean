import Canon.LMO.Universal
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Kirby.SurgeryClosed
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.LMO.OmegaSeries
import Canon.Lemmas.LMO.UnknotUnit
import Canon.Lemmas.Manifold3.UnknotSurgeryMirror
import Canon.Lemmas.FurtherNotions.ModifiedIntegral
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The series Ω of unknots, and of isotopic presentations

Facts on the series `Ω` computed from single presentations: isotopic Morse framed links give the
same series, and the unknots with framings `1` and `-1` give the unit series in all degrees.

## Main results

* `LMO.omega_eq_of_isotopic_of_isMorse`: isotopy invariance of `Ω_n`, for any number of
  components.
* `LMO.omega_unknot_eq_one`: `Ω_n` of the unknots with framings `±1` is the unit, for every `n`.
* `LMO.iotaClass_one_unknot`, `LMO.component_one_omegaSeries_unknot`: the term of degree one for
  the unknot with a positive framing.
-/

open scoped Manifold
open Metric

noncomputable section

namespace LMO

open Jacobi

/-- The hump, with whatever framing, is a Morse link. -/
theorem isMorse_omega_unknot (f : ℤ) : (omega.unknot f).toLink.IsMorse :=
  Kontsevich.Invariance.isMorse_hump

/-- Isotopic Morse links in `ℝ³` with the same framings, with any number of components, have the
same elements `Ω_n`: the final framed integral and the linking matrix are isotopy invariants. -/
theorem omega_eq_of_isotopic_of_isMorse (n : ℕ) {k : ℕ}
    {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hK : K.IsMorse) (hK' : K'.IsMorse)
    (h : K.IsotopicB K') (w : Fin k → ℤ) :
    omega n (⟨K, w⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) =
      omega n ⟨K', w⟩ := by
  have hm : K.toSphere.linkingMatrix w = K'.toSphere.linkingMatrix w := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Knot.Link.linkingMatrix_apply_self, Knot.Link.linkingMatrix_apply_self]
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
        Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
        (Knot.Link.isotopic_toSphere_iff.2 h).sphereLinkingNumber_eq i j]
  have hz : modifiedIntegral (⟨K, w⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) =
      modifiedIntegral ⟨K', w⟩ := by
    rw [FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hK,
      FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hK',
      Kontsevich.finalFramedIntegral_eq_of_isotopic_of_isMorse hK hK' h w]
  unfold omega
  rw [show (Knot.IntFramedLink.toSphere (⟨K, w⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)).toLink = K.toSphere from rfl,
    show (Knot.IntFramedLink.toSphere (⟨K', w⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)).toLink = K'.toSphere from rfl,
    hz, hm]

/-- For the unknot with a positive framing the correction in `Ω_n` is the inverse class of the
unknot with framing `1`. -/
theorem omega_unknot_of_pos (n : ℕ) {f : ℤ} (hf : 0 < f) :
    omega n (omega.unknot f) =
      Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot 1))) *
        omega.iotaClass ℂ n (modifiedIntegral (omega.unknot f)) := by
  have h : (0 : ℝ) < ((omega.unknot f).framing 0 : ℝ) := Int.cast_pos.2 hf
  unfold omega
  rw [linkingMatrix_map_fin_one, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal,
    Fintype.card_subtype, Fintype.card_subtype]
  simp [h, not_lt.2 h.le]

/-- For the unknot with a negative framing the correction in `Ω_n` is the inverse class of the
unknot with framing `-1`. -/
theorem omega_unknot_of_neg (n : ℕ) {f : ℤ} (hf : f < 0) :
    omega n (omega.unknot f) =
      Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-1)))) *
        omega.iotaClass ℂ n (modifiedIntegral (omega.unknot f)) := by
  have h : ((omega.unknot f).framing 0 : ℝ) < 0 := Int.cast_lt_zero.2 hf
  unfold omega
  rw [linkingMatrix_map_fin_one, Matrix.posInertia_diagonal, Matrix.negInertia_diagonal,
    Fintype.card_subtype, Fintype.card_subtype]
  simp [h, not_lt.2 h.le]

/-- The unknots with framings `1` and `-1` have the unit for `Ω_n`, for every `n`. -/
theorem omega_unknot_eq_one (n : ℕ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    omega n (omega.unknot ε) = 1 := by
  rcases hε with rfl | rfl
  · rw [omega_unknot_of_pos n one_pos]
    exact Ring.inverse_mul_cancel _ (isUnit_iotaClass_unknot n one_ne_zero)
  · rw [omega_unknot_of_neg n (by norm_num)]
    exact Ring.inverse_mul_cancel _ (isUnit_iotaClass_unknot n (by norm_num))

/-- The series computed from the unknot with framing `1` or `-1` is the unit series, in all
degrees. -/
theorem omegaSeries_unknot_eq_one (M : BordismB.ClosedOrientedManifold 3) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hL : (omega.unknot ε).toLink.IsMorse)
    (hM : Kirby.IsSurgery (omega.unknot ε).toSphere M.carrier M.orientation) :
    omegaSeries M (omega.unknot ε) hL hM = 1 := by
  apply GradedCompletion.ext
  intro n
  rw [component_omegaSeries, GradedCompletion.component_one, omega_unknot_eq_one n hε]
  split_ifs with hn
  · rfl
  · rw [← map_one (Space.Truncated.mk ℂ n), omegaSeries.topPart_mk,
      Space.vertexProj_of_mem_ne ℂ (by omega : (0 : ℕ) ≠ 2 * n) (Space.one_mem_trivalentPart ℂ)]

/-- The class `[ι_1(Ž(U_f))]` of the unknot with framing `f`, drawn as the hump. -/
theorem iotaClass_one_unknot (f : ℤ) :
    omega.iotaClass ℂ 1 (modifiedIntegral (omega.unknot f)) =
      Space.Truncated.mk ℂ 1
        ((-(f : ℂ)) • 1 + (((f : ℂ) ^ 2 + 2) / 48) • Diagram.theta.cls ℂ) := by
  change Space.Truncated.mk ℂ 1 (∑ d ∈ Finset.range 3,
    iota.withLoop ℂ (-2 * ((1 : ℕ) : ℂ)) 1 1 (modifiedIntegral (omega.unknot f) d)) = _
  congr 1
  have ha : algebraMap ℚ ℂ (1 / 6) = (1 / 6 : ℂ) := by norm_num
  have hb : algebraMap ℚ ℂ (-1 / 3) = (-1 / 3 : ℂ) := by norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    iota_eq_zero_of_mem_degree_zero ℂ _ 0 (modifiedIntegral (omega.unknot f) 0).2,
    modifiedIntegral_unknot_apply_one, modifiedIntegral_unknot_apply_two, map_smul, map_sub,
    map_smul, map_smul, iota_one_theta, iota_one_side, iota_one_cross, ha, hb, zero_add,
    smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 2
  · norm_num
  · ring

/-- The part of degree one of the class of `a + b θ` is `b θ`. -/
theorem topPart_one_mk (a b : ℂ) :
    omegaSeries.topPart ℂ 1
        (Space.Truncated.mk ℂ 1 (a • (1 : Space ℂ Empty) + b • Diagram.theta.cls ℂ)) =
      b • Diagram.theta.cls ℂ := by
  rw [omegaSeries.topPart_mk, map_add, map_smul, map_smul,
    Space.vertexProj_of_mem_ne ℂ (by norm_num : (0 : ℕ) ≠ 2 * 1) (Space.one_mem_trivalentPart ℂ),
    smul_zero, zero_add, Space.vertexProj_of_mem ℂ (2 * 1) theta_mem_trivalentPart_two]

/-- The term of degree one of the series computed from the unknot with framing `f > 0` is
`-(f - 1)(f - 2)/48` times the theta graph. -/
theorem component_one_omegaSeries_unknot (M : BordismB.ClosedOrientedManifold 3) {f : ℤ}
    (hf : 0 < f) (hL : (omega.unknot f).toLink.IsMorse)
    (hM : Kirby.IsSurgery (omega.unknot f).toSphere M.carrier M.orientation) :
    GradedCompletion.component (Space.degreePart ℂ) 1 (omegaSeries M (omega.unknot f) hL hM) =
      (-(((f : ℂ) - 1) * ((f : ℂ) - 2) / 48)) • Diagram.theta.cls ℂ := by
  have hθ := theta_mem_trivalentPart_two
  have h : omega 1 (omega.unknot f) = Space.Truncated.mk ℂ 1
      ((f : ℂ) • 1 + (-(((f : ℂ) - 1) * ((f : ℂ) - 2) / 48)) • Diagram.theta.cls ℂ) := by
    rw [omega_unknot_of_pos 1 hf,
      Ring.inverse_mul_eq_iff_eq_mul _ _ _ (isUnit_iotaClass_unknot 1 one_ne_zero),
      iotaClass_one_unknot, iotaClass_one_unknot,
      Space.Truncated.mk_add_mul_mk_add ℂ (by norm_num) _ _
        (Submodule.smul_mem _ _ hθ) (Submodule.smul_mem _ _ hθ),
      smul_smul, smul_smul, ← add_smul]
    congr 2
    · congr 1
      push_cast
      ring
    · congr 1
      push_cast
      ring
  rw [component_omegaSeries, if_neg one_ne_zero, h, topPart_one_mk]

/-- The great circle of the 3-sphere is isotopic to the hump seen in the sphere. -/
theorem greatCircle_isotopicB_unknot (f : ℤ) :
    (⟨Knot.SphereTube.greatCircle, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1).IsotopicB
      (omega.unknot f).toSphere := by
  refine ⟨Equiv.refl _, fun _ => false, ?_, fun _ => rfl⟩
  have h : Knot.SphereTube.greatCircle.IsotopicB (omega.unknot f).toSphere.toLink := by
    rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
    exact Knot.Link.isotopic_toSphere_iff.2 Kontsevich.Invariance.unknot_isotopic_hump
  refine (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => ?_)).trans h
  rfl

end LMO

end
