/-
The zeros of the combing of a framing turned about the normal of a surface.
-/
import Canon.Lemmas.Kuperberg.FrameTwist
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Frame
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CircleExtension
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseUnit
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StrictCode

/-!
# Zeros of the combing and turns about the normal

A framing is turned on a surface about the normal, by an angle which is given by a map to the
circle, and about its first vector. On a disc of the surface the map to the circle has an angle. So
the zeros of the combing and their indices do not change.

## Main results

* `isZeroChart_of_phaseUnit`: charts at the zeros of the combing.
* `HasZeroPair.of_phaseUnit`: the zeros off the circles of a diagram.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h r : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {b : M → Circle} {p : M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- At a point the framing is turned by a screw. -/
theorem phaseUnit_eq_screw (hN : gradVec F h p ≠ 0) {a : ℝ} (ha : Circle.exp (2 * π * a) = b p) :
    phaseUnit (b p) (unitNormal F h p) = screw (π * a) (unitNormal F h p) := by
  rw [← phaseUnit_exp (norm_unitNormal hN), ← ha, Circle.coe_exp]
  congr 2
  push_cast
  ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- A point of the disc of a chart is an image of a point of the unit disc of the plane. -/
theorem exists_planePoint_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ unitDisc) :
    ∃ z : Metric.closedBall (0 : ℂ) 1, planePoint z = v := by
  have h1 : planePoint ⟨v 0, v 1⟩ = v := by
    ext i
    fin_cases i <;> simp [planePoint_apply, hv.1]
  exact ⟨⟨⟨v 0, v 1⟩, mem_closedBall_zero_iff.2 (by rw [← norm_planePoint, h1]; exact hv.2)⟩, h1⟩

/-- The map to the circle has an angle on the disc of a chart. -/
theorem exists_angle_of_isSurfaceChart [T2Space M] [NormalSpace M] (hχ : IsSurfaceChart o h χ)
    (hb : ContinuousOn b {p | h p = 0}) :
    ∃ a : C(M, ℝ), ∀ v ∈ unitDisc, Circle.exp (2 * π * a (χ v)) = b (χ v) := by
  let d : Metric.closedBall (0 : ℂ) 1 → M := fun z => χ (planePoint z)
  have hinj : Function.Injective d := fun z z' hz => by
    have h1 := hχ.2.1 hz
    have h2 : ‖planePoint ((z : ℂ) - z')‖ = 0 := by rw [map_sub, h1, sub_self, norm_zero]
    rw [norm_planePoint, norm_eq_zero, sub_eq_zero] at h2
    exact Subtype.ext h2
  obtain ⟨a, ha⟩ := exists_angle_of_isClosedEmbedding (d := d) (b := b)
    ((hχ.1.continuous.comp (planePoint.continuous.comp continuous_subtype_val)).isClosedEmbedding
      hinj) (hb.mono (by rintro _ ⟨z, rfl⟩; exact apply_eq_zero_of_mem hχ (planePoint_apply_two _)))
  refine ⟨a, fun v hv => ?_⟩
  obtain ⟨z, rfl⟩ := exists_planePoint_eq hv
  exact ha z

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the function of the surface along the first vector does not change, nor do
the zeros of the combing. -/
theorem frameGradient_of_phaseUnit (hN : gradVec F h p ≠ 0)
    (hG : ∀ v, G p v = F p (rotor (phaseUnit (b p) (unitNormal F h p)) (planeTurn (r p) v))) :
    frameGradient G h p 0 = frameGradient F h p 0 ∧
      (IsCombingZero G h p ↔ IsCombingZero F h p) := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (b p)
  have ha' : Circle.exp (2 * π * (a / (2 * π))) = b p := by
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ha]
  let K : (q : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q :=
    fun q => (planeTurn (r q)).symm.trans (G q)
  have hK : ∀ v, K p v = F p (rotor (screw (π * (a / (2 * π))) (unitNormal F h p)) v) := fun v => by
    rw [← phaseUnit_eq_screw hN ha']
    simp [K, hG]
  have hGK : twistFrame K r = G :=
    funext fun q => LinearEquiv.ext fun v => by simp [K, twistFrame]
  rw [← hGK]
  exact ⟨(frameGradient_twistFrame K r h p).1.trans (frameGradient_of_screw hN hK).1,
    (isCombingZero_twistFrame_iff K r h p).trans (isCombingZero_iff_of_screw hN hK)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The scalar products of the coordinates of tangent vectors do not change. -/
theorem inner_symm_of_phaseUnit (hN : gradVec F h p ≠ 0)
    (hG : ∀ v, G p v = F p (rotor (phaseUnit (b p) (unitNormal F h p)) (planeTurn (r p) v)))
    {p' : M} (hp : p = p') (v : TangentSpace (𝓡 3) p) (w : TangentSpace (𝓡 3) p') :
    inner ℝ ((G p).symm v) ((G p').symm w) = inner ℝ ((F p).symm v) ((F p').symm w) := by
  subst hp
  have h1 : Quaternion.normSq (phaseUnit (b p) (unitNormal F h p)) = 1 := by
    obtain ⟨a, ha⟩ := Circle.exp_surjective (b p)
    rw [phaseUnit_eq_screw (a := a / (2 * π)) hN (by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ha]), normSq_screw (norm_unitNormal hN)]
  have h2 : ∀ v, rotor (phaseUnit (b p) (unitNormal F h p)) (planeTurn (r p) ((G p).symm v)) =
      (F p).symm v := fun v => by
    rw [← LinearEquiv.symm_apply_apply (F p) (rotor _ _), ← hG, LinearEquiv.apply_symm_apply]
  have h3 := inner_planeTurn_symm (r p) (planeTurn (r p) ((G p).symm v))
    (planeTurn (r p) ((G p).symm w))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h3
  rw [h3, ← h2 v, ← h2 w, inner_rotor, h1, one_pow, one_mul]

section Charts

variable [T2Space M] [NormalSpace M] (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
  (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0) (hb : ContinuousOn b {p | h p = 0})
  (hG : ∀ p, h p = 0 → ∀ v, G p v =
    F p (rotor (phaseUnit (b p) (unitNormal F h p)) (planeTurn (r p) v)))

include hF hh hreg hb hG

/-- **The index of the combing does not change.** -/
theorem hasCombingIndex_of_phaseUnit (hχ : IsSurfaceChart o h χ) {w : ℤ}
    (hw : HasCombingIndex F χ w) : HasCombingIndex G χ w := by
  obtain ⟨a, ha⟩ := exists_angle_of_isSurfaceChart hχ hb
  let K := frameMul F fun p => rotor (screw (π * a p) (unitNormal F h p))
  have hK : ∀ p, h p = 0 → ∀ w, K p w = F p (rotor (screw (π * a p) (unitNormal F h p)) w) :=
    fun p hp => frameMul_apply F _ (bijective_of_det_pos (by
      rw [det_rotor, normSq_screw (norm_unitNormal (hreg p hp)), one_pow]
      exact one_pos))
  obtain ⟨t, ht, hper, hang⟩ :=
    (hasCombingIndex_of_screw hF hh hreg hχ a.continuous hK hw).twist r
  refine ⟨t, ht, hper, fun s => ?_⟩
  have hv : !₂[Real.cos s, Real.sin s, 0] ∈ unitDisc :=
    ⟨rfl, by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩
  have hv0 := apply_eq_zero_of_mem hχ hv.1
  have hGK : G (χ !₂[Real.cos s, Real.sin s, 0]) =
      twistFrame K r (χ !₂[Real.cos s, Real.sin s, 0]) := LinearEquiv.ext fun w => by
    rw [hG _ hv0, phaseUnit_eq_screw (hreg _ hv0) (ha _ hv)]
    exact (hK _ hv0 _).symm
  rw [hGK]
  exact hang s

/-- **A chart at a zero of the combing** is one for the turned framing. -/
theorem isZeroChart_of_phaseUnit {w : ℤ} (hχ : IsZeroChart o F h χ w) : IsZeroChart o G h χ w :=
  ⟨hχ.1, fun v hv hz => hχ.2.1 v hv ((frameGradient_of_phaseUnit
    (hreg _ (apply_eq_zero_of_mem hχ.1 hv.1)) (hG _ (apply_eq_zero_of_mem hχ.1 hv.1))).2.1 hz),
    hasCombingIndex_of_phaseUnit hF hh hreg hb hG hχ.1 hχ.2.2⟩

/-- **The zeros of the combing off the circles** are those of the turned framing. -/
theorem HasZeroPair.of_phaseUnit (hGF : IsFraming o G) (hZ : HasZeroPair o F h α β) :
    HasZeroPair o G h α β := by
  obtain ⟨χ, ⟨hS, -, hidx, χu, χl, hu, hl, hup, hdown, heq⟩, hoff, hzeros⟩ := hZ
  have hz : ∀ p, h p = 0 → (IsCombingZero G h p ↔ IsCombingZero F h p) := fun p hp =>
    (frameGradient_of_phaseUnit (hreg p hp) (hG p hp)).2
  have h0 : ∀ {ψ : EuclideanSpace ℝ (Fin 3) → M}, IsSurfaceChart o h ψ →
      frameGradient G h (ψ 0) 0 = frameGradient F h (ψ 0) 0 := fun hψ =>
    (frameGradient_of_phaseUnit (hreg _ (apply_eq_zero_of_mem hψ rfl))
      (hG _ (apply_eq_zero_of_mem hψ rfl))).1
  refine ⟨χ, isIndexTwoChart_of_hasCombingIndex hGF hS
    (hasCombingIndex_of_phaseUnit hF hh hreg hb hG hS hidx) ⟨χu, χl,
      isZeroChart_of_phaseUnit hF hh hreg hb hG hu, isZeroChart_of_phaseUnit hF hh hreg hb hG hl,
      by rwa [h0 hu.1], by rwa [h0 hl.1], ?_⟩, hoff,
    fun p hp hpz => hzeros p hp ((hz p hp).1 hpz)⟩
  rw [← heq]
  refine Set.ext fun p => and_congr_right ?_
  rintro ⟨v, hv, rfl⟩
  exact hz _ (apply_eq_zero_of_mem hS hv.1)

end Charts

end FurtherProofs.KuperbergFramed
