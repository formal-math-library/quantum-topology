/-
Framed diagrams after full turns about the first vector across discs of both handlebodies.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AxisPhase
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanTwist
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramedIn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseCode
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseSides

/-!
# Full turns across discs of both handlebodies

A Heegaard diagram presents a framing. In each handlebody the framing is turned about its first
vector, by an amount which is continuous up to full turns. On the Heegaard surface the two turns
differ by the square of a map to the circle. Then, after a change by unit quaternions which are
continuous on each handlebody, the turned framings agree on the surface, and the same diagram
presents the framing which they form.

## Main results

* `exists_isFraming_of_sides`: framings which are turned on the two sides of a surface.
* `IsFramedIn.exists_turn`: the turned framing of a diagram.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open IsPresentedFraming (IsFan IsPresentedIn)
open scoped Manifold ContDiff Topology Quaternion Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {H₁ H₂ : Set M}
  {g : ℕ} {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- The turn of the last two coordinates as a complex number. -/
theorem rotor_exp (x : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotor ((Circle.exp (π * x) : ℂ) : ℍ[ℝ]) v = planeTurn x v := by
  rw [← axisTurn_eq_coe, rotor_axisTurn_single, planeTurn_apply, mul_assoc]

omit [T2Space M] [CompactSpace M] in
/-- Two turns of a framing on the two sides of a surface give a framing if they agree there. -/
theorem exists_isFraming_of_sides (hF : IsFraming o F) (hH₁ : IsClosed H₁) (hH₂ : IsClosed H₂)
    (hH : H₁ ∪ H₂ = univ) {q₁ q₂ : M → ℍ[ℝ]} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    (hq : ∀ p, Quaternion.normSq (q₁ p) = 1 ∧ Quaternion.normSq (q₂ p) = 1) {w₁ w₂ b : M → Circle}
    (hw₁ : ContinuousOn (fun p => w₁ p ^ 2) H₁) (hw₂ : ContinuousOn (fun p => w₂ p ^ 2) H₂)
    (hb : ∀ p ∈ H₁ ∩ H₂, q₂ p = q₁ p * ((b p : ℂ) : ℍ[ℝ]) ∧ w₁ p ^ 2 = (b p * w₂ p) ^ 2) :
    ∃ G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p, IsFraming o G ∧
      (∀ p ∈ H₁, ∀ v, G p v = F p (rotor (q₁ p * ((w₁ p : ℂ) : ℍ[ℝ])) v)) ∧
        ∀ p ∈ H₂, ∀ v, G p v = F p (rotor (q₂ p * ((w₂ p : ℂ) : ℍ[ℝ])) v) := by
  classical
  let R : M → EndThree := fun p => if p ∈ H₂ then rotor (q₂ p * ((w₂ p : ℂ) : ℍ[ℝ])) else
    rotor (q₁ p * ((w₁ p : ℂ) : ℍ[ℝ]))
  have hR₂ : ∀ p ∈ H₂, R p = rotor (q₂ p * ((w₂ p : ℂ) : ℍ[ℝ])) := fun p hp => if_pos hp
  have hR₁ : ∀ p ∈ H₁, R p = rotor (q₁ p * ((w₁ p : ℂ) : ℍ[ℝ])) := fun p hp => by
    by_cases hp₂ : p ∈ H₂
    · obtain ⟨h1, h2⟩ := hb p ⟨hp, hp₂⟩
      rw [hR₂ p hp₂, h1, mul_assoc, ← Quaternion.coeComplex_mul, ← Circle.coe_mul, rotor_mul,
        rotor_mul, rotor_coe_eq_of_sq_eq h2]
    · exact if_neg hp₂
  have hRc : Continuous R := by
    rw [← continuousOn_univ, ← hH]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hH₁ hH₂
    · refine ContinuousOn.congr ?_ hR₁
      simp only [rotor_mul]
      exact (continuous_rotor.comp hq₁).continuousOn.mul (continuousOn_rotor_coe hw₁)
    · refine ContinuousOn.congr ?_ hR₂
      simp only [rotor_mul]
      exact (continuous_rotor.comp hq₂).continuousOn.mul (continuousOn_rotor_coe hw₂)
  have hdet : ∀ p, 0 < (R p).det := fun p => by
    have hp : p ∈ H₁ ∪ H₂ := hH ▸ mem_univ p
    rcases hp with hp | hp
    · rw [hR₁ p hp, det_rotor, map_mul, (hq p).1, normSq_coe_circle, one_mul, one_pow]
      exact one_pos
    · rw [hR₂ p hp, det_rotor, map_mul, (hq p).2, normSq_coe_circle, one_mul, one_pow]
      exact one_pos
  refine ⟨frameMul F R, isFraming_frameMul hF hRc hdet, fun p hp v => ?_, fun p hp v => ?_⟩
  · rw [frameMul_apply F R (bijective_of_det_pos (hdet p)), hR₁ p hp]
  · rw [frameMul_apply F R (bijective_of_det_pos (hdet p)), hR₂ p hp]

/-- **A framed diagram stays one after full turns about the first vector**, across discs of both
handlebodies. -/
theorem IsFramedIn.exists_turn (hF : IsFramedIn o F H₁ H₂ α β χ) {r₁ r₂ : M → ℝ}
    (h₁ : ContinuousOn (fun p => Circle.exp (2 * π * r₁ p)) H₁)
    (h₂ : ContinuousOn (fun p => Circle.exp (2 * π * r₂ p)) H₂) {b : M → Circle}
    (hb : ContinuousOn b (H₁ ∩ H₂)) (hr : ∀ p ∈ H₁ ∩ H₂,
      Circle.exp (2 * π * r₁ p) = b p ^ 2 * Circle.exp (2 * π * r₂ p)) :
    ∃ (G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (u₁ u₂ : M → ℍ[ℝ]),
      IsFramedIn o G H₁ H₂ α β χ ∧ ContinuousOn u₁ H₁ ∧ ContinuousOn u₂ H₂ ∧
      (∀ p, Quaternion.normSq (u₁ p) = 1 ∧ Quaternion.normSq (u₂ p) = 1) ∧
      (∀ p ∈ H₁, ∀ v, G p v =
        F p (rotor (axisTurn (π * r₁ p) (EuclideanSpace.single 0 1) * u₁ p) v)) ∧
      (∀ p ∈ H₂, ∀ v, G p v =
        F p (rotor (axisTurn (π * r₂ p) (EuclideanSpace.single 0 1) * u₂ p) v)) ∧
      ∀ p ∈ H₁ ∩ H₂, u₂ p = ((b p : ℂ) : ℍ[ℝ]) * u₁ p := by
  classical
  obtain ⟨hP, c, lower, upper, n, t, hcode⟩ := hF
  obtain ⟨h, ϑl, ψl, ϑu, ψu, hC, hZ, hR⟩ := isFramedHeegaardCode_iff.1 hcode
  have hS : H₁ ∩ H₂ = {p | h p = 0} := by
    rw [hC.eq_lower, hC.eq_upper]
    exact Set.ext fun p => ⟨fun hp => le_antisymm hp.1 hp.2, fun hp => ⟨hp.le, hp.ge⟩⟩
  have hS₁ : ∀ p, h p = 0 → p ∈ H₁ := fun p hp => (hS.ge hp).1
  have hS₂ : ∀ p, h p = 0 → p ∈ H₂ := fun p hp => (hS.ge hp).2
  have hmem : ∀ {p}, p ∈ H₁ → p ∈ H₂ → h p = 0 := fun h1 h2 => hS.le ⟨h1, h2⟩
  rw [hS] at hb
  -- the map to the circle, made `1` near the zeros of the combing
  obtain ⟨A, V, hV, hVα, hVβ, hVχ, hA⟩ := exists_angle_near_zeros hC hP hb
  let b' : M → Circle := fun p => b p * Circle.exp (-(2 * π * A p))
  have hb' : ContinuousOn b' {p | h p = 0} := hb.mul
    (Circle.exp.continuous.comp (continuous_const.mul A.continuous).neg).continuousOn
  have hb1 : ∀ p, h p = 0 → p ∈ V → b' p = 1 := fun p hp hpV => by
    simp only [b']
    rw [← hA p hp hpV, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
  have hα0 : ∀ i z, h (α i z) = 0 := fun i z =>
    hS.le (hC.isHeegaardDiagram.lower_subset i ⟨z, rfl⟩)
  have hβ0 : ∀ j z, h (β j z) = 0 := fun j z =>
    hS.le (hC.isHeegaardDiagram.upper_subset j ⟨z, rfl⟩)
  obtain ⟨q₁, q₂, hq₁, hq₂, hq1, hq, hqχ, ⟨Θ, hΘ⟩, Θ', hΘ'⟩ :=
    exists_phase_extension hC hZ hP hb' hV hVα hVβ hVχ hb1
  have hr' : ∀ p, h p = 0 → Circle.exp (2 * π * (r₁ p - 2 * A p)) =
      b' p ^ 2 * Circle.exp (2 * π * r₂ p) := fun p hp => by
    have h3 : 2 * π * (r₁ p - 2 * A p) = 2 * π * r₁ p + (-(2 * π * A p) + -(2 * π * A p)) := by ring
    rw [h3, Circle.exp_add, Circle.exp_add, hr p (hS.ge hp), ← sq, mul_right_comm, ← mul_pow]
  have h₁' : ContinuousOn (fun p => Circle.exp (2 * π * (r₁ p - 2 * A p))) H₁ := by
    simp only [mul_sub, Circle.exp_sub]
    exact h₁.div' (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.mul
      A.continuous))).continuousOn
  obtain ⟨T, hT, hcodeT⟩ := exists_isFramedHeegaardCode_of_phaseUnit (r := r₂) hC hZ hR hb'
    (fun i => hb1 _ (hα0 i 1) (hVα i)) (fun j => hb1 _ (hβ0 j 1) (hVβ j))
    (fun i => by
      obtain ⟨R, h3, h4, h5⟩ := exists_angle_of_isFan hΘ' h₁' i
      exact ⟨R, h3, h4, fun s => (h5 s).trans (hr' _ (hα0 _ _))⟩)
    fun j => exists_angle_of_isFan hΘ h₂ j
  obtain ⟨y, hy⟩ := (hT.dense_compl ℝ).nonempty
  have hsq : ∀ x : ℝ, Circle.exp (π * x) ^ 2 = Circle.exp (2 * π * x) := fun x => by
    rw [sq, ← Circle.exp_add]
    ring_nf
  have hadd : ∀ x : ℝ, Circle.exp (2 * π * (x + y)) =
      Circle.exp (2 * π * x) * Circle.exp (2 * π * y) := fun x => by rw [mul_add, Circle.exp_add]
  have h₁y : ContinuousOn (fun p => Circle.exp (2 * π * (r₁ p - 2 * A p + y))) H₁ := by
    simp only [hadd]
    exact h₁'.mul continuousOn_const
  have h₂y : ContinuousOn (fun p => Circle.exp (2 * π * (r₂ p + y))) H₂ := by
    simp only [hadd]
    exact h₂.mul continuousOn_const
  obtain ⟨G, hG, hG₁, hG₂⟩ := exists_isFraming_of_sides hC.isFraming
    (w₁ := fun p => Circle.exp (π * (r₁ p - 2 * A p + y)))
    (w₂ := fun p => Circle.exp (π * (r₂ p + y))) (b := b')
    (hC.eq_lower ▸ isClosed_le hC.contMDiff.continuous continuous_const)
    (hC.eq_upper ▸ isClosed_le continuous_const hC.contMDiff.continuous)
    (eq_univ_of_forall fun p => by rw [hC.eq_lower, hC.eq_upper]; exact le_total (h p) 0) hq₁ hq₂
    hq1 (by simpa only [hsq] using h₁y) (by simpa only [hsq] using h₂y) fun p hp =>
      ⟨(hq p (hS.le hp)).2, by rw [mul_pow, hsq, hsq, hadd, hadd, hr' p (hS.le hp), mul_assoc]⟩
  have hplane : ∀ (q : ℍ[ℝ]) (x : ℝ) (v : VecThree),
      rotor (q * ((Circle.exp (π * x) : ℂ) : ℍ[ℝ])) v = rotor q (planeTurn x v) := fun q x v => by
    rw [rotor_mul_apply, rotor_exp]
  have hcode' := hcodeT y hy G hG fun p hp v => by
    rw [hG₂ p (hS₂ p hp), hplane, (hq p hp).1]
  have hone : ∀ x : ℝ, planeTurn x (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 :=
    fun x => by
      rw [planeTurn_apply]
      ext i
      fin_cases i <;> simp
  have hfan : ∀ {q : M → ℍ[ℝ]} {p : M}, Quaternion.normSq (q p) = 1 → ∀ v,
      frameMul F (fun p => rotor (q p)) p v = F p (rotor (q p) v) := fun {q p} hq v =>
    frameMul_apply F _ (bijective_of_det_pos (by rw [det_rotor, hq, one_pow]; exact one_pos)) v
  obtain ⟨p1, p2, p3, p4, p5, hmodel, -, -⟩ := hP
  have hpres : IsPresentedIn o G H₁ H₂ α β χ := by
    refine ⟨p1, p2, p3, p4, p5, fun v hv => ?_, ⟨Θ, isFan_congr (isFan_twistFrame hΘ h₂y)
      fun p hp => LinearEquiv.ext fun v => ?_⟩, Θ', isFan_congr (isFan_twistFrame hΘ' h₁y)
      fun p hp => LinearEquiv.ext fun v => ?_⟩
    · obtain ⟨c, hc, hcv⟩ := hmodel v hv
      obtain ⟨h3, h4⟩ := hqχ _ ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
      refine ⟨c, hc, Eq.trans ?_ hcv⟩
      rcases le_total (v 2) 0 with h5 | h5
      · rw [hG₁ _ ((p4 v).1.2 h5), h3, hplane, hone, rotor_one]
        rfl
      · rw [hG₂ _ ((p4 v).2.2 h5), h4, hplane, hone, rotor_one]
        rfl
    · rw [hG₂ p hp, hplane]
      exact (hfan (hq1 p).2 _).symm
    · rw [hG₁ p hp, hplane]
      exact (hfan (hq1 p).1 _).symm
  -- the unit quaternions
  refine ⟨G, fun p => (((Circle.exp (π * r₁ p))⁻¹ : Circle) : ℂ) * q₁ p *
      ((Circle.exp (π * r₁ p) : ℂ) : ℍ[ℝ]) * ((Circle.exp (π * (y - 2 * A p)) : ℂ) : ℍ[ℝ]),
    fun p => (((Circle.exp (π * r₂ p))⁻¹ : Circle) : ℂ) * q₂ p *
      ((Circle.exp (π * r₂ p) : ℂ) : ℍ[ℝ]) * ((Circle.exp (π * y) : ℂ) : ℍ[ℝ]), ⟨hpres, _, hcode'⟩,
    ?_, ?_, fun p => ?_, fun p hp v => ?_, fun p hp v => ?_, fun p hp => ?_⟩
  · exact (continuousOn_inv_mul_mul (by simpa only [hsq] using h₁) hq₁.continuousOn).mul
      (continuous_coeComplex.comp (continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul (continuous_const.sub
          (continuous_const.mul A.continuous)))))).continuousOn
  · exact (continuousOn_inv_mul_mul (by simpa only [hsq] using h₂) hq₂.continuousOn).mul
      continuousOn_const
  · simp only [map_mul, normSq_coe_circle, (hq1 p).1, (hq1 p).2, mul_one, and_self]
  · rw [hG₁ p hp, axisTurn_eq_coe, mul_inv_mul_mul, ← Circle.exp_add]
    ring_nf
  · rw [hG₂ p hp, axisTurn_eq_coe, mul_inv_mul_mul, ← Circle.exp_add]
    ring_nf
  · have h3 : Circle.exp (π * r₁ p) ^ 2 = (b p * Circle.exp (π * r₂ p)) ^ 2 := by
      rw [mul_pow, hsq, hsq, hr p hp]
    have h4 : Circle.exp (π * (y - 2 * A p)) =
        Circle.exp (-(2 * π * A p)) * Circle.exp (π * y) := by
      rw [← Circle.exp_add]
      ring_nf
    beta_reduce
    rw [(hq p (hS.le hp)).2, inv_mul_mul_eq h3, h4, Circle.coe_mul, Quaternion.coeComplex_mul]
    simp only [mul_assoc]

end FurtherProofs.KuperbergFramed
