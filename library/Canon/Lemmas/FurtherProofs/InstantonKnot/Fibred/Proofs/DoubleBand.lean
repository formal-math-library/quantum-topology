/-
Half of a double is a product if the angle of the double is fibred.
-/
import Canon.Lemmas.Manifold.SquareRootDouble.Orientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.HalfSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.LevelBand
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.SeamCollar
import Canon.Lemmas.Surface.TypeEuler

/-!
# The halves of a fibred double

If the angle of the double of the complement of a fibre is homotopic to a map without critical
points, whose fibre is no less complex than the seams, then the half of the double above the seams
is a product from one seam to the other.

## Main results

* `FurtherProofs.PropertyP.IsCollar.exists_band_prod_double`
-/

noncomputable section

open Set Filter Function Topology Complex AlgebraicTopology
open scoped Manifold ContDiff ComplexConjugate

/-- An arc of the circle in terms of the angle from its middle. -/
theorem Circle.mem_image_exp_Icc_iff {a b : ℝ} (hab : b < a + 1) {z : Circle} :
    z ∈ (fun t : ℝ => Circle.exp (2 * Real.pi * t)) '' Icc a b ↔
      |arg ((z / Circle.exp (Real.pi * (a + b)) : Circle) : ℂ)| ≤ Real.pi * (b - a) := by
  have hπ := Real.pi_pos
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [← Circle.exp_sub, show 2 * Real.pi * t - Real.pi * (a + b) =
      Real.pi * (2 * t - (a + b)) by ring, Circle.arg_exp (by nlinarith [ht.1])
      (by nlinarith [ht.2]), abs_mul, abs_of_pos hπ]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hπ.le
  · intro h
    set θ := arg ((z / Circle.exp (Real.pi * (a + b)) : Circle) : ℂ)
    have h1 := abs_le.1 h
    refine ⟨(a + b) / 2 + θ / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · have : -(b - a) / 2 ≤ θ / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    · have : θ / (2 * Real.pi) ≤ (b - a) / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    · show Circle.exp (2 * Real.pi * ((a + b) / 2 + θ / (2 * Real.pi))) = z
      rw [show 2 * Real.pi * ((a + b) / 2 + θ / (2 * Real.pi)) = Real.pi * (a + b) + θ by
        field_simp, Circle.exp_add, Circle.exp_arg, mul_div_cancel]

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  [ConnectedSpace S] {E : N → ℂ} {J : S × ℝ → N} {ρ r : ℝ}

/-- **The upper half of a fibred double is a product** from the lower seam to the upper one. -/
theorem IsCollar.exists_band_prod_double (o : Manifold.Orientation (𝓡 3) N) (hJ : IsCollar E J ρ)
    (hρ : ρ < Real.pi) (H : IsFold 3 E r) (hr : Real.pi - ρ < r) [ConnectedSpace H.Double] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (h : InstantonKnot.IsFibredMap fun y : H.Double => -I * H.angle y) :
    ∃ P : C({y : H.Double | H.angle y = -I} × unitInterval, H.Double), Injective P ∧
      range P = {y | 0 ≤ H.height y} ∧ (∀ y, P (y, 0) = y) ∧
      range (fun y => P (y, 1)) = {y | H.angle y = I} := by
  obtain ⟨oD, -⟩ := H.regularZero.exists_orientation o
  obtain ⟨u, hu, hreg, hle⟩ := h
  beta_reduce at hreg hle
  have hA : IsCircleMap H.angle := ⟨H.contMDiff_angle, H.norm_angle⟩
  have hB : IsCircleMap fun y => -I * H.angle y :=
    IsCircleMap.mul ⟨contMDiff_const, fun _ => by rw [norm_neg, norm_I]⟩ hA
  have hG : IsCircleMap fun y => -I * H.angle y * exp (u y * I) := hB.mul (.exp hu)
  let Φ := Manifold.OverHalfSpace.diffeomorph 3 H.Double ∞
  obtain ⟨y₀⟩ : Nonempty H.Double := inferInstance
  -- the two seams
  have hI : ((Circle.exp (2 * Real.pi * (1 / 4)) : Circle) : ℂ) = I := by
    rw [Circle.coe_exp, show ((2 * Real.pi * (1 / 4) : ℝ) : ℂ) * I = Real.pi / 2 * I by
      push_cast
      ring, exp_pi_div_two_mul_I]
  have hI' : ((Circle.exp (2 * Real.pi * (-1 / 4)) : Circle) : ℂ) = -I := by
    rw [show 2 * Real.pi * (-1 / 4) = -(2 * Real.pi * (1 / 4)) by ring, Circle.exp_neg,
      Circle.coe_inv, hI, inv_I]
  have hseam : ∀ t : ℝ, t = -1 / 4 ∨ t = 1 / 4 → ∃ (k : ℂ) (c : S × ℝ → H.Double) (δ : ℝ),
      ‖k‖ = 1 ∧ IsCollar (fun y => k * H.angle y) c δ ∧
        ∀ y, H.angle y = Circle.exp (2 * Real.pi * t) ↔ k * H.angle y = 1 := by
    rintro t (rfl | rfl)
    · obtain ⟨c, δ, -, hc, -⟩ := hJ.exists_isCollar_double_neg hρ H hr
      refine ⟨I, c, δ, norm_I, hc, fun y => ?_⟩
      rw [hI', mul_comm, ← eq_div_iff I_ne_zero, one_div, inv_I]
    · obtain ⟨c, δ, -, hc, -⟩ := hJ.exists_isCollar_double hρ H hr
      refine ⟨-I, c, δ, by rw [norm_neg, norm_I], hc, fun y => ?_⟩
      rw [hI, mul_comm, ← eq_div_iff (neg_ne_zero.2 I_ne_zero), one_div, inv_neg, inv_I, neg_neg]
  let L : C(Manifold.OverHalfSpace 3 H.Double, ℝ) := ⟨fun y => Real.pi / 2 - u (Φ.symm y),
    continuous_const.sub (hu.continuous.comp Φ.symm.continuous)⟩
  have hL : ∀ y, hA.inCircle y = hG.inCircle y * Circle.exp (L y) := fun y => Circle.ext <| by
    show H.angle (Φ.symm y) = -I * H.angle (Φ.symm y) * exp (u (Φ.symm y) * I) *
      exp ((Real.pi / 2 - u (Φ.symm y) : ℝ) * I)
    rw [mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, add_sub_cancel, ofReal_div, ofReal_ofNat,
      exp_pi_div_two_mul_I]
    linear_combination H.angle (Φ.symm y) * I_sq
  have hnorm := hG.thurstonNormOfHom_toClass oD hreg (Φ y₀)
  have hcomp : complexity (fun y => -I * H.angle y) = 2 * g - 2 := by
    obtain ⟨c, δ, -, hc, -⟩ := hJ.exists_isCollar_double hρ H hr
    rw [hc.complexity_eq, hS.eulerCharacteristic_eq_of_compact.2]
    push_cast
    ring
  obtain ⟨P, hP, hPr, hP0, hP1⟩ := Manifold3.exists_band_prod_of_forward
    (Manifold.OverHalfSpace.orientation 3 oD) ModelWithCorners.Boundaryless.boundary_eq_empty
    hG.contMDiff_inCircle (fun y => hG.exists_angularSpeed_pos_iff.2 (hreg _)) (fun _ => rfl)
    hA.contMDiff_inCircle hL (a := -1 / 4) (b := 1 / 4) (by norm_num) (by norm_num)
    (fun t ht x hx => by
      obtain ⟨k, c, δ, hk, hc, hkc⟩ := hseam t ht
      refine (hA.exists_angularSpeed_pos_iff.2 fun h0 => ?_).imp fun _ h => h.ne'
      have h1 : IsCircleMap fun y => k * H.angle y :=
        IsCircleMap.mul ⟨contMDiff_const, fun _ => hk⟩ hA
      refine hc.mfderiv_ne_zero h1.contMDiff ((hkc _).1 (congrArg Subtype.val hx)) ?_
      have h2 := (H.contMDiff_angle.mdifferentiableAt (by simp) :
        MDifferentiableAt _ _ _ (Φ.symm x)).hasMFDerivAt
      replace h2 :=
        ((hasFDerivAt_id (𝕜 := ℝ) (H.angle (Φ.symm x))).const_mul k).hasMFDerivAt.comp _ h2
      rw [h0] at h2
      exact h2.mfderiv.trans (ContinuousLinearMap.comp_zero _))
    fun t ht => by
      obtain ⟨k, c, δ, hk, hc, hkc⟩ := hseam t ht
      obtain ⟨e⟩ := hc.nonempty_homeomorph
      refine ⟨g, 0, hS.of_homeomorph (e.trans ((Homeomorph.setCongr (Set.ext fun y =>
        (hkc y).symm)).trans (hA.fibreHomeomorph _).symm)), ?_, ?_⟩
      · simp [Surface.chiMinusOfType]
        omega
      · rw [hnorm, Surface.chiMinusOfType, Nat.cast_le]
        omega
  -- back to the charts in space
  have hmem : ∀ y, hA.inCircle (Φ y) ∈
      (fun t : ℝ => Circle.exp (2 * Real.pi * t)) '' Icc (-1 / 4) (1 / 4) ↔ 0 ≤ H.height y :=
    fun y => by
    rw [Circle.mem_image_exp_Icc_iff (by norm_num), show Real.pi * (-1 / 4 + 1 / 4) = 0 by ring,
      show Real.pi * (1 / 4 - -1 / 4) = Real.pi / 2 by ring, Circle.exp_zero, div_one,
      hA.coe_inCircle_apply, abs_arg_le_pi_div_two_iff]
    exact (le_div_iff₀ H.mem_Ioo.1).trans (by rw [zero_mul])
  let κ : {y : H.Double | H.angle y = -I} →
      ↥(hA.inCircle ⁻¹' {Circle.exp (2 * Real.pi * (-1 / 4))}) := fun y =>
    ⟨Φ y, Circle.ext ((hA.coe_inCircle_apply y).trans (y.2.trans hI'.symm))⟩
  have hκ : Continuous κ := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
  have hκs : Surjective κ := fun x => ⟨⟨Φ.symm x, (congrArg Subtype.val x.2).trans hI'⟩,
    Subtype.ext (Φ.apply_symm_apply x.1)⟩
  refine ⟨⟨fun p => Φ.symm (P (κ p.1, p.2)), by fun_prop⟩, fun p q h => ?_, ?_, fun y => ?_, ?_⟩
  · have h1 := Prod.ext_iff.1 (hP (Φ.symm.injective h))
    exact Prod.ext (Subtype.ext (Φ.injective (congrArg Subtype.val h1.1 :))) h1.2
  · refine Subset.antisymm (range_subset_iff.2 fun p => ?_) fun y hy => ?_
    · show 0 ≤ H.height (Φ.symm (P (κ p.1, p.2)))
      rw [← hmem, Φ.apply_symm_apply]
      exact hPr.subset ⟨_, rfl⟩
    · obtain ⟨⟨x, t⟩, hx⟩ := hPr.superset ((hmem y).2 hy)
      obtain ⟨y', rfl⟩ := hκs x
      exact ⟨(y', t), (congrArg Φ.symm hx).trans (Φ.symm_apply_apply y)⟩
  · exact (congrArg Φ.symm (hP0 (κ y))).trans (Φ.symm_apply_apply y.1)
  · refine Subset.antisymm (range_subset_iff.2 fun p => ?_) fun y hy => ?_
    · exact (congrArg Subtype.val (hP1.subset ⟨κ p, rfl⟩)).trans hI
    · obtain ⟨x, hx⟩ := hP1.superset (show hA.inCircle (Φ y) = _ from
        Circle.ext ((hA.coe_inCircle_apply y).trans (hy.trans hI.symm)))
      obtain ⟨y', rfl⟩ := hκs x
      exact ⟨y', (congrArg Φ.symm hx).trans (Φ.symm_apply_apply y)⟩

end FurtherProofs.PropertyP

end
