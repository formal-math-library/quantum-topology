/-
A closure of the unknot that is a product with the circle.
-/
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.UnknotRotation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.AngleClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.DoubleProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.GenusZero
import Canon.Sutured.KnotClosure.Models.TurnedClosure

/-!
# A closure of the unknot that is a product

The rotation of the three-sphere about the unknot turns the tubes of the unknot, so it extends over
the closure of the exterior by an annulus.  There it turns the angle of the unknot, whose fibre is a
torus.  So the closure is the product of a torus with the circle.

## Main results

* `InstantonKnot.exists_isProduct_of_rotation`: a map to the circle that turns with a rotation.
* `InstantonKnot.exists_product_closure`: a knot of genus zero has a closure that is the product of
  a torus with the circle.
-/

open scoped Manifold ContDiff
open Set Filter Topology
open GaugeAnalysis GaugeAnalysis.KnotClosure

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

section Rotation

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {E : N → ℂ} {act : Circle → N → N}

/-- **A map to the circle that turns with a rotation is the projection of a product.** -/
theorem exists_isProduct_of_rotation
    (hact : ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ fun p : Circle × N => act p.1 p.2)
    (h1 : ∀ x, act 1 x = x) (hmul : ∀ b c x, act (b * c) x = act b (act c x)) (hE : IsCircleMap E)
    (hturn : ∀ c x, E (act c x) = c * E x)
    (hr : ∀ x, E x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) (hc : IsConnected {x | E x = 1}) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S), IsProduct S E := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, -⟩ := exists_isCollar hE.contMDiff hE.norm_eq_one hr hc
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hJ1 (s : S) : E (J (s, 0)) = 1 := by simp [hJ.apply_eq s 0 h0]
  have hsweep := isLocalDiffeomorph_sweep (n := 2) (Θ := fun t => act (Circle.exp t)) (E := E)
    (j := fun s => J (s, 0)) (hact.comp ((contMDiff_circleExp.comp contMDiff_fst).prodMk
      contMDiff_snd)) (fun x => by rw [Circle.exp_zero, h1]) (fun s t x => by
      rw [Circle.exp_add, hmul]) hE.contMDiff (fun t x => by rw [hturn, Circle.coe_exp])
    (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)) (injective_mfderiv_fibre hJ) hJ1
  let δ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ Real.two_pi_pos.ne')
  have hδ (t : ℝ) : δ t = t * (2 * Real.pi) := rfl
  have hEf (s : S) (t : ℝ) : E (act (Circle.exp (δ t)) (J (s, 0))) = Circle.exp (δ t) := by
    rw [hturn, hJ1, mul_one]
  refine ⟨S, _, _, ‹_›, fun p => act (Circle.exp (δ p.2)) (J (p.1, 0)), fun p => ?_, fun p t => ?_,
    ⟨mapsTo_univ _ _, ?_, fun y _ => ?_⟩, fun s t => ?_⟩
  · exact (((Diffeomorph.refl (𝓡 2) S ∞).prodCongr δ.toDiffeomorph).isLocalDiffeomorph p).comp
      (hg := hsweep _)
  · simp only [hδ, add_mul, one_mul, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · rintro ⟨s, t⟩ ⟨-, ht⟩ ⟨s', t'⟩ ⟨-, ht'⟩ h
    have hmem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : δ t ∈ Ico 0 (2 * Real.pi) :=
      ⟨mul_nonneg ht.1 Real.two_pi_pos.le, mul_lt_of_lt_one_left Real.two_pi_pos ht.2⟩
    have h2 := congrArg E h
    rw [hEf, hEf, Circle.coe_inj] at h2
    obtain rfl := δ.injective (Circle.exp_injOn_Ico (by simp) (hmem ht) (hmem ht') h2)
    have h3 := congrArg (act (Circle.exp (δ t))⁻¹) h
    rw [← hmul, ← hmul, inv_mul_cancel, h1, h1] at h3
    exact Prod.ext (Prod.ext_iff.1 (hJ.injOn ⟨mem_univ _, h0⟩ ⟨mem_univ _, h0⟩ h3)).1 rfl
  · obtain ⟨t, ht, hty⟩ := exists_mem_Ico_eq (z := Complex.I * E y) (by
      rw [norm_mul, Complex.norm_I, one_mul, hE.norm_eq_one])
    have h2 : E y = Circle.exp (δ t) := by
      rw [mul_left_cancel₀ Complex.I_ne_zero hty, Circle.coe_exp, hδ, mul_comm t]
    have h3 : E (act (Circle.exp (δ t))⁻¹ y) = 1 := by
      rw [hturn, h2, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    obtain ⟨s, hs⟩ := hJ.exists_eq _ (by rw [h3, Complex.arg_one, abs_zero]; exact hJ.pos)
    rw [h3, Complex.arg_one] at hs
    exact ⟨(s, t), ⟨mem_univ _, ht⟩, (congrArg (act _) hs).trans (by
      rw [← hmul, mul_inv_cancel, h1])⟩
  · rw [hEf, Circle.coe_exp, hδ]
    push_cast
    ring_nf

end Rotation

section Unknot

open Knot.SphereTube SeibergWitten.TorsionSide.Unknot

/-- The angle about the unknot. -/
private def unknotAngle (x : S3) : ℂ :=
  wCoord (x : EuclideanSpace ℝ (Fin 4)) / (‖wCoord (x : EuclideanSpace ℝ (Fin 4))‖ : ℂ)

private theorem unknotAngle_turnSphere (c : Circle) (x : S3) :
    unknotAngle (turnSphere c x) = c * unknotAngle x := by
  rw [unknotAngle, wCoord_turnSphere, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  rfl

private theorem unknotAngle_narrowTube (j : Fin 1) (t : ℝ) (w : ℂ) :
    unknotAngle (narrowTube j (t, w)) = w / (‖w‖ : ℂ) := by
  have h (r : ℝ) (hr : 0 < r) (z : ℂ) : (r * z : ℂ) / (‖(r * z : ℂ)‖ : ℂ) = z / (‖z‖ : ℂ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  rw [unknotAngle, narrowTube_apply, wCoord_tubeMap, h _ (by positivity), Knot.radialShrink,
    Complex.real_smul, h _ (inv_pos.2 (Real.sqrt_pos.2 (by
      have := Complex.normSq_nonneg w
      positivity)))]

private theorem contMDiffAt_unknotAngle {x : S3} (hx : x ∉ Knot.unknot.toSphere.carrier) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ unknotAngle x ∧ ‖unknotAngle x‖ = 1 := by
  have h0 : wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := (mem_carrier_unknot_iff x).not.1 hx
  refine ⟨?_, ?_⟩
  · have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => z * (‖z‖ : ℂ)⁻¹)
        (wCoord (x : EuclideanSpace ℝ (Fin 4))) :=
      contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_norm ℝ h0)).inv
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)))
    exact h2.contMDiffAt.comp x (contMDiff_wCoord x)
  · rw [unknotAngle, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]

/-- The closed fibre of the angle about the unknot is a disc. -/
private theorem isOfType_unknotAngle :
    Surface.IsOfType ↥(Knot.unknot.toSphere.carrier ∪ {x | unknotAngle x = 1}) 0 1 0 := by
  have h : Knot.unknot.toSphere.carrier ∪ {x | unknotAngle x = 1} = Knot.OpenBook.page 1 := by
    ext x
    have hw : Knot.OpenBook.z₂ x = wCoord (x : EuclideanSpace ℝ (Fin 4)) :=
      (Complex.mk_eq_add_mul_I _ _).symm
    rw [mem_union, mem_carrier_unknot_iff]
    show _ ∨ _ / _ = _ ↔ ∃ r : ℝ, 0 ≤ r ∧ Knot.OpenBook.z₂ x = r • ((1 : Circle) : ℂ)
    rw [hw]
    generalize wCoord (x : EuclideanSpace ℝ (Fin 4)) = w
    constructor
    · rintro (rfl | h)
      · exact ⟨0, le_rfl, by simp⟩
      · have h0 : (‖w‖ : ℂ) ≠ 0 := fun h0 => by simp [h0] at h
        exact ⟨‖w‖, norm_nonneg w, by simpa using (div_eq_one_iff_eq h0).1 h⟩
    · rintro ⟨r, hr, rfl⟩
      rcases hr.eq_or_lt with rfl | hr
      · simp
      · right
        simp [Real.norm_of_nonneg hr.le, hr.ne']
  rw [h]
  exact Knot.OpenBook.isOfType_page 1

/-- A knot of genus zero has a closure that is the product of a torus with the circle. -/
theorem exists_product_closure
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.genus K = 0) :
    ∃ (G : Sutured.KnotClosure K) (w : Set G.Y) (θ : G.Y → ℂ) (S : Type) (_ : TopologicalSpace S)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S),
      G.closure.genus = 1 ∧ Disjoint w (range G.closure.inclM) ∧ IsOddSurface w G.closure.dual 1 ∧
      IsOddSurface w θ 1 ∧ IsProduct S θ := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ :=
    (isotopicB_unknot_of_genus_eq_zero K hK).symm.exists_diffeomorph_family_sphere
  obtain rfl : Knot.unknot.toSphere.mapDiffeo (ψ 1) = K := Knot.Link.ext hψ1
  have hθ (x) (hx : x ∉ Knot.unknot.toSphere.carrier) := contMDiffAt_unknotAngle hx
  have hθ' (x) (hx : x ∉ Knot.unknot.toSphere.carrier) := (hθ x hx).imp_right fun h =>
    And.intro h (Supplements.mfderiv_angle_ne_zero contMDiff_turnSphere turnSphere_one hθ
      unknotAngle_turnSphere hx)
  have hT := fun j t w (_ : w ≠ 0) => unknotAngle_narrowTube j t w
  have ho := preservesOrientation_narrowTube
  have h := isSeifertMap_collapse hθ' hT ho ⟨0, isOfType_unknotAngle⟩
  have hE := isOddSurface_cappedFun_id hθ' hT ho (preserves_seifertClosure h) isOfType_unknotAngle
  obtain ⟨act, h1, h2, h3, h4, -⟩ := Supplements.exists_rotation_angle (T := narrowTube)
    contMDiff_turnSphere turnSphere_one turnSphere_mul
    (fun c t w => turnSphere_narrowTube c 0 t w) unknotAngle_turnSphere hT
  obtain ⟨S, _, _, _, hS⟩ := exists_isProduct_of_rotation h1 h2 h3 hE.toIsCircleMap h4
    hE.mfderiv_ne_zero (isConnected_iff_connectedSpace.2 hE.isOfType.connectedSpace)
  exact ⟨mapClosure (seifertClosure h)
    ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1), _, _, S, _, _, ‹_›,
    genus_seifertClosure h, disjoint_middleCircle_inclM _ .id,
    isOddSurface_dual ho (preserves_seifertClosure h) .id, hE, hS⟩

end Unknot

end FurtherProofs.InstantonKnot

end
