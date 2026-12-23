import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Basic
import Canon.Lemmas.SingularCohomology.SphereClass
import Canon.Lemmas.TopManifold.FlatModels

/-!
# Cohomology of the model tubes

The tube about a loop is a circle up to homotopy, the tube about a sphere is the sphere, and the
part of the tube about a loop at distance more than `R` from it is the product of the sphere and
the circle.  So the classes of this part have degree one from the angle and degree two from the
direction.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.bijective_map_loopZero`,
  `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.bijective_map_fst_belt`: the two tubes.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.bijective_map_farAngle`,
  `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.bijective_map_farDirection`,
  `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.surjective_map_farAngle_zero`,
  `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.surjective_map_farDirection_zero`: the part
  away from the loop.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.exists_smul_eq_sphere`: the classes of
  degree two of the sphere are the multiples of any one which is not zero. -/

open Set Function Metric AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

/-- The circle carries a sphere class of degree one. -/
theorem exists_isSphereClass_circle :
    ∃ (x : singularCohomologyB ℚ Circle ℚ 1) (e : Circle), IsSphereClass ℚ 1 x e := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℚ 1
  obtain ⟨x', hx'⟩ :=
    hx.exists_of_homotopyEquiv (Homeomorph.toHomotopyEquiv (Circle.homeomorphEuclideanSphere.symm))
  exact ⟨x', _, hx'⟩

/-- The circle has no cohomology above degree one. -/
theorem subsingleton_cohomology_circle {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton (singularCohomologyB ℚ Circle ℚ k) := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_circle
  exact hx.subsingleton (by omega) (by omega)

/-- The classes of degree two of the sphere are the multiples of any one which is not zero. -/
theorem exists_smul_eq_sphere
    {c : singularCohomologyB ℚ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℚ 2} (hc : c ≠ 0)
    (c' : singularCohomologyB ℚ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℚ 2) :
    ∃ r : ℚ, r • c = c' := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℚ 2
  have := subsingleton_singularCohomology_of_subsingleton ℚ PUnit.{1} ℚ (n := 0 + 2) two_ne_zero
  let s : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      PUnit.{1} × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _)
  let L : singularCohomologyB ℚ PUnit.{1} ℚ 0 →ₗ[ℚ]
      singularCohomologyB ℚ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℚ 2 :=
    singularCohomologyB.map ℚ ℚ (0 + 2) s ∘ₗ
      (cupProductB (LinearMap.mul ℚ ℚ)).flip (singularCohomologyB.map ℚ ℚ 2 (prodProjSnd _ _) x) ∘ₗ
        singularCohomologyB.map ℚ ℚ 0 (prodProjFst _ _)
  have hL : ∀ γ, ∃ β, L β = γ := fun γ => by
    obtain ⟨a, b, hab⟩ := hx.exists_eq PUnit.{1} 0
      (singularCohomologyB.map ℚ ℚ 2 (prodProjSnd _ _) γ)
    refine ⟨b, ?_⟩
    rw [Subsingleton.elim a 0, map_zero] at hab
    simp only [L, LinearMap.comp_apply]
    rw [show (cupProductB (LinearMap.mul ℚ ℚ)).flip _ _ = _ from (zero_add _).symm.trans hab,
      singularCohomologyB.map_map]
    exact LinearMap.congr_fun (singularCohomologyB.map_id ℚ ℚ 2) γ
  let E := singularCohomologyZeroEquivOfPathConnected ℚ PUnit.{1} ℚ
  have hr : ∀ γ, ∃ r : ℚ, γ = r • L (E.symm 1) := fun γ => by
    obtain ⟨β, rfl⟩ := hL γ
    refine ⟨E β, ?_⟩
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  obtain ⟨r, rfl⟩ := hr c
  obtain ⟨r', rfl⟩ := hr c'
  have hr0 : r ≠ 0 := fun h => hc (by rw [h, zero_smul])
  exact ⟨r' / r, by rw [smul_smul, div_mul_cancel₀ _ hr0]⟩

/-- The circle as the middle of the tube. -/
def loopZero : C(Circle, LoopModel) := ⟨fun θ => (0, θ), Continuous.prodMk_right 0⟩

/-- **The tube about a loop is a circle up to homotopy.** -/
theorem bijective_map_loopZero (k : ℕ) :
    Bijective (singularCohomologyB.map ℚ ℚ k loopZero) := by
  let H : ContinuousMap.Homotopy (loopZero.comp (ContinuousMap.snd : C(LoopModel, Circle)))
      (ContinuousMap.id LoopModel) :=
    { toFun := fun q => ((q.1 : ℝ) • q.2.1, q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => Prod.ext (zero_smul ℝ p.1) rfl
      map_one_left := fun p => Prod.ext (one_smul ℝ p.1) rfl }
  exact singularCohomologyB.bijective_map_of_homotopyEquiv
    (⟨loopZero, ContinuousMap.snd, ContinuousMap.Homotopic.refl _, ⟨H⟩⟩ :
      ContinuousMap.HomotopyEquiv Circle LoopModel) _ rfl k

/-- **The tube about a sphere is the sphere up to homotopy.** -/
theorem bijective_map_fst_belt (k : ℕ) :
    Bijective (singularCohomologyB.map ℚ ℚ k (ContinuousMap.fst :
      C(BeltModel, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, BeltModel) :=
    ⟨fun u => (u, 0), Continuous.prodMk_left 0⟩
  let H : ContinuousMap.Homotopy (g.comp ContinuousMap.fst) (ContinuousMap.id BeltModel) :=
    { toFun := fun q => (q.2.1, (q.1 : ℝ) • q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun p => Prod.ext rfl (zero_smul ℝ p.2)
      map_one_left := fun p => Prod.ext rfl (one_smul ℝ p.2) }
  exact singularCohomologyB.bijective_map_of_homotopyEquiv
    (⟨ContinuousMap.fst, g, ⟨H⟩, ContinuousMap.Homotopic.refl _⟩ :
      ContinuousMap.HomotopyEquiv BeltModel (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) _ rfl k

/-- The part of the tube at distance more than `R` from the loop. -/
def farModel (R : ℝ) : Set LoopModel := {p | R < ‖p.1‖}

/-- The angle on the part of the tube away from the loop. -/
def farAngle (R : ℝ) : C(farModel R, Circle) :=
  ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩

variable {R : ℝ}

/-- Away from the loop the normal coordinate does not vanish. -/
theorem fst_ne_zero_of_mem_farModel (hR : 0 ≤ R) {p : LoopModel} (hp : p ∈ farModel R) :
    p.1 ≠ 0 :=
  norm_pos_iff.1 (hR.trans_lt hp)

/-- The direction on the part of the tube away from the loop. -/
def farDirection (hR : 0 ≤ R) : C(farModel R, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun p => ⟨‖p.1.1‖⁻¹ • p.1.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (fst_ne_zero_of_mem_farModel hR p.2))]⟩, by
    refine Continuous.subtype_mk (Continuous.smul (f := fun p : farModel R => ‖p.1.1‖⁻¹)
      (g := fun p : farModel R => p.1.1) ?_ (by fun_prop)) _
    exact (by fun_prop : Continuous fun p : farModel R => ‖p.1.1‖).inv₀ fun p =>
      norm_ne_zero_iff.2 (fst_ne_zero_of_mem_farModel hR p.2)⟩

/-- A copy of the product of the sphere and the circle away from the loop. -/
def farSection (hR : 0 ≤ R) :
    C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle, farModel R) :=
  ⟨fun q => ⟨((R + 1) • (q.1 : EuclideanSpace ℝ (Fin 3)), q.2), by
      show R < ‖(R + 1) • (q.1 : EuclideanSpace ℝ (Fin 3))‖
      rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith⟩, by fun_prop⟩

/-- The direction of the copy is the given one. -/
theorem farDirection_farSection (hR : 0 ≤ R)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    farDirection hR (farSection hR q) = q.1 := by
  refine Subtype.ext ?_
  show ‖(R + 1) • (q.1 : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (R + 1) • (q.1 : EuclideanSpace ℝ (Fin 3)) =
    q.1
  rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_of_nonneg (by linarith),
    smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

/-- The copy of the product is the whole part up to homotopy. -/
theorem homotopic_farSection_comp (hR : 0 ≤ R) :
    ((farSection hR).comp ((farDirection hR).prodMk (farAngle R))).Homotopic
      (ContinuousMap.id _) := by
  have hc : ∀ q : unitInterval × farModel R,
      R < ‖((1 - (q.1 : ℝ)) * (R + 1) * ‖q.2.1.1‖⁻¹ + (q.1 : ℝ)) • q.2.1.1‖ := fun q => by
    have hp : 0 < ‖q.2.1.1‖ := hR.trans_lt q.2.2
    have ht := q.1.2
    rw [norm_smul, Real.norm_of_nonneg (by
      have : 0 ≤ (1 - (q.1 : ℝ)) * (R + 1) * ‖q.2.1.1‖⁻¹ :=
        mul_nonneg (mul_nonneg (by linarith [ht.2]) (by linarith)) (inv_nonneg.2 hp.le)
      linarith [ht.1]), add_mul, mul_assoc _ _⁻¹, inv_mul_cancel₀ hp.ne', mul_one]
    rcases ht.1.lt_or_eq with h0 | h0
    · nlinarith [mul_lt_mul_of_pos_left (q.2.2 : R < ‖q.2.1.1‖) h0, ht.2]
    · rw [← h0]
      linarith
  refine ⟨{ toFun := fun q => ⟨(((1 - (q.1 : ℝ)) * (R + 1) * ‖q.2.1.1‖⁻¹ + (q.1 : ℝ)) • q.2.1.1,
              q.2.1.2), hc q⟩
            continuous_toFun := ?_
            map_zero_left := fun p => Subtype.ext (Prod.ext ?_ rfl)
            map_one_left := fun p => Subtype.ext (Prod.ext ?_ rfl) }⟩
  · refine Continuous.subtype_mk (Continuous.prodMk (Continuous.smul (Continuous.add
      (Continuous.mul (by fun_prop) ((by fun_prop : Continuous fun q : unitInterval × farModel R =>
        ‖q.2.1.1‖).inv₀ fun q => (hR.trans_lt q.2.2).ne')) (by fun_prop)) (by fun_prop))
      (by fun_prop)) _
  · show ((1 - (0 : ℝ)) * (R + 1) * ‖p.1.1‖⁻¹ + 0) • p.1.1 = (R + 1) • ‖p.1.1‖⁻¹ • p.1.1
    rw [sub_zero, one_mul, add_zero, smul_smul]
  · show ((1 - (1 : ℝ)) * (R + 1) * ‖p.1.1‖⁻¹ + 1) • p.1.1 = p.1.1
    rw [sub_self, zero_mul, zero_mul, zero_add, one_smul]

/-- The part away from the loop is the product of the sphere and the circle up to homotopy. -/
def farEquiv (hR : 0 ≤ R) :
    ContinuousMap.HomotopyEquiv (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) (farModel R)
    where
  toFun := farSection hR
  invFun := (farDirection hR).prodMk (farAngle R)
  left_inv := by
    rw [show ((farDirection hR).prodMk (farAngle R)).comp (farSection hR) = ContinuousMap.id _ from
      ContinuousMap.ext fun q => Prod.ext (farDirection_farSection hR q) rfl]
  right_inv := homotopic_farSection_comp hR

/-- A point of the sphere of directions. -/
def directionPoint : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The product of the sphere and the circle is path connected. -/
theorem pathConnectedSpace_sphere_circle :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ PathConnectedSpace Circle :=
  ⟨isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one),
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous⟩

/-- **In degree one the classes away from the loop are those of the angle.** -/
theorem bijective_map_farAngle (hR : 0 ≤ R) :
    Bijective (singularCohomologyB.map ℚ ℚ 1 (farAngle R)) := by
  obtain ⟨_, _⟩ := pathConnectedSpace_sphere_circle
  have := subsingleton_singularCohomology_one_sphere ℚ ℚ (le_refl 2)
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun γ => ?_⟩
  · have h := congrArg (singularCohomologyB.map ℚ ℚ 1
      ((farSection hR).comp ⟨fun θ => (directionPoint, θ), Continuous.prodMk_right _⟩)) hc
    rw [singularCohomologyB.map_map, map_zero] at h
    exact (LinearMap.congr_fun (singularCohomologyB.map_id ℚ ℚ 1) c).symm.trans h
  · obtain ⟨⟨a, b⟩, hab⟩ := (singularCohomologyOneProdMap_bijective ℚ ℚ).2
      (singularCohomologyB.map ℚ ℚ 1 (farEquiv hR).toFun γ)
    refine ⟨b, (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1 (farEquiv hR)).injective ?_⟩
    rw [singularCohomologyB.equivOfHomotopyEquiv_apply,
      singularCohomologyB.equivOfHomotopyEquiv_apply, ← hab, singularCohomologyB.map_map,
      singularCohomologyOneProdMap, LinearMap.coprod_apply, Subsingleton.elim a 0, map_zero,
      zero_add]
    rfl

/-- In degree zero every class away from the loop comes from the angle. -/
theorem surjective_map_farAngle_zero (hR : 0 ≤ R) :
    Surjective (singularCohomologyB.map ℚ ℚ 0 (farAngle R)) := fun γ => by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℚ 2
  let E : C(Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := ContinuousMap.prodSwap
  obtain ⟨c, hc⟩ := hx.low Circle 0 two_pos
    (singularCohomologyB.map ℚ ℚ 0 E (singularCohomologyB.map ℚ ℚ 0 (farEquiv hR).toFun γ))
  refine ⟨c, (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 0
    ((Homeomorph.prodComm _ _).toHomotopyEquiv.trans (farEquiv hR))).injective ?_⟩
  rw [singularCohomologyB.equivOfHomotopyEquiv_apply,
    singularCohomologyB.equivOfHomotopyEquiv_apply, singularCohomologyB.map_map]
  refine hc.trans ?_
  rw [singularCohomologyB.map_map]
  rfl

/-- In degree zero every class away from the loop comes from the direction. -/
theorem surjective_map_farDirection_zero (hR : 0 ≤ R) :
    Surjective (singularCohomologyB.map ℚ ℚ 0 (farDirection hR)) := fun γ => by
  obtain ⟨x, e', hx⟩ := exists_isSphereClass_circle
  obtain ⟨c, hc⟩ := hx.low (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 one_pos
    (singularCohomologyB.map ℚ ℚ 0 (farEquiv hR).toFun γ)
  refine ⟨c, (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 0 (farEquiv hR)).injective ?_⟩
  rw [singularCohomologyB.equivOfHomotopyEquiv_apply,
    singularCohomologyB.equivOfHomotopyEquiv_apply, singularCohomologyB.map_map, ← hc]
  congr 2
  exact ContinuousMap.ext (farDirection_farSection hR)

/-- **In degree two the classes away from the loop are those of the direction.** -/
theorem bijective_map_farDirection (hR : 0 ≤ R) :
    Bijective (singularCohomologyB.map ℚ ℚ 2 (farDirection hR)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun γ => ?_⟩
  · have h := congrArg (singularCohomologyB.map ℚ ℚ 2
      ((farSection hR).comp ⟨fun u => (u, (1 : Circle)), Continuous.prodMk_left _⟩)) hc
    rw [singularCohomologyB.map_map, map_zero] at h
    refine ((LinearMap.congr_fun (singularCohomologyB.map_id ℚ ℚ 2) c).symm.trans ?_).trans h
    congr 2
    exact ContinuousMap.ext fun u => (farDirection_farSection hR (u, (1 : Circle))).symm
  · obtain ⟨x, e', hx⟩ := exists_isSphereClass_circle
    have := subsingleton_singularCohomology_one_sphere ℚ ℚ (le_refl 2)
    obtain ⟨a, b, hab⟩ := hx.exists_eq (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1
      (singularCohomologyB.map ℚ ℚ 2 (farEquiv hR).toFun γ)
    refine ⟨a, (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 2 (farEquiv hR)).injective ?_⟩
    rw [singularCohomologyB.equivOfHomotopyEquiv_apply,
      singularCohomologyB.equivOfHomotopyEquiv_apply, singularCohomologyB.map_map, ← hab,
      Subsingleton.elim b 0, map_zero, LinearMap.map_zero₂, add_zero]
    congr 2
    exact ContinuousMap.ext (farDirection_farSection hR)

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
