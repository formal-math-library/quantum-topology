import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.Topology.HomotopyEquivPathConnected
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The homology of a punctured box

The product of a contractible space with a punctured open disc of the plane is homotopy equivalent
to the unit circle (`FoxMilnor.puncturedBoxHomotopyEquiv`); hence it is path connected, its first
integral homology is `ℤ` and its higher homology vanishes (`FoxMilnor.punctured_product_homology`).
-/

open CategoryTheory AlgebraicTopology Metric Set

namespace FoxMilnor

/-- The radial map from a punctured disc of the plane to the unit circle. -/
noncomputable def puncturedToSphere (r : ℝ) :
    C(↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}),
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) where
  toFun v := ⟨‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (v : EuclideanSpace ℝ (Fin 2)), by
    have hv : ‖(v : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 := norm_ne_zero_iff.2 v.2.2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]⟩
  continuous_toFun := by
    have hc : Continuous fun v : ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}) =>
        ‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (v : EuclideanSpace ℝ (Fin 2)) :=
      ((continuous_norm.comp continuous_subtype_val).inv₀
        fun v => norm_ne_zero_iff.2 v.2.2).smul continuous_subtype_val
    exact hc.subtype_mk _

/-- The circle of radius `r / 2` in the punctured disc of radius `r`. -/
noncomputable def sphereToPunctured {r : ℝ} (hr : 0 < r) :
    C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})) where
  toFun s := ⟨(r / 2) • (s : EuclideanSpace ℝ (Fin 2)), by
    have hs : ‖(s : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, hs, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · rw [mem_singleton_iff, ← norm_eq_zero, norm_smul, hs, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      positivity⟩
  continuous_toFun := by
    have hc : Continuous fun s : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (r / 2) • (s : EuclideanSpace ℝ (Fin 2)) := by fun_prop
    exact hc.subtype_mk _

/-- The direction of a point of the circle of radius `r / 2` is the point of the unit circle that it
comes from: `puncturedToSphere r` is a left inverse of `sphereToPunctured hr`. -/
theorem puncturedToSphere_sphereToPunctured {r : ℝ} (hr : 0 < r)
    (s : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    puncturedToSphere r (sphereToPunctured hr s) = s := by
  have hs : ‖(s : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
  refine Subtype.ext ?_
  change ‖(r / 2) • (s : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (r / 2) • (s : EuclideanSpace ℝ (Fin 2))
    = s
  rw [norm_smul, hs, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- The straight-line homotopy, along the rays, from the radial retraction of a punctured disc
onto its circle of half the radius to the identity. -/
noncomputable def puncturedHomotopy {r : ℝ} (hr : 0 < r) :
    ((sphereToPunctured hr).comp (puncturedToSphere r)).Homotopy
      (ContinuousMap.id ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})) where
  toFun p := ⟨(((1 - (p.1 : ℝ)) * (r / 2)) * ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖⁻¹ + (p.1 : ℝ)) •
      (p.2 : EuclideanSpace ℝ (Fin 2)), by
    obtain ⟨t, v⟩ := p
    have hv : 0 < ‖(v : EuclideanSpace ℝ (Fin 2))‖ := norm_pos_iff.2 v.2.2
    have hvr : ‖(v : EuclideanSpace ℝ (Fin 2))‖ < r := mem_ball_zero_iff.1 v.2.1
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hc : 0 ≤ (1 - (t : ℝ)) * (r / 2) * ‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ + (t : ℝ) := by
      have : 0 ≤ (1 - (t : ℝ)) * (r / 2) * ‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
      linarith
    have hn : ‖((1 - (t : ℝ)) * (r / 2) * ‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ + (t : ℝ)) •
        (v : EuclideanSpace ℝ (Fin 2))‖ =
        (1 - (t : ℝ)) * (r / 2) + (t : ℝ) * ‖(v : EuclideanSpace ℝ (Fin 2))‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      field_simp
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hn]
      nlinarith
    · rw [mem_singleton_iff, ← norm_eq_zero, hn]
      nlinarith⟩
  continuous_toFun := by
    have hv : Continuous fun p : unitInterval × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}) =>
        (p.2 : EuclideanSpace ℝ (Fin 2)) := continuous_subtype_val.comp continuous_snd
    have ht : Continuous fun p : unitInterval × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}) =>
        (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have hc : Continuous fun p : unitInterval × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}) =>
        ((1 - (p.1 : ℝ)) * (r / 2) * ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖⁻¹ + (p.1 : ℝ)) •
          (p.2 : EuclideanSpace ℝ (Fin 2)) :=
      ((((continuous_const.sub ht).mul continuous_const).mul
        (hv.norm.inv₀ fun p => norm_ne_zero_iff.2 p.2.2.2)).add ht).smul hv
    exact hc.subtype_mk _
  map_zero_left v := by
    refine Subtype.ext ?_
    change ((1 - ((0 : unitInterval) : ℝ)) * (r / 2) * ‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ +
      ((0 : unitInterval) : ℝ)) • (v : EuclideanSpace ℝ (Fin 2)) =
      (r / 2) • ‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (v : EuclideanSpace ℝ (Fin 2))
    rw [Set.Icc.coe_zero, sub_zero, one_mul, add_zero, mul_smul]
  map_one_left v := by
    refine Subtype.ext ?_
    change ((1 - ((1 : unitInterval) : ℝ)) * (r / 2) * ‖(v : EuclideanSpace ℝ (Fin 2))‖⁻¹ +
      ((1 : unitInterval) : ℝ)) • (v : EuclideanSpace ℝ (Fin 2)) = v
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_mul, zero_add, one_smul]

/-- A punctured open disc of the plane is homotopy equivalent to the unit circle. -/
noncomputable def puncturedHomotopyEquiv {r : ℝ} (hr : 0 < r) :
    ContinuousMap.HomotopyEquiv ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) where
  toFun := puncturedToSphere r
  invFun := sphereToPunctured hr
  left_inv := ⟨puncturedHomotopy hr⟩
  right_inv := by
    have : (puncturedToSphere r).comp (sphereToPunctured hr) = ContinuousMap.id _ :=
      ContinuousMap.ext (puncturedToSphere_sphereToPunctured hr)
    rw [this]

/-- The product of a contractible space with a punctured open disc of the plane is homotopy
equivalent to the unit circle. -/
noncomputable def puncturedBoxHomotopyEquiv (B : Type) [TopologicalSpace B] [ContractibleSpace B]
    {r : ℝ} (hr : 0 < r) :
    ContinuousMap.HomotopyEquiv (B × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}))
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (((ContractibleSpace.hequiv_unit B).some).prodCongr (puncturedHomotopyEquiv hr)).trans
    (Homeomorph.punitProd _).toHomotopyEquiv

/-- The product of a contractible space with a punctured open disc of the plane is path connected,
its first integral singular homology is infinite cyclic, and its integral singular homology
vanishes in degrees at least two. -/
theorem punctured_product_homology (B : Type) [TopologicalSpace B] [ContractibleSpace B] {r : ℝ}
    (hr : 0 < r) :
    PathConnectedSpace (B × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})) ∧
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (B × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0}))) ≃+ ℤ) ∧
    ∀ k : ℕ, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (B × ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) r \ {0})))) := by
  have e := puncturedBoxHomotopyEquiv B hr
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere hrank 0 zero_le_one)
  refine ⟨e.pathConnectedSpace, ?_, fun k hk => ?_⟩
  · obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℤ ℤ) (d := 1)
      one_ne_zero
    exact ⟨((singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) 1 e).trans
      f).toAddEquiv⟩
  · have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ ℤ) (k := k) (d := 1)
      (by omega) (by omega)
    exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) k e).toEquiv.subsingleton

end FoxMilnor
