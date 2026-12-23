/-
The radial shell of the unit ball as product coordinates.
-/
import Canon.Lemmas.FoamCategories.Ball.RadialCollar
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Manifold.OrientedBoundary

/-!
# The radial shell

The top of the radial shell of the unit ball is the positively oriented boundary sphere, so the
radial map is a product chart of the region outside the ball of half the radius.

## Main definitions

* `FoamCat.UnitBall.shell`: the radial coordinates on the shell `1/2 ≤ ‖x‖ ≤ 1`.

## Main results

* `FoamCat.UnitBall.isBoundary_retract_sphere`: the sphere is the oriented boundary of the ball.
* `FoamCat.UnitBall.shell_props`: the shell is a smooth product chart.
-/

open scoped Manifold ContDiff
open Set Metric Module Manifold

noncomputable section

namespace FoamCat.UnitBall

/-- The sphere, by the retraction, is the oriented boundary of the ball. -/
theorem isBoundary_retract_sphere :
    (sphereOrientation 3).IsBoundary
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        retract (p : EuclideanSpace ℝ (Fin 4))) orientation := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set j : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Pt := fun p =>
    retract (p : EuclideanSpace ℝ (Fin 4))
  have hjv : val ∘ j = (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) :=
    funext fun p => coe_retract (mem_sphere_zero_iff_norm.1 p.2).le
  have hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j :=
    contMDiffOn_retract.comp_contMDiff contMDiff_coe_sphere fun p =>
      sphere_subset_closedBall p.2
  have hinj : Function.Injective j := fun p q h =>
    Subtype.ext ((congrFun hjv p).symm.trans ((congrArg val h).trans (congrFun hjv q)))
  have hd : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v : TangentSpace (𝓡 3) p),
      dVal (j p) (mfderiv (𝓡 3) (𝓡∂ 4) j p v) =
        mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) p v := by
    intro p v
    have h := mfderiv_comp p ((contMDiff_val (j p)).mdifferentiableAt (by simp))
      ((hj p).mdifferentiableAt (by simp))
    rw [hjv] at h
    exact (DFunLike.congr_fun h v).symm
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp
  refine Orientation.IsBoundary.of_forall_exists_basis (hj.of_le (by simp))
    (hj.continuous.isClosedEmbedding hinj).isEmbedding ?_ h (fun p b hb => ?_)
    (fun h0 => absurd h0 (by simp))
  · ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact (isBoundaryPoint_iff _).2
        ((congrArg norm (congrFun hjv p)).trans (mem_sphere_zero_iff_norm.1 p.2))
    · intro hq
      exact ⟨⟨val q, mem_sphere_zero_iff_norm.2 ((isBoundaryPoint_iff q).1 hq)⟩,
        val_injective (congrFun hjv _)⟩
  set e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  set w : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
    Fin.cons (p : EuclideanSpace ℝ (Fin 4)) fun i : Fin 3 =>
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) p (b (σ i))
  have hpos : 0 < e.det w := (basis_orientation_eq_sphereOrientation_iff 3 p b).1 hb
  have hw := (e.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hpos.ne')
  let c := Basis.mk hw.1 hw.2.ge
  have hc : c.orientation = e.orientation :=
    ((e.orientation_eq_iff_det_pos c).2 (by rwa [Basis.coe_mk])).symm
  refine ⟨(c.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).map
    (valEquiv (j p)).symm, ?_, ?_, fun i => ?_⟩
  · rw [Basis.orientation_map, Basis.orientation_reindex, hc]
    rfl
  · have e0 : (c.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)).map
        (valEquiv (j p)).symm (Fin.cast h 0) = radial (j p) := by
      rw [Basis.map_apply, Basis.reindex_apply]
      refine congrArg (valEquiv (j p)).symm ?_
      rw [show (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm).symm (Fin.cast h 0) =
        0 from Fin.ext rfl]
      simp only [c, Basis.coe_mk, w, Fin.cons_zero]
      exact (congrFun hjv p).symm
    rw [e0]
    exact isOutwardPointing_radial
      ((congrArg norm (congrFun hjv p)).trans (mem_sphere_zero_iff_norm.1 p.2))
  · rw [Basis.map_apply, LinearEquiv.symm_apply_eq, Basis.reindex_apply,
      show (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm).symm (Fin.cast h i.succ) =
        (σ.symm i).succ from Fin.ext rfl]
    simp only [c, Basis.coe_mk, w, Fin.cons_succ, Equiv.apply_symm_apply]
    exact (hd p (b i)).symm

/-- Radial coordinates on the shell between the radii `1/2` and `1`. -/
def shell : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Pt :=
  radialCollar (1 / 2) (1 / 2)

/-- The radius stays in `(0, 1]` on the unit interval. -/
theorem shell_radius {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 / 2 + 1 / 2 * t ∧ 1 / 2 + 1 / 2 * t ≤ (1 : ℝ) := by
  constructor <;> linarith [ht.1, ht.2]

/-- The shell is a smooth product chart of the region outside the ball of half the radius, its
top the boundary sphere and its bottom the inner sphere. -/
theorem shell_props :
    ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ shell (univ ×ˢ Icc 0 1) ∧
      InjOn shell (univ ×ˢ Icc 0 1) ∧
      (∀ q ∈ (univ ×ˢ Icc 0 1 : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)),
        Function.Bijective
          (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) shell (univ ×ˢ Icc 0 1) q)) ∧
      shell '' (univ ×ˢ Icc 0 1) = (half '' (𝓡∂ 4).interior Pt)ᶜ ∧
      (sphereOrientation 3).IsBoundary (fun p => shell (p, 1)) orientation ∧
      shell '' (univ ×ˢ {0}) = half '' (𝓡∂ 4).boundary Pt := by
  have hJ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 / 2 + 1 / 2 * t ∧ 1 / 2 + 1 / 2 * t ≤ (1 : ℝ) :=
    fun _ ht => shell_radius ht
  refine ⟨contMDiffOn_radialCollar hJ, injOn_radialCollar (by norm_num) hJ, fun q hq =>
    bijective_mfderivWithin_radialCollar (by norm_num) hJ
      (uniqueDiffOn_Icc zero_lt_one) hq, ?_, ?_, ?_⟩
  · rw [shell, image_radialCollar hJ, image_half_interior]
    ext q
    simp only [mem_compl_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨t, ht, e⟩
      linarith
    · intro hq
      have := norm_val_le q
      exact ⟨2 * ‖val q‖ - 1, ⟨by linarith [not_lt.1 hq], by linarith⟩, by ring⟩
  · rw [show (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => shell (p, 1)) =
      fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        retract (p : EuclideanSpace ℝ (Fin 4)) from funext fun p => congrArg retract (by
        show (1 / 2 + 1 / 2 * (1 : ℝ)) • (p : EuclideanSpace ℝ (Fin 4)) = _
        norm_num)]
    exact isBoundary_retract_sphere
  · rw [shell, image_radialCollar (J := {0}) (fun t ht => by
      rw [mem_singleton_iff] at ht; subst ht; norm_num), image_half_boundary]
    ext q
    simp

end FoamCat.UnitBall

end
