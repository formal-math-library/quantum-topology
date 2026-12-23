/-
An identification of the inner ball that is moved inside the sphere only.
-/
import Canon.Lemmas.FoamCategories.Ball.RadialCobordism
import Canon.Lemmas.FoamCategories.Ball.TurnedShell
import Canon.Lemmas.KhovanovStudies.Ball.MovedBall
import Canon.Lemmas.Manifold.Orientation.SphereFrame

/-!
# Standard forms see the inside of the inner ball

The radial cylinder over a link is in standard form for the radial identifications.  Turned by a
diffeomorphism of the ball that is the identity near the sphere, the identification of the inner
ball is still a parametrisation and still agrees with the radial one on the sphere, the surface
reads the same in coordinates, and the morphism is in standard form for no cobordism.

## Main result

* `KhovanovStudies.Ball.exists_moved_inside_not_isStandard`: that identification.
-/

open scoped Manifold ContDiff
open Set Function Metric Manifold FoamCat FoamCat.UnitBall

noncomputable section

namespace KhovanovStudies.Ball

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- A parametrisation of the unit ball with a link that differs from the radial one only inside
the sphere: the halved ball is compared with it at every point, so it gives no standard form. -/
theorem exists_moved_inside_not_isStandard :
    ∃ φ : EuclideanSpace ℝ (Fin 4) → (BallLink.unitBall K).space,
      IsBallParametrization (BallLink.unitBall K).orientation φ ∧
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (BallCobordism.radial K).embedding (φ x) = retract ((1 / 2 : ℝ) • x)) ∧
      (BallCobordism.radial K).IsCobordismInCoordinates
        (fun q => retract (((1 + q.2) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4))))
        Knot.stereoInv (Knot.LinkCobordism.cylinder K) ∧
      ∀ S : Knot.LinkCobordism K K, ¬ (BallCobordism.radial K).IsStandard φ retract S := by
  set a : ℝ → ℝ := fun u => Real.smoothTransition (4 * (3 / 4 - u)) with ha
  have has : ContDiff ℝ ∞ a :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hself : ∀ x : Pt, a (‖val x‖ ^ 2) = 0 → BareShell.angleTurn a x = x := fun x h =>
    val_injective (by
      rw [show val (BareShell.angleTurn a x) = _ from BareShell.coe_angleTurn a x, h]
      ext i
      fin_cases i <;> simp [BareShell.turn])
  have hzero : ∀ x : Pt, 3 / 4 < ‖val x‖ ^ 2 → a (‖val x‖ ^ 2) = 0 := fun x hx => by
    rw [ha]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  let P : Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt := BareShell.angleTurnDiffeo a has
  have hP : orientation.Preserves orientation P :=
    preserves_of_fixed_near_boundary (Y := BallLink.unitBall K)
      (U := {x : Pt | 3 / 4 < ‖val x‖ ^ 2})
      (isOpen_lt continuous_const (contMDiff_val.continuous.norm.pow 2))
      (fun x hx => by
        show (3 / 4 : ℝ) < _
        rw [(isBoundaryPoint_iff x).1 hx]
        norm_num) P fun x hx => hself x (hzero x hx)
  have hφ : IsBallParametrization (BallLink.unitBall K).orientation fun x => P (retract x) := by
    refine ⟨P.contMDiff.comp_contMDiffOn contMDiffOn_retract,
      P.injective.comp_injOn injOn_retract, ?_, fun x hx => ?_⟩
    · show (P ∘ retract) '' closedBall 0 1 = univ
      rw [image_comp, image_retract, image_univ]
      exact EquivLike.range_eq_univ P
    · obtain ⟨b, hb, hbo⟩ := exists_positive_basis (mem_closedBall_zero_iff.1 hx)
      obtain ⟨c, hco, hc⟩ := Manifold.Orientation.PreservesAt.exists_basis (hP _) rfl b hbo
      refine ⟨c, fun i => ?_, hco⟩
      refine (hc (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i)).symm.trans ?_
      rw [hb i]
      exact (DFunLike.congr_fun (mfderiv_comp_mfderivWithin x
        ((P.contMDiff _).mdifferentiableAt (by simp))
        ((contMDiffOn_retract x hx).mdifferentiableWithinAt (by simp))
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_convex
          (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (by simp [interior_closedBall]) x hx)))
        (EuclideanSpace.single i (1 : ℝ))).symm
  have hfix : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, P (retract x) = retract x :=
    fun x hx => hself _ (hzero _ (by
      rw [show val (retract x) = x from coe_retract (mem_sphere_zero_iff_norm.1 hx).le,
        mem_sphere_zero_iff_norm.1 hx]
      norm_num))
  obtain ⟨-, -, hhalf, hcoord⟩ := BallCobordism.isStandard_radial K
  refine ⟨fun x => P (retract x), hφ, fun x hx => ?_, hcoord, fun S hS => ?_⟩
  · show (BallCobordism.radial K).embedding (P (retract x)) = _
    rw [hfix x hx]
    exact hhalf x (sphere_subset_closedBall hx)
  · set e : EuclideanSpace ℝ (Fin 4) := (1 / 4 : ℝ) • EuclideanSpace.single 0 1 with he
    have hn : ‖e‖ = 1 / 4 := by rw [he, norm_smul]; norm_num
    have hmem : e ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      mem_closedBall_zero_iff.2 (by rw [hn]; norm_num)
    have h := (BallCobordism.radial K).injective_embedding'
      ((hS.2.2.1 e hmem).trans (hhalf e hmem).symm)
    have h3 := congrArg (fun y : Pt => val y 3) h
    simp only at h3
    rw [show val (P (retract e)) = _ from BareShell.coe_angleTurn a (retract e),
      show val (retract e) = e from coe_retract (by rw [hn]; norm_num), hn,
      show a ((1 / 4 : ℝ) ^ 2) = 1 by
        rw [ha]; exact Real.smoothTransition.one_of_one_le (by norm_num)] at h3
    simp [BareShell.turn, he] at h3
    exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne' h3

end KhovanovStudies.Ball

end
