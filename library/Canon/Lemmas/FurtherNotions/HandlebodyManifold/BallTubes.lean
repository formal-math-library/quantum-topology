/-
The 2-handlebody of a framed link arises from the ball by attaching 2-handles along half tubes.
-/
import Canon.Lemmas.FoamCategories.Ball.UnitBallManifold
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BallHandles
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Corners
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfTubes

/-!
# Half tubes in the ball

The tubes of a framed link in the 3-sphere extend to half tubes in the closed ball of dimension
four, and 2-handles attached along them give the 2-handlebody of the framed link.

## Main definitions

* `FurtherNotions.RelativeHandlebody.ballFace`: the sphere as the boundary of the ball.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_halfTubes_retract`: the half tubes.
* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.isTwoHandlebody`: the ball with 2-handles is
  the 2-handlebody.
-/

open Set Function Filter Metric Topology Module FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {n : ℕ}

/-- The tubes of a link are tubes `S¹ × ℂ`. -/
theorem isLocalDiffeomorph_tube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M n}
    (S : Knot.Tube K) (i : Fin n) : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      fun q : Circle × ℂ => S i (Complex.arg q.1, q.2) := by
  rintro ⟨u, w⟩
  rw [← Circle.exp_arg u]
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (S i) (Complex.arg u, w) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall (S.contMDiff_self i))
      (S.mfderiv_self_bijective i _)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := (Complex.arg u, w))
    ((Manifold.isLocalDiffeomorph_circleExp _).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph w)) h1
    (Eventually.of_forall fun p => S.apply_arg_exp i p.1 p.2)

/-- The sphere as the boundary of the ball. -/
def ballFace (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : UnitBall.Pt :=
  UnitBall.retract x

/-- The boundary of the ball consists of the points of the sphere. -/
theorem val_ballFace (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (ballFace x : EuclideanSpace ℝ (Fin 4)) = x :=
  UnitBall.coe_retract (norm_eq_of_mem_sphere x).le

/-- The inclusion of the sphere in the ball is injective. -/
theorem injective_ballFace : Injective ballFace := fun x y h =>
  Subtype.ext (by rw [← val_ballFace, ← val_ballFace, h])

/-- The inclusion of the sphere in the ball is smooth. -/
theorem contMDiff_ballFace : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ ballFace := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact UnitBall.contMDiffOn_retract.comp_contMDiff contMDiff_coe_sphere
    fun x => sphere_subset_closedBall x.2

/-- The inclusion of the sphere in the ball is an immersion. -/
theorem injective_mfderiv_ballFace (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Injective (mfderiv (𝓡 3) (𝓡∂ 4) ballFace x) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : Injective (mfderiv (𝓡 3) (𝓡 4) (UnitBall.val ∘ ballFace) x) := by
    rw [show UnitBall.val ∘ ballFace = Subtype.val from funext val_ballFace]
    exact injective_mvfderiv_subtypeVal_sphere x
  rw [mfderiv_comp x ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp))
    ((contMDiff_ballFace x).mdifferentiableAt (by simp))] at h
  exact Injective.of_comp h

/-- The points of the sphere are boundary points of the ball. -/
theorem isBoundaryPoint_ballFace (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (𝓡∂ 4).IsBoundaryPoint (ballFace x) := by
  rw [UnitBall.isBoundaryPoint_iff, val_ballFace, norm_eq_of_mem_sphere]

/-- The retraction is a diffeomorphism from the closed ball in `ℝ⁴`. -/
theorem isLocalDiffeomorphWithinAt_retract {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) UnitBall.retract (closedBall 0 1) p := by
  have h := UnitBall.contMDiffOn_retract p hp
  refine ⟨h, _, (h.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt, ?_⟩
  have h1 := UnitBall.mfderiv_val_retract (mem_closedBall_zero_iff.1 hp)
  refine ⟨fun v w e => ?_, fun v => ?_⟩
  · rw [← h1 v, ← h1 w, e]
  · exact ⟨_, (UnitBall.bijective_mfderiv_val _).1 (h1 _)⟩

/-- **Half tubes in the ball** over the tubes of a link in its boundary. -/
theorem exists_halfTubes_retract {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (S : Knot.Tube K) : ∃ T : Fin n → Circle × EuclideanHalfSpace 3 → UnitBall.Pt,
      IsHalfTubeFamily T ∧ ∀ i u (z : closedBall (0 : ℂ) 1),
        T i (u, floorPoint z) = UnitBall.retract (Kirby.attachingMap S i (u, z)) := by
  obtain ⟨T, hT, h⟩ := exists_halfTubes contMDiff_ballFace injective_ballFace
    injective_mfderiv_ballFace isBoundaryPoint_ballFace (isLocalDiffeomorph_tube S)
    fun i j p q h => by
      obtain ⟨hij, hw, k, hk⟩ := S.injective h
      exact ⟨hij, Prod.ext (by
        rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1, Circle.exp_eq_exp]
        exact ⟨k, sub_eq_iff_eq_add'.1 hk⟩) hw⟩
  exact ⟨T, hT, fun i u z => h i u z (mem_closedBall_zero_iff.1 z.2)⟩

/-- The retraction preserves the orientation in the open ball. -/
theorem preservesAt_retract {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (Manifold.Orientation.euclidean 4).PreservesAt UnitBall.orientation UnitBall.retract p := by
  have h1 : ContMDiffAt (𝓡 4) (𝓡∂ 4) ∞ UnitBall.retract p :=
    (UnitBall.contMDiffOn_retract p (ball_subset_closedBall hp)).contMDiffAt
      (mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall)
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_comap _ _ _ _ _) ?_
    ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))
  refine (Manifold.Orientation.preservesAt_id _ p).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hp] with q hq
  exact (UnitBall.coe_retract (mem_ball_zero_iff.1 hq).le).symm

/-- **The 2-handlebody of a framed link** arises from the closed ball by attaching 2-handles along
half tubes over a tube of the framed link. -/
theorem IsTwoHandleAttachment.isTwoHandlebody {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) 1 X]
    [T2Space X] {oX : Manifold.Orientation (𝓡∂ 4) X}
    {T : Fin n → Circle × EuclideanHalfSpace 3 → UnitBall.Pt} {f : UnitBall.Pt → X}
    {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X} (hT : IsHalfTubeFamily T)
    (hX : IsTwoHandleAttachment T f h)
    (ho : ∀ x ∉ attachingCircles T, UnitBall.orientation.PreservesAt oX f x)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {S : Knot.Tube L.toLink} (hS : ∀ i, (S.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (hST : ∀ i u (z : closedBall (0 : ℂ) 1),
      T i (u, floorPoint z) = UnitBall.retract (Kirby.attachingMap S i (u, z))) :
    Kirby.IsTwoHandlebody L X oX := by
  obtain ⟨g, η, hg, hgo⟩ := hX.exists_isHandleUnion hT ho
  exact hg.isTwoHandlebody hgo (fun p hp => isLocalDiffeomorphWithinAt_retract hp)
    UnitBall.injOn_retract UnitBall.image_retract.ge (fun p hp => preservesAt_retract hp) hS hST

end FurtherNotions.RelativeHandlebody

end
