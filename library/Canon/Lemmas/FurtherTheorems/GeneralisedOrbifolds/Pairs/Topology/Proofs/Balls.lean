/-
Balls at the beginning of bordisms.
-/
import Canon.Bordism.BallsRemoved
import Canon.Bordism.StablyDiffeomorphic.Proofs.DiscTheorem
import Canon.Lemmas.Bordism.GluingDomains
import Canon.Lemmas.Bordism.SphereReflection
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.CGP.UnitBall.ModelHalves
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.ConnectedBordism

/-!
# Balls at the beginning of bordisms

A connected bordism from the empty manifold is a ball followed by a connected bordism from the
sphere.  All standard balls are equivalent, and the ball with the opposite orientation is one of
them when its end is read through a reflection.

## Main results

* `BordismB.IsStandardBall.equiv`, `BordismB.IsStandardBall.connectedSpace`
* `BordismB.exists_ball_comp`: a connected bordism from the empty manifold begins with a ball.
* `BordismB.IsStandardBall.reflect`: the ball with the opposite orientation.
* `BordismB.IsStandardBall.comp_reverse`: two balls form the three-sphere.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {N : ClosedOrientedManifold m}
  {B B' : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m)}
  {κ : B.carrier → EuclideanSpace ℝ (Fin (m + 1))}
  {κ' : B'.carrier → EuclideanSpace ℝ (Fin (m + 1))}

/-- Standard balls are equivalent. -/
theorem IsStandardBall.equiv (h : IsStandardBall B κ) (h' : IsStandardBall B' κ') : B.Equiv B' :=
  IsDomain.equiv (o := Manifold.Orientation.euclidean (m + 1)) h.1 h'.1 (h.2.1.trans h'.2.1.symm)
    (fun x => isEmptyElim x) fun z => (h.2.2 z).trans (h'.2.2 z).symm

/-- A standard ball is connected. -/
theorem IsStandardBall.connectedSpace (h : IsStandardBall B κ) : ConnectedSpace B.carrier :=
  connectedSpace_of_range B h.1.2.1.continuous h.1.1
    (h.2.1.symm ▸ (convex_closedBall 0 1).isConnected ⟨0, by simp⟩)

/-- The piece of a bordism inside the unit sphere of a ball is a standard ball. -/
theorem isStandardBall_of_isDomain {M N : ClosedOrientedManifold m} {W : BordismB M N}
    {i : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier} (hi : W.IsBall i)
    {B : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.sphere m)}
    {j : B.carrier → W.carrier} (hj : IsDomain W.orientation B j)
    (hr : range j = i '' closedBall 0 1)
    (ho : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, j (B.outEnd z) = i z) :
    IsStandardBall B (invFun i ∘ j) := by
  have h : i ∘ (invFun i ∘ j) = j := funext fun b => invFun_eq (by
    obtain ⟨v, -, hv⟩ := hr.subset (mem_range_self b)
    exact ⟨v, hv⟩)
  exact ⟨IsDomain.lift (F := i) (by rwa [h]) hi.2.1 hi.1 hi.2.2,
    hi.2.1.image_injective ((range_comp i _).symm.trans ((congrArg range h).trans hr)),
    fun z => (congrArg (invFun i) (ho z)).trans (leftInverse_invFun hi.2.1 _)⟩

/-- **A ball may be removed** from a connected bordism. -/
theorem exists_ball_comp (hm : 0 < m) (hB : IsStandardBall B κ)
    (W : BordismB (ClosedOrientedManifold.empty m) N) [ConnectedSpace W.carrier] :
    ∃ V : BordismB (ClosedOrientedManifold.sphere m) N, ConnectedSpace V.carrier ∧
      (Hom.mk B).comp (Hom.mk V) = Hom.mk W := by
  obtain ⟨x, hx⟩ := ((𝓡∂ (m + 1)).dense_interior (M := W.carrier)).nonempty
  obtain ⟨i, hi⟩ := FurtherTheorems.StableTheory.exists_isBall hx
  obtain ⟨B₀, V, j₀, j, hG, hj, hr₀, hr, hin, hend⟩ := exists_isGluing_ball hm hi
  refine ⟨V, IsPuncture.connectedSpace hm ⟨hi, j, hj, hr, hin, hend⟩, ?_⟩
  rw [Hom.mk_eq_mk (hB.equiv (isStandardBall_of_isDomain hi hG.isDomain_left hr₀ fun z =>
    ((hG.eq_iff _ _).2 ⟨z, rfl, rfl⟩).trans (hin z)))]
  exact Hom.mk_comp_mk_eq_of_isGluing hG

/-- A standard ball with the opposite orientation, its end read through a reflection. -/
theorem IsStandardBall.reflect (hB : IsStandardBall B κ) :
    IsStandardBall ((B.reverse.bendIn.relabelOut (ClosedOrientedManifold.emptySum _)
      (ClosedOrientedManifold.preserves_emptySum _)).relabelOut (sphereReflection m).symm
        (preserves_sphereReflection m).diffeomorph_symm) (firstReflection m ∘ κ) := by
  obtain ⟨⟨hi, hs, hu, hp⟩, hr, ho⟩ := hB
  let R := firstReflection m
  have hneg : IsDomain (-Manifold.Orientation.euclidean (m + 1)) B.reverse κ :=
    ⟨hi, hs, hu, Manifold.Orientation.preserves_neg_neg_iff.2 hp⟩
  have hR : (-Manifold.Orientation.euclidean (m + 1)).Preserves
      (Manifold.Orientation.euclidean (m + 1)) R :=
    Manifold.Orientation.neg_preserves_iff.2 (Manifold.Orientation.euclidean_reverses_reflection
      (EuclideanSpace.single 0 1) (by simp))
  refine ⟨hneg.comp_left R.injective R.contDiff.contMDiff
    (fun {E' _ _ H' _} J {S _ _} f s hf => ?_) hR,
    (range_comp R κ).trans ((congrArg (image R) hr).trans ?_), fun z => ?_⟩
  · have := (R.symm.contDiff.contMDiff _).comp s hf
    rwa [← comp_assoc, show (R.symm ∘ R : _ → _) = id from funext R.symm_apply_apply] at this
  · rw [LinearIsometryEquiv.image_closedBall, map_zero]
  · refine (congrArg R (ho (sphereReflection m z))).trans ?_
    rw [coe_sphereReflection]
    exact Submodule.reflection_reflection _ _

/-- The map `ι` of a model of the ball sends the outgoing end to the unit sphere, by the
identity. -/
private theorem model_ι_outEnd (M : CGP.UnitBall.Model)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    M.ι (M.W.outEnd x) = (x.1 0, x.1 1, x.1 2) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    simp [Manifold.halfLineMk]
  have h := M.ι_outCollar (Manifold.halfLineMk 0) (by rw [h0]; norm_num) x
  change M.ι (M.W.outCollar (Manifold.halfLineMk 0, x)) = _
  rw [h, h0]
  simp

/-- **The three-sphere is two balls.** -/
theorem IsStandardBall.comp_reverse
    {B : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2)}
    {κ : B.carrier → EuclideanSpace ℝ (Fin 3)} (hB : IsStandardBall B κ) :
    (Hom.mk B).comp (Hom.mk B.reverse) = Hom.mk (sphere 2) := by
  obtain ⟨M, φ, j₁, j₂, -, -, -, -, hG, -, rfl, -⟩ := CGP.UnitBall.exists_model_halves
  obtain ⟨hs, hi, hr, ho⟩ := M.isSpaceModel
  have hM : IsStandardBall M.W (Skein.ofCoords3 ∘ M.ι) := by
    refine ⟨⟨RibbonGraphB.injective_ofCoords3.comp hi, Skein.ofCoords3.contMDiff.comp hs,
      fun J S _ _ f s hf => hG.isDomain_right.2.2.1 J f s ?_, fun w => ?_⟩, ?_, fun z =>
        (congrArg Skein.ofCoords3 (model_ι_outEnd M z)).trans (Skein.ofCoords3_coords3 z.1)⟩
    · have h := (CGP.UnitBall.contMDiff_ballLift.comp Knot.coords3.contMDiff _).comp s hf
      exact h
    · exact (RibbonGraphB.preserves_ofCoords3 _).comp (ho w)
        ((Skein.ofCoords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp))
    · have h (p : ℝ × ℝ × ℝ) :
          ‖Skein.ofCoords3 p‖ ≤ 1 ↔ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1 := by
        rw [← CGP.UnitBall.norm_sq_neg_ofCoords3, norm_neg, sq_le_one_iff₀ (norm_nonneg _)]
      rw [range_comp, hr]
      ext z
      rw [mem_closedBall_zero_iff]
      exact ⟨fun ⟨p, hp, hz⟩ => hz ▸ (h p).2 hp, fun hz => ⟨Knot.coords3 z,
        (h _).1 (by rwa [Skein.ofCoords3_coords3]), Skein.ofCoords3_coords3 z⟩⟩
  rw [Hom.mk_eq_mk (hB.equiv hM), Hom.mk_eq_mk (hB.equiv hM).reverse]
  exact Hom.mk_comp_mk_eq_of_isGluing hG

end BordismB
