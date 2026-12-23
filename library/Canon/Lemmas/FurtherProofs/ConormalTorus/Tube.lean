/-
Orientation-preserving tubes of the knots of space.
-/
import Canon.Knot.SolidTorusOrientation
import Canon.KnotContact.Conormal
import Canon.Lemmas.Knot.PositiveTube
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Knot.TubeClosedCircle
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold3.TubeSolidTorus

/-!
# Tubes of the knots of space

A knot of space has a tube that preserves orientation and is the restriction of a smooth open
embedding of the product of the circle and the plane.

## Main results

* `FurtherProofs.ConormalTorus.exists_isTube_preservesOrientation`
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ConormalTorus

open KnotContact

/-- Every knot of space is the core of a smooth open embedding of the product of the circle and the
plane whose restriction to the solid torus is a tube that preserves orientation. -/
theorem exists_isTube_preservesOrientation (K : SpaceKnot) :
    ∃ f : Circle × ℂ → Space, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Space) ∞ f ∧
      IsOpenEmbedding f ∧ (∀ t : ℝ, f (Circle.exp t, 0) = K 0 t) ∧
      Knot.IsTube K.carrier (fun p : Circle × closedBall (0 : ℂ) 1 => f (p.1, (p.2 : ℂ))) ∧
      Knot.PreservesOrientation
        (Knot.stereoInv ∘ fun p : Circle × closedBall (0 : ℂ) 1 => f (p.1, (p.2 : ℂ))) := by
  obtain ⟨T, -, hT⟩ := Knot.Tube.exists_positive_closedTube_subset K isOpen_univ (subset_univ _)
  have hexp : ∀ (t : ℝ) (w : ℂ), T 0 (Complex.arg (Circle.exp t : ℂ), w) = T 0 (t, w) :=
    T.apply_arg_exp 0
  have hcont : Continuous fun x : Circle × ℂ => T 0 (Complex.arg (x.1 : ℂ), x.2) := by
    simpa using T.continuous_apply_int_mul_arg 0 1
  refine ⟨fun x => T 0 (Complex.arg (x.1 : ℂ), x.2), fun x => ?_,
    .of_continuous_injective_isOpenMap hcont (fun x y h => ?_) fun W hW => ?_,
    fun t => (hexp t 0).trans (T.core 0 t), Manifold3.isTube_tubeSolidTorus T, ?_⟩
  · have hz := (Manifold.isLocalDiffeomorph_circleExp (n := ∞) (Complex.arg (x.1 : ℂ))).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph x.2)
    have hx : Prod.map Circle.exp (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) (Complex.arg (x.1 : ℂ), x.2) = x :=
      Prod.ext (Circle.exp_arg x.1) rfl
    have h := hz.localInverse_contMDiffAt
    have h' := hz.localInverse_eventuallyEq_right
    rw [hx] at h h'
    refine ((T.contMDiff 0).contMDiffAt.comp x h).congr_of_eventuallyEq ?_
    filter_upwards [h'] with y hy
    refine (congrArg (fun z : Circle × ℂ => T 0 (Complex.arg (z.1 : ℂ), z.2)) hy).symm.trans ?_
    exact hexp _ _
  · obtain ⟨-, h2, m, hm⟩ := T.injective h
    refine Prod.ext ?_ h2
    rw [← Circle.exp_arg x.1, ← Circle.exp_arg y.1]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  · have h : (fun x : Circle × ℂ => T 0 (Complex.arg (x.1 : ℂ), x.2)) '' W =
        T 0 '' (Prod.map Circle.exp id ⁻¹' W) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(Complex.arg (x.1 : ℂ), x.2), by simpa [Circle.exp_arg] using hx, rfl⟩
      · rintro ⟨⟨t, w⟩, hx, rfl⟩
        exact ⟨(Circle.exp t, w), hx, hexp t w⟩
    rw [h]
    exact T.isOpenMap 0 _ (hW.preimage (Circle.exp.continuous.prodMap continuous_id))
  · intro u h0 h1
    have h := (T.toSphere.isPositiveTube_closedCircleTube
      (T.preservesOrientation_toSphere_iff.2 hT) 0).isOrientationPreservingAt u h0 h1
    refine h.congr ?_
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 4) | v 2 ^ 2 + v 3 ^ 2 < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds h1] with v hv
    rw [Knot.solidTorusCone, if_pos (le_of_lt hv)]
    rfl

end FurtherProofs.ConormalTorus
