/-
The theta web in the three-sphere has one flat connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.KeptSlice
import Canon.Lemmas.FurtherProofs.WebHomology.Slight
import Canon.Lemmas.FurtherProofs.WebHomology.Theta.Bundle

/-!
# The homology of the theta web

The flat connection on the bundle over the three-sphere which is twisted along the theta web is
irreducible, non-degenerate and unique up to gauge.  So a perturbation which keeps it makes the
trajectories regular, and the class of this connection is the one generator of the homology modulo
two.

## Main result

* `FurtherProofs.WebHomology.exists_isTheta`
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb
open InstantonWeb (ThreeSphere)

/-- The theta web has finitely many vertices. -/
private theorem finite_vertices : Theta.vertices.Finite := by
  refine (finite_range fun s : Bool => Theta.pole s 0).subset fun p hp => ?_
  obtain ⟨s, x, rfl⟩ := Theta.exists_pole p
  have h1 : Theta.base (Theta.pole s x) = 0 := hp
  rw [Theta.base_pole, smul_eq_zero_iff_right (by positivity)] at h1
  exact ⟨s, by rw [h1]⟩

/-- **The theta web** has one flat connection, which generates its homology modulo two. -/
theorem exists_isTheta {A : Space ≃ₗᵢ[ℝ] Space} (hA : A '' tripod = tripod)
    (hdet : LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) = -1) :
    ∃ (K V : Set ThreeSphere) (c : Bool → Space → ThreeSphere)
      (_ : OrbifoldSpace (𝓡 3) ThreeSphere)
      (f : Bool → Space → Cover (𝓡 3) ThreeSphere)
      (T : MetricFrame (𝓡 3) ThreeSphere 3)
      (F : QuaternionBundle T) (Y : ModTwoSlice) (j : OpenPartialHomeomorph Y.datum.Slice _),
      IsTheta (Manifold.sphereOrientation 3) K V A c ∧ IsBifold K V ∧
      (∀ s, IsConeLift (c s) (f s)) ∧ T.IsOver (Manifold.sphereOrientation 3) ∧
      (∀ x ∈ K \ V, F.toMetricBundle.IsTwistedAt x) ∧ j.source = univ ∧ j.target = univ ∧
      Y.datum.bundle.AgreesAlong F.toMetricBundle j ∧ Nonempty (Unique Y.Generator) := by
  let _ := Theta.orbifoldSpace
  have := Theta.isBifold.isNearlyDouble finite_vertices
  obtain ⟨B, hB⟩ := exists_vertexMap_comp_eq (A := A.symm)
    ((congrArg (A.symm '' ·) hA).symm.trans (A.toEquiv.symm_image_image tripod))
  have hc (s : Bool) : IsConeLift
      (Theta.pole s ∘ (if s then A.symm else .refl ℝ Space : Space ≃ₗᵢ[ℝ] Space))
      (Theta.pole s ∘ (if s then B else .refl ℝ Space : Space ≃ₗᵢ[ℝ] Space)) :=
    Theta.isConeLift s (by cases s; exacts [fun _ => rfl, hB])
  borelize ThreeSphere
  obtain ⟨T, F, hTo, ht, h0, hr, h1, hirr⟩ := Theta.exists_isRegular
  have h2 : SimplyConnectedSpace ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let N : SliceDatum (𝓡 3) := { Slice := ThreeSphere, frame := T, bundle := F, term := 0 }
  have : ConnectedSpace N.Slice := inferInstanceAs (ConnectedSpace ThreeSphere)
  obtain ⟨S, hS, -, -, hS0⟩ := N.exists_isRegularModTwo Theta.isBifold.isSlight isOpen_univ
    isPreconnected_univ univ_nonempty (fun a ha f hf x _ => congrFun (hirr a ha f
      (MetricBundle.isSmooth_iff.2 fun x => (hf x trivial).1) (fun x => (hf x trivial).2.1)
        (funext fun x => (hf x trivial).2.2)) x) (Γ := Empty) (U := Empty.elim)
      (b := Empty.elim) (fun g => g.elim) fun g => g.elim
  refine ⟨_, _, _, _, _, T, F, hS.slice, .refl ThreeSphere, Theta.isTheta hA hdet, Theta.isBifold,
    hc, hTo, fun x hx => ht x hx.1, rfl, rfl, .refl F.toMetricBundle,
    ⟨⟨⟨⟦⟨0, (hS0 hr 0).2 h0⟩⟧⟩, fun x => Quotient.inductionOn x fun a =>
      Quotient.sound (h1 a.1 0 ((hS0 hr a.1).1 a.2) h0)⟩⟩⟩

end FurtherProofs.WebHomology
