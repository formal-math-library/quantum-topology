/-
The flat connection of the theta web.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SimplyConnected
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.SignBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Oriented
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Uniformized
import Canon.Lemmas.FurtherProofs.WebHomology.CoverOrientation
import Canon.Lemmas.FurtherProofs.WebHomology.Theta.Charts

/-!
# The flat connection of the theta web

The orbifold of the theta web is the quotient of the three-sphere by the even sign changes of three
coordinates, which act on the quaternions by conjugations.  The bundle over the quotient has one
flat connection up to gauge equivalence.  This connection has no parallel sections and is
non-degenerate.

## Main result

* `FurtherProofs.WebHomology.Theta.exists_isRegular`: the bundle.
-/

open scoped Manifold ContDiff Quaternion
open Set Module
open InstantonWeb (ThreeSphere)

noncomputable section

namespace FurtherProofs.WebHomology.Theta

open TightWeb Orbifold Orbifold.OrbifoldSpace

attribute [local instance] action orbifoldSpace

/-- All moves keep the point over a vertex. -/
private theorem move_lift {x : ThreeSphere} (hx : x ∈ vertices) (m : Move (𝓡 3) ThreeSphere) :
    move m (lift x : Cover (𝓡 3) ThreeSphere) = lift x := by
  let y : ThreeSphere := (lift x : Cover (𝓡 3) ThreeSphere)
  have h1 : base (fold y) = 0 := (congrArg base (proj_lift (I := 𝓡 3) x)).trans hx
  rw [base_fold, smul_eq_zero_iff_right (by positivity), ← norm_eq_zero, norm_vertexMap,
    pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1
  exact ext ((base_flip m y).trans (by rw [h1, map_zero])) (height_flip m y)

/-- **The flat connection** of the theta web. -/
theorem exists_isRegular [m : MeasurableSpace ThreeSphere] [BorelSpace ThreeSphere] :
    ∃ (T : MetricFrame (𝓡 3) ThreeSphere 3) (F : QuaternionBundle T),
      T.IsOver (Manifold.sphereOrientation 3) ∧ (∀ x ∈ web, F.toMetricBundle.IsTwistedAt x) ∧
      (0 : SliceTerm F).IsCritical 0 ∧ (0 : SliceTerm F).IsRegular ∧
      (∀ a b, (0 : SliceTerm F).IsCritical a → (0 : SliceTerm F).IsCritical b →
        F.IsGaugeEquivalent a b) ∧
      ∀ a, (0 : SliceTerm F).IsCritical a → ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) →
        F.covForm a f = 0 → f = 0 := by
  obtain rfl : m = Subtype.instMeasurableSpace := BorelSpace.measurable_eq.trans
    (BorelSpace.measurable_eq (self := Subtype.borelSpace (p := (· ∈ Metric.sphere 0 1)))).symm
  have : IsManifold (𝓡 3) ∞ ThreeSphere := inferInstance
  obtain ⟨o, ho⟩ := isBifold.exists_preservesAt (Manifold.sphereOrientation 3)
  let o' : Manifold.Orientation (𝓡 3) ThreeSphere := o
  obtain ⟨T, hT, hTo⟩ := isFiniteQuotient_fold.exists_isOver (o' := o') (fun y hy =>
    ⟨(isBifold.isLocalDiffeomorphAt ((isBifold.mem_regular_iff y).1 hy)).mdifferentiableAt
      (by simp), ho y hy⟩) finrank_euclideanSpace_fin three_pos
  let F := IsFiniteQuotient.signBundle hT
  have hs := isFiniteQuotient_fold.isUniformized
  have hv := move_lift (x := pole false 0) ((base_pole false 0).trans (smul_zero _))
  have h3 : SimplyConnectedSpace ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace (Cover (𝓡 3) ThreeSphere) := h3
  have h0 (a) (ha : (0 : SliceTerm F).IsCritical a) (f) (hf : F.IsSmooth f)
      (hf' : ∀ x, (f x).re = 0) (hfa : F.covForm a f = 0) : f = 0 := by
    refine funext fun y => norm_eq_zero.1 ?_
    rw [MetricBundle.norm_eq_of_deriv_eq_zero (F := (F.recentre ha.1.1).toMetricBundle) isOpen_univ
      isPreconnected_univ (fun z _ => MetricBundle.IsSmooth.isDiffAt hf z) (fun z _ i =>
        congrArg (· i) (congrFun ((QuaternionBundle.gradient_recentre ha.1.1 f).trans hfa) z))
          (mem_univ y) (mem_univ (pole false 0)),
      IsFiniteQuotient.apply_eq_zero_of_isSmoothAt hT hv (hf' _) (hf.isSmoothAt _), norm_zero]
  refine ⟨_, F, hTo, fun x hx => ?_, SliceTerm.isCritical_zero_iff.2
    ⟨QuaternionBundle.isConnection_zero, IsFiniteQuotient.curvature_signBundle hT⟩,
    SliceTerm.isRegular_zero_of_simplyConnected hs h0, fun a b ha hb =>
      QuaternionBundle.isGaugeEquivalent_of_curvature_eq_zero hs (fun m _ => hv m) ha.1 hb.1
        (SliceTerm.isCritical_zero_iff.1 ha).2 (SliceTerm.isCritical_zero_iff.1 hb).2, h0⟩
  have h1 := mt (isBifold.mem_regular_iff (lift x)).1 (not_not.2 (by rwa [proj_lift]))
  obtain ⟨g, hg⟩ := not_forall.1 h1
  obtain ⟨hg, hg1⟩ := Classical.not_imp.1 hg
  exact IsFiniteQuotient.isTwistedAt_signBundle hT hg hg1

end FurtherProofs.WebHomology.Theta
