/-
The orbifold of the Hopf link with an arc.
-/
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Injective
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Involutive
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge
import Canon.Lemmas.FurtherProofs.SingularForms.RegularSlice
import Canon.Lemmas.FurtherProofs.SingularForms.Variation

/-!
# The orbifold of the Hopf link with an arc

The three-sphere with its Hopf link and the arc between the two circles has a model over which the
zero perturbation is regular.  There is one critical connection up to gauge transformations.

## Main result

* `FurtherProofs.Orbifold.exists_hopfSlice`: **the slice of the Hopf link**.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton GaugeAnalysis.InstantonChain

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The Hopf link with its arc as a slice: it has one critical connection up to gauge
transformations, which is non-degenerate. -/
theorem exists_hopfSlice : ∃ N : SliceDatum (𝓡 3), N.bundle.Presents greatDisk.arcLink ∧
    N.term.IsSmoothTerm ∧ N.term.IsRegular ∧ ConnectedSpace N.Slice ∧
      Nat.card N.CriticalClass = 1 := by
  have hA := isSingularModel_greatDisk_iff.2 isSingularModel_hopfModel
  obtain ⟨ζ, T, F, R, hζ, h⟩ := (GaugeAnalysis.isOrbifoldMetric_coneMetric
    isDefiningFunction_greatDisk).exists_isSphere hA
  obtain ⟨hm, hone⟩ := GaugeAnalysis.HopfFlat.gaugeRel_greatDisk
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  have hS : IsTermOf greatDisk.arcLink.complement R (fun x : ConeSphere ζ => x.1)
      (coneMetric hopfFn) hopfModel (fun _ => 0) (0 : SliceTerm F) := h.isTermOf fun _ _ => rfl
  have hs : (0 : SliceTerm F).IsSmoothTerm :=
    SliceTerm.isSmoothTerm_ofField (h := fun _ _ => by simp) .zero
  refine ⟨{ Slice := ConeSphere ζ, frame := T, bundle := F, term := 0 }, IsSphere.presents hζ hA h,
    hs, h.isRegular hS GaugeAnalysis.HopfHessian.hasInjectiveHessian_greatDisk,
    inferInstanceAs (ConnectedSpace (ConeSphere ζ)), Nat.card_eq_one_iff_exists.2 ⟨⟦⟨_,
      (h.isCritical_toForm_iff hS hm.1).2 hm.2⟩⟧, fun s => ?_⟩⟩
  obtain ⟨⟨a, ha⟩, rfl⟩ := Quotient.exists_rep s
  have h1 := h.add_ofForm_mem_criticalSet hS ha
  refine Quotient.sound ?_
  have h2 := (h.isGaugeEquivalent_toForm_iff h1.1 hm.1).2 ?_
  · rwa [add_sub_cancel_left, h.toForm_ofForm ha.1] at h2
  obtain ⟨g, hg, e⟩ := hone _ h1 _ hm
  exact ⟨g, hg, fun i q hq => (e i q hq).symm⟩

end FurtherProofs.Orbifold
