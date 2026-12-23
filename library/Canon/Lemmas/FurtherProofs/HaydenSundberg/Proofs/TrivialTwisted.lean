/-
The knots twisted many times along four rings have trivial symmetry group.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingFrame
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.SpherePattern
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TrivialSymmetry
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwistedSymmetries
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RingedKnot

/-!
# Knots with trivial symmetry group

The fused knot, twisted many times along its four rings, is hyperbolic and has trivial symmetry
group, if the knot and the rings form a hyperbolic link.

## Main results

* `FurtherProofs.HaydenSundberg.eventually_hasTrivialSymmetryGroup`
-/

noncomputable section

open Set Filter Knot
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-- Links of the 3-sphere with the same points are hyperbolic together. -/
theorem isHyperbolic_of_carrier_eq {m n : ℕ}
    {L : Link (𝓡 3) Canon.SphereThree m} {L' : Link (𝓡 3) Canon.SphereThree n}
    (h : L.carrier = L'.carrier) (hL : L.IsHyperbolic) : L'.IsHyperbolic := by
  have e : L.complement = L'.complement := TopologicalSpace.Opens.ext (congrArg compl h)
  unfold Link.IsHyperbolic
  rw [← e]
  exact hL

/-- Knots of the 3-sphere with the same points have trivial symmetry groups together. -/
theorem hasTrivialSymmetryGroup_of_carrier_eq {K K' : Link (𝓡 3) Canon.SphereThree 1}
    (h : K.carrier = K'.carrier) (hK : HasTrivialSymmetryGroup K) : HasTrivialSymmetryGroup K' := by
  unfold HasTrivialSymmetryGroup
  rw [← h]
  exact hK

/-- **Knots with trivial symmetry group.**  The fused knot and its rings form a hyperbolic link.
Twist the knot along the rings, with numbers of turns that tend to infinity at different rates,
except that those of the first two rings have a constant sum.  For all large indices the twisted
knot is hyperbolic and has trivial symmetry group. -/
theorem eventually_hasTrivialSymmetryGroup
    (hF : (ringLink isTwistSites_ringSite.toSphere
      (disjoint_carrier_toSphere disjoint_ringedKnot)).IsHyperbolic)
    {t : ℕ → Fin 4 → ℤ} {g : ℤ} (ht : ∀ i, Tendsto (fun n => |t n i|) atTop atTop)
    (hg : ∀ n, t n 0 + t n 1 = g)
    (hne : ∀ i j, i ≠ j → ¬(i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) →
      Tendsto (fun n => |(|t n i| - |t n j|)|) atTop atTop) :
    ∀ᶠ n in atTop,
      (twistedLink isTwistSites_ringSite disjoint_ringedKnot (t n)).toSphere.IsHyperbolic ∧
      HasTrivialSymmetryGroup
        (twistedLink isTwistSites_ringSite disjoint_ringedKnot (t n)).toSphere := by
  -- the pattern holds for the reversed knot
  have hc : ringedKnot.reverse.carrier = ringedKnot.carrier := ringedKnot.carrier_reverse
  have hK : Disjoint ringedKnot.reverse.carrier (twistCircles ringSite) := hc ▸ disjoint_ringedKnot
  obtain ⟨T, s, h, hT⟩ := exists_isTwistTubes_coreFrameDet_neg isTwistSites_ringSite hK
  have hU := h.coreFrameDet_ringTube_neg hK
    (c := fun i => ![(ringCentre i).1, (ringCentre i).2.1, (ringCentre i).2.2])
    (a := fun i => ![ringRadius i, ringRadius i, 1]) (fun i => roundSite_pos ringRadius_pos i)
    (fun i => rfl) hT
  obtain ⟨b, hb⟩ := hasCrossings_ringedKnot
  have hw : HasCrossings ringSite (ringedKnot.reverse 0) (-(b + 2 * Real.pi))
      (-(b + 2 * Real.pi) + 2 * Real.pi) ringedWord := by
    rw [neg_add, neg_add_cancel_right, ← neg_add, funext (ringedKnot.reverse_apply 0)]
    exact hb.reverse
  have hK' := disjoint_carrier_toSphere hK
  have hc' : ringedKnot.reverse.toSphere.carrier = ringedKnot.toSphere.carrier := by
    rw [Link.carrier_toSphere, Link.carrier_toSphere, hc]
  filter_upwards [eventually_isRealizedBy_id h.toSphere hK'
    (isHyperbolic_of_carrier_eq (by rw [carrier_ringLink, carrier_ringLink, hc']) hF)
    (fun B hB S => h.exists_pattern_structure hK hU hw B hB S) ht hg hne] with n hn
  have e : (twistedLink h.toSphere.isTwistSites hK' (t n)).carrier =
      (twistedLink isTwistSites_ringSite disjoint_ringedKnot (t n)).toSphere.carrier := by
    rw [toSphere_twistedLink, carrier_twistedLink, carrier_twistedLink, hc']
  exact ⟨isHyperbolic_of_carrier_eq e hn.1, hasTrivialSymmetryGroup_of_carrier_eq e
    (hasTrivialSymmetryGroup_of_isRealizedBy_id hn.1 hn.2)⟩

end FurtherProofs.HaydenSundberg

end
