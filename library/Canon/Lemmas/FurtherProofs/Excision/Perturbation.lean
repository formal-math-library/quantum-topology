/-
Good perturbations for twisted singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Excision.IrreducibleRegion
import Canon.Lemmas.FurtherProofs.Excision.TwistedSymmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GoodPerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Official.InnerRegion

/-!
# Good perturbations of an excision

Over every metric on the manifold of an excision with the non-integral condition there is a good
perturbation which the group of the two tori keeps, and this group acts freely on the critical
connections.

## Main result

* `FarTopology.Excision.exists_perturbation`
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

/-- The union of the two tori is closed. -/
theorem TorusExcision.isClosed_tori {X X' : TwistedLink} (D : TorusExcision X X') :
    IsClosed D.tori :=
  isClosed_iUnion_of_finite fun i => (isCompact_range ((D.isCollarPair.1 i).1.continuous.comp
    (by fun_prop : Continuous fun p : Circle × Circle => (p, (0 : ℝ))))).isClosed

/-- **Good invariant perturbations** exist over every metric. -/
theorem exists_perturbation {X X' : TwistedLink} {D : TorusExcision X X'}
    (h : D.IsNonIntegralAway) (p : PositiveAtlas X.orientation X.link)
    (hp : ∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p.atlas.domain i))
    (g : BifoldMetric p.atlas) : ∃ π : Perturbation p.atlas univ X.curve,
      IsInvariantPerturbation (dualClasses D.tori) π ∧ IsGoodUpTo g π 2 ∧
        ActsFreely (dualClasses D.tori) g π := by
  let _ : MeasurableSpace X.Y := borel _
  have : BorelSpace X.Y := ⟨rfl⟩
  have : Nonempty X.Y := ⟨D.collar 0 (1, 0)⟩
  obtain ⟨Ω, hΩ, hd, hΩ', hΩ0, hirr⟩ := TorusExcision.exists_irreducible_region h p hp g
  obtain ⟨R, hR, hRΩ, hR', hR0, hR1⟩ := exists_inner_region g p.isOriented hp hΩ hΩ' hΩ0 hirr
  have hRd := hd.mono_left (subset_closure.trans hRΩ)
  obtain ⟨π, hπ, hm, hc⟩ := exists_isGoodUpTo_of_components g p.isOriented hp hR1 hR hR' hR0
    (fun x hx => ⟨mem_univ x, fun hx' => disjoint_left.1 hd (hRΩ hx) (.inl hx')⟩) 2
  exact ⟨π, isInvariantPerturbation_dualClasses D.isClosed_tori fun t ht j hj τ y hy hyD =>
    disjoint_left.1 hRd (hm t ht j hj τ y hy) (.inr hyD), hπ,
      actsFreely_dualClasses D.isClosed_tori g p.isOriented hp hRd hR0 hc⟩

end FarTopology.Excision
