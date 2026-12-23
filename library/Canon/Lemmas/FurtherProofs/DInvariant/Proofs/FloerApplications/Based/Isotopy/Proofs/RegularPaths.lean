import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.SamePaths

/-!
# The hat group at regular paths

On an admissible based diagram the group of a system of orientations is one at all paths of the
data that are regular for the hat complex: with all weights one the continuation map of a regular
family is an isomorphism.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.isHatClass_iff_avoids`: the classes that are counted.
* `FurtherProofs.DInvariant.FarFloer.Based.nonempty_hatGroup_equiv_of_isHatRegular`: any two
  regular paths.
-/

open scoped Manifold ContDiff ENNReal

open Set HeegaardFloer FloerAnalysis

open FarFloer.Signs (Avoids)

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer _root_.FarFloer.Based

variable {D : BasedDiagram} {A : Based.AnalyticData D}

/-- The counted classes are those of index one that avoid the basepoints. -/
theorem isHatClass_iff_avoids {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y} :
    IsHatClass D x y φ ↔ Avoids 1 φ := by
  refine ⟨fun h => ⟨h.2, (h.1 1).2 rfl⟩, fun h => ⟨fun μ => ?_, h.1⟩⟩
  obtain ⟨ν, hν, huniq⟩ := Based.TR.existsUnique_isMaslovIndex φ
  exact ⟨fun hμ => (huniq μ hμ).trans (huniq 1 h.2).symm, fun hμ => hμ ▸ h.2⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **One group at all regular paths.** -/
theorem nonempty_hatGroup_equiv_of_isHatRegular (hD : D.IsAdmissible) (hp : 2 < p) (hp' : p ≠ ⊤)
    (o : Systems A) (hJ : A.IsPath J) (hJ' : A.IsPath J') (hr : D.IsHatRegular p J)
    (hr' : D.IsHatRegular p J') : Nonempty (hatGroup o J ≃+ hatGroup o J') := by
  obtain ⟨e⟩ := nonempty_hatGroup_equiv_weighted o o (fun _ _ _ _ => rfl)
    (Signs.finite_hatOrbit A hp hp' hD hJ hr)
  obtain ⟨e'⟩ := nonempty_hatGroup_equiv_weighted o o (fun _ _ _ _ => rfl)
    (Signs.finite_hatOrbit A hp hp' hD hJ' hr')
  obtain ⟨f⟩ := Signs.nonempty_cyclesModBoundaries_equiv_of_isHatRegular hD hp hp'
    (fun _ h => h) o (fun _ _ _ => 1) (P := fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ => (one_mul 1).symm)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) hJ hJ' hr hr'
  exact ⟨(e.trans f.toAddEquiv).trans e'.symm⟩

end FurtherProofs.DInvariant.FarFloer.Based

end
