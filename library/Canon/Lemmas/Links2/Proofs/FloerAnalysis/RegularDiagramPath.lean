import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.RegularPath

/-!
# Regular paths of a diagram with analytic data

In the proofs a path of almost complex structures is regular for the minus complex of a pointed
Heegaard diagram when every non-constant holomorphic disc between generators is regular, whatever
its class.  Officially the moduli spaces of the path, read as a family over the strip that does not
depend on the second coordinate, are cut out transversally.

## Main results

* `Published2.Links.FloerAnalysis.isMinusRegular_iff`: the two agree for the paths of the analytic
  data of a pointed diagram.
* `Published2.Links.FloerAnalysis.isRegular_iff`: the regular paths of a diagram with analytic data
  are the paths of its data whose moduli spaces are cut out transversally.
-/

open scoped Manifold ContDiff ENNReal

open Set HeegaardFloer FloerAnalysis

namespace Published2.Links.FloerAnalysis

/-- A path `J` of the analytic data of a pointed Heegaard diagram is regular for the minus complex,
in the sense of the proofs, exactly when it officially has transversally cut out moduli spaces. -/
theorem isMinusRegular_iff {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) :
    D.IsMinusRegular p J ↔
      IsTransverseStripFamily (fun s _ => J s) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) := by
  refine Iff.trans ⟨fun h x y u hu hne => ?_, fun h x y φ u hu hne => ?_⟩
    (forall_isRegularDisc_iff A hp hp' hJ)
  · obtain ⟨z, z', hz⟩ := hne
    refine h x y (Quot.mk _ ⟨u, hu.1⟩) u ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).2
      ⟨hu, rfl⟩) ?_
    by_contra! hc
    exact hz ((hc z).trans (hc z').symm)
  · obtain ⟨hd, -⟩ := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu
    obtain ⟨z, hz⟩ := hne
    exact h x y u hd ⟨z, ⟨-Complex.I, by simp⟩, fun h => hz (h.trans (hd.1.1 _ rfl))⟩

open AnalyticBridge in
/-- A path of a diagram with analytic data is regular, in the sense of the proofs, exactly when it
is a path of the data of its pointed diagram and officially has transversally cut out moduli
spaces. -/
theorem isRegular_iff {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    {J : D.StructurePath} :
    IsRegular D hd J ↔ (data D hd).IsPath J ∧ IsTransverseStripFamily (fun s _ => J s)
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  and_congr_right fun hJ => isMinusRegular_iff (data D hd) (by norm_num) ENNReal.ofNat_ne_top hJ

end Published2.Links.FloerAnalysis
