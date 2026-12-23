/-
The maps of complexes of a stabilisation form one class up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops

/-!
# The class of a stabilisation

A stabilisation with a long neck has a map of complexes.  It is made from a placement of the
connected sum, a stretched path and a regular family over the strip.  As naturality maps are unique
up to homotopy, all these maps between two vertices are homotopic.

## Main results

* `FurtherProofs.FloerNaturality.areHomotopic_of_isStabilisationChainMap`: any two stabilisation
  maps of complexes with the same ends are homotopic.
* `FurtherProofs.FloerNaturality.isStabilisationChainMap_iff_areHomotopic`: the stabilisation maps
  of one datum are the maps homotopic to one of them.
-/

noncomputable section

open HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality StatementNotions

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' : FloerVertex X f s}
  {K K' : StabilisationDatum n.diagram n.path} {ε ε' : ℝ} {J J' : n'.diagram.StructurePath}
  {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains}

/-- **Stabilisation maps of complexes are unique up to homotopy**: with long necks, the homotopy
class depends on the two vertices alone, not on the datum, the neck, the stretched path, the
placement of the connected sum or the family over the strip. -/
theorem areHomotopic_of_isStabilisationChainMap (hs : n.diagram.IsAdmissibleFor Flavour.minus s)
    (hK : K.IsGeneralPosition s) (hJ : IsLongNeck K ε s J)
    (hφ : IsStabilisationChainMap n n' K ε J φ) (hK' : K'.IsGeneralPosition s)
    (hJ' : IsLongNeck K' ε' s J') (hψ : IsStabilisationChainMap n n' K' ε' J' ψ) :
    n.AreHomotopic n' φ ψ :=
  (hasNaturalityMaps s).areHomotopic n n' φ ψ (.stabilisation K hs hK ε J hJ.1 hJ φ hφ)
    (.stabilisation K' hs hK' ε' J' hJ'.1 hJ' ψ hψ)

/-- **The stabilisation maps of complexes form one class up to homotopy** when the neck is long. -/
theorem isStabilisationChainMap_iff_areHomotopic
    (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s)
    (hJ : IsLongNeck K ε s J) (hψ : IsStabilisationChainMap n n' K ε J ψ) :
    IsStabilisationChainMap n n' K ε J φ ↔ n.AreHomotopic n' φ ψ := by
  refine ⟨fun hφ => areHomotopic_of_isStabilisationChainMap hs hK hJ hφ hK hJ hψ, fun h => ?_⟩
  obtain ⟨hε, e, χ, σ, hp, hχ, hσ, T, L, hL, hreg, hhom⟩ := hψ
  exact ⟨hε, e, χ, σ, hp, hχ, hσ, T, L, hL, hreg, h.trans hhom⟩

end FurtherProofs.FloerNaturality

end
