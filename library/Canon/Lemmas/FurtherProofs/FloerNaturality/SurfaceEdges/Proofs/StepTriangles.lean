/-
Regular triangles whose counts are the chain map of a triangle step.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FurtherTheory.Naturality.Proofs.StepPaths
import Canon.Lemmas.FloerTheory.TriangleEdges.Reduction
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Families

/-!
# The triangles of a triangle step

The chain map of a change of the upper or lower circles is, up to homotopy, the count of triangles
of generic data.  So it is the count of a regular family over the triangle, with a top generator of
a regular path in the corner of the equivalent families.

## Main results

* `FurtherProofs.FloerNaturality.exists_upperTriangles`,
  `FurtherProofs.FloerNaturality.exists_lowerTriangles`: the regular data.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.TriangleEdges
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' : FloerVertex X f s}
  [Fact (1 ≤ (3 : ℝ≥0∞))] (hd : 0 < n.diagram.genus + 1 - 1) {φ : n.Chains →ₗ[ZMod 2] n'.Chains}

/-- **The chain map of a change of the upper circles** counts regular triangles. -/
theorem exists_upperTriangles {σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path}
    (hφ : IsUpperChainMap n n' σ φ) : ∃ J₂ θ K,
      (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂ ∧
      IsTopGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint J₂ θ ∧
      (tripleData σ.toTripleData hd).IsRegularFamily 3
        (trianglePaths (0 : Fin 3) 2 n.path J₂ σ.output) 0 1 2 K ∧
      n.AreHomotopic n' φ (levelMap (σ.coefficient K θ) f.levels) := by
  have := INV.compactSpace_surface n.diagram.isDiagram
  obtain ⟨hJab, hJac⟩ := FurtherTheory.TriangleEdges.isRegularPath_upper σ hd n.mem_generic
    n'.mem_generic
  have hreg := (tripleData σ.toTripleData hd).holdsForGenericPath_isRegularPath (p := 3)
    (by norm_num) ENNReal.ofNat_ne_top (i := 1) (j := 2) (by decide)
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, hm⟩, hJ₂⟩ := (hφ.and_of_compactSpace hreg).exists_path
  have hfam := holdsForGenericTriangleFamily_isRegularFamily (p := 3)
    (Δ := tripleData σ.toTripleData hd) (i := 0) (j := 1) (l := 2)
    (J := trianglePaths (0 : Fin 3) 2 n.path J₂ σ.output)
    (by decide) (by decide) (by decide) (by norm_num) ENNReal.ofNat_ne_top hJab.path hJ₂.path
    hJac.path
  obtain ⟨K, hK, hK'⟩ := exists_family_and
    (σ.exists_isNearlySymmetric.imp fun _ h => h.1)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.1) hfam (hm θ hθ)
  exact ⟨J₂, θ, K, hJ₂, hθ, hK, hK'⟩

/-- **The chain map of a change of the lower circles** counts regular triangles. -/
theorem exists_lowerTriangles {σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path}
    (hφ : IsLowerChainMap n n' σ φ) : ∃ J₂ θ K,
      (tripleData σ.toTripleData hd).IsRegularPath 3 2 0 (by decide) J₂ ∧
      IsTopGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint J₂ θ ∧
      (tripleData σ.toTripleData hd).IsRegularFamily 3
        (trianglePaths (2 : Fin 3) 1 J₂ n.path σ.output) 2 0 1 K ∧
      n.AreHomotopic n' φ (levelMap (σ.coefficient K θ) f.levels) := by
  have := INV.compactSpace_surface n.diagram.isDiagram
  obtain ⟨hJab, hJac⟩ := FurtherTheory.TriangleEdges.isRegularPath_lower σ hd n.mem_generic
    n'.mem_generic
  have hreg := (tripleData σ.toTripleData hd).holdsForGenericPath_isRegularPath (p := 3)
    (by norm_num) ENNReal.ofNat_ne_top (i := 2) (j := 0) (by decide)
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, hm⟩, hJ₂⟩ := (hφ.and_of_compactSpace hreg).exists_path
  have hfam := holdsForGenericTriangleFamily_isRegularFamily (p := 3)
    (Δ := tripleData σ.toTripleData hd) (i := 2) (j := 0) (l := 1)
    (J := trianglePaths (2 : Fin 3) 1 J₂ n.path σ.output)
    (by decide) (by decide) (by decide) (by norm_num) ENNReal.ofNat_ne_top hJ₂.path hJab.path
    hJac.path
  obtain ⟨K, hK, hK'⟩ := exists_family_and
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.2)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.1) hfam (hm θ hθ)
  exact ⟨J₂, θ, K, hJ₂, hθ, hK, hK'⟩

end FurtherProofs.FloerNaturality
