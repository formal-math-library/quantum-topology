/-
The triangle maps of triangle steps are the counts of regular triangles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepTriangles

/-!
# Counts of regular triangles

The chain map of a change of the upper circles is `ξ ↦ F(ξ ⊗ Θ)`, the count of triangles with the
top generator `Θ` in one corner (Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, Section 9.2).  Here any regular data will do: for every regular path on
the pair of the two related families, every cycle that represents the top generator and every
regular family over the triangle, the maps of the step are those homotopic to the count.  The same
holds for changes of the lower circles.

## Main results

* `FurtherProofs.FloerNaturality.isUpperChainMap_iff_of_regular`,
  `FurtherProofs.FloerNaturality.isLowerChainMap_iff_of_regular`
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FloerTheory.TriangleEdges
open FurtherTheory.TriangleEdges (isRegularPath_upper isRegularPath_lower)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' : FloerVertex X f s}
  [Fact (1 ≤ (3 : ℝ≥0∞))] (hd : 0 < n.diagram.genus + 1 - 1)

section Upper

variable (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)

/-- Up to homotopy the count of a change of the upper circles is the same for all regular data. -/
private theorem exists_areHomotopic_upper : ∃ φ : n.Chains →ₗ[ZMod 2] n'.Chains, ∀ {J₂ θ K},
    (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂ →
    IsTopGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint J₂ θ →
    (tripleData σ.toTripleData hd).IsRegularFamily 3
      (trianglePaths (0 : Fin 3) 2 n.path J₂ σ.output) 0 1 2 K →
    n.AreHomotopic n' φ (levelMap (σ.coefficient K θ) f.levels) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have H := isHalfSetting_upper hd σ
  obtain ⟨hP, hR⟩ := isRegularPath_upper σ hd n.mem_generic n'.mem_generic
  obtain ⟨φ, hφ⟩ := H.side.exists_isUpperMap H.one (f := f) (hjl := h12) (by simp) (by simp)
    (upperSets hd σ 1) (upperSets hd σ 2) hP hR
  obtain ⟨e, he, hσ⟩ := exists_relabel_upperStep σ hd
  have hrel : IsEquivariantChainMap (lowerLevel (ZMod 2) (upperSets hd σ 2) f.levels)
      (pathDifferential (D := triple σ.toTripleData hd) 0 f (upperSets hd σ 2) σ.output)
      n'.chainU n'.chainDifferential (relabel (ZMod 2) f.levels e) :=
    isEquivariantChainMap_relabel e fun v w k => FurtherTheory.Naturality.levelCount_eq
      (isTransport_upperOutput hd σ) σ.isNearlySymmetric.2.1 n'.mem_generic.1.1 (he v) (he w) k
  exact ⟨relabel (ZMod 2) f.levels e ∘ₗ φ, fun {_ θ K} hQ hθ hK =>
    (congrArg (n.AreHomotopic n' _) (hσ K θ)).mpr <|
      (hφ.areHomotopicAt (H.product_upper (tripleData _ hd) (by simp) (by simp) h12) hP hR
        (isUpperMap_rightProduct h01 h12 hK hθ hQ)).comp_left hrel⟩

/-- **The chain maps of a change of the upper circles are the counts of regular triangles**, up to
homotopy, whatever the regular data: the path on the pair of the two related families, the cycle
that represents the top generator and the family over the triangle. -/
theorem isUpperChainMap_iff_of_regular {J₂ θ K}
    (hJ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂)
    (hθ : IsTopGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint J₂ θ)
    (hK : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (trianglePaths (0 : Fin 3) 2 n.path J₂ σ.output) 0 1 2 K)
    (φ : n.Chains →ₗ[ZMod 2] n'.Chains) :
    IsUpperChainMap n n' σ φ ↔
      n.AreHomotopic n' φ (levelMap (σ.coefficient K θ) f.levels) := by
  obtain ⟨φ₀, h₀⟩ := exists_areHomotopic_upper hd σ
  have key {ψ} (hψ : IsUpperChainMap n n' σ ψ) :
      n.AreHomotopic n' ψ (levelMap (σ.coefficient K θ) f.levels) := by
    obtain ⟨J, η, L, hJ', hη, hL, h⟩ := exists_upperTriangles hd hψ
    exact (h.trans (h₀ hJ' hη hL).symm).trans (h₀ hJ hθ hK)
  refine ⟨key, fun h => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := exists_isUpperChainMap σ
  have e := h.trans (key hψ).symm
  obtain ⟨G, hG, hG', hJ⟩ := hψ
  refine ⟨G, hG, hG', fun J hJG => ⟨(hJ J hJG).1, fun η hη T hT => ?_⟩⟩
  obtain ⟨hne, F, hF, hF', hK⟩ := (hJ J hJG).2 η hη T hT
  exact ⟨hne, F, hF, hF', fun K hKF => e.trans (hK K hKF)⟩

end Upper

section Lower

variable (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)

/-- Up to homotopy the count of a change of the lower circles is the same for all regular data. -/
private theorem exists_areHomotopic_lower : ∃ φ : n.Chains →ₗ[ZMod 2] n'.Chains, ∀ {J₂ θ K},
    (tripleData σ.toTripleData hd).IsRegularPath 3 2 0 (by decide) J₂ →
    IsTopGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint J₂ θ →
    (tripleData σ.toTripleData hd).IsRegularFamily 3
      (trianglePaths (2 : Fin 3) 1 J₂ n.path σ.output) 2 0 1 K →
    n.AreHomotopic n' φ (levelMap (σ.coefficient K θ) f.levels) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have H := isHalfSetting_lower hd σ
  obtain ⟨hP, hR⟩ := isRegularPath_lower σ hd n.mem_generic n'.mem_generic
  have hs {a b} (S : Set ((triple σ.toTripleData hd).Generator a b)) : swapSet (swapSet S) = S :=
    rfl
  have h₀ : swapSet (lowerSets hd σ 0) = n.diagram.spinGenerators s := hs (a := 0) (b := 1) _
  have h₂ : swapSet (lowerSets hd σ 2) = (lowerOutput hd σ).spinGenerators s :=
    hs (a := 2) (b := 1) _
  obtain ⟨φ, hφ⟩ := H.side.exists_isLowerMap H.one (f := f) (l := 1) (hij := h20) (by simp)
    (by simp) (n.diagram.spinGenerators s) ((lowerOutput hd σ).spinGenerators s) hP hR
  obtain ⟨e, he, hσ⟩ := exists_relabel_lowerStep σ hd
  have hrel : IsEquivariantChainMap
      (lowerLevel (ZMod 2) ((lowerOutput hd σ).spinGenerators s) f.levels)
      (pathDifferential (D := triple σ.toTripleData hd) (a := 2) (b := 1) 0 f
        ((lowerOutput hd σ).spinGenerators s) σ.output)
      n'.chainU n'.chainDifferential (relabel (ZMod 2) f.levels e) :=
    isEquivariantChainMap_relabel e fun v w k => FurtherTheory.Naturality.levelCount_eq
      (isTransport_lowerOutput hd σ) σ.isNearlySymmetric.2.1 n'.mem_generic.1.1 (he v) (he w) k
  exact ⟨relabel (ZMod 2) f.levels e ∘ₗ φ, fun {_ θ K} hQ hθ hK =>
    (congrArg (n.AreHomotopic n' _) (hσ K θ)).mpr <|
      (hφ.areHomotopicAt
        (h₀ ▸ h₂ ▸ H.product_lower (tripleData _ hd) (by simp) (by simp) h20) hP hR
        (isLowerMap_leftProduct h20 h01 hK hθ hQ)).comp_left hrel⟩

/-- **The chain maps of a change of the lower circles are the counts of regular triangles**, up to
homotopy, whatever the regular data: the path on the pair of the two related families, the cycle
that represents the top generator and the family over the triangle. -/
theorem isLowerChainMap_iff_of_regular {J₂ θ K}
    (hJ : (tripleData σ.toTripleData hd).IsRegularPath 3 2 0 (by decide) J₂)
    (hθ : IsTopGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint J₂ θ)
    (hK : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (trianglePaths (2 : Fin 3) 1 J₂ n.path σ.output) 2 0 1 K)
    (φ : n.Chains →ₗ[ZMod 2] n'.Chains) :
    IsLowerChainMap n n' σ φ ↔
      n.AreHomotopic n' φ (levelMap (σ.coefficient K θ) f.levels) := by
  obtain ⟨φ₀, h₀⟩ := exists_areHomotopic_lower hd σ
  have key {ψ} (hψ : IsLowerChainMap n n' σ ψ) :
      n.AreHomotopic n' ψ (levelMap (σ.coefficient K θ) f.levels) := by
    obtain ⟨J, η, L, hJ', hη, hL, h⟩ := exists_lowerTriangles hd hψ
    exact (h.trans (h₀ hJ' hη hL).symm).trans (h₀ hJ hθ hK)
  refine ⟨key, fun h => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := exists_isLowerChainMap σ
  have e := h.trans (key hψ).symm
  obtain ⟨G, hG, hG', hJ⟩ := hψ
  refine ⟨G, hG, hG', fun J hJG => ⟨(hJ J hJG).1, fun η hη T hT => ?_⟩⟩
  obtain ⟨hne, F, hF, hF', hK⟩ := (hJ J hJG).2 η hη T hT
  exact ⟨hne, F, hF, hF', fun K hKF => e.trans (hK K hKF)⟩

end Lower

end FurtherProofs.FloerNaturality
