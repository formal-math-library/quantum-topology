/-
The stabilisation map of a long neck and the continuation to the path of a vertex.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.LongNeck
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.SpinStructure
import Canon.Lemmas.FloerTheory.Naturality.StabilisationEdge
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.GenericPaths.VertexComplex

/-!
# The maps of a stabilisation with a long neck

For a vertex of the system of a based manifold and a stabilisation with a long neck there is exactly
one stabilisation map to the Floer group of the stretched path, and it is bijective.  From the
stretched path there are continuation maps to the path of any vertex on the stabilised diagram, and
they are bijective, although the discs of the stretched path are known for one `Spin^c` structure
only.

## Main results

* `FurtherTheory.FloerNaturality.existsUnique_isStabilisationMap_of_isLongNeck`.
* `FurtherTheory.FloerNaturality.bijective_stretchedContinuation` and
  `FurtherTheory.FloerNaturality.exists_bijective_stretchedContinuation`.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The discs of index one of a vertex are finitely many for each multiplicity. -/
theorem finite_levelDisc_vertex (n : FloerVertex X f s) (x y : n.diagram.spinGenerators s) (k : ℤ) :
    Finite (DiscLevels.LevelDisc n.diagram.lower n.diagram.upper n.diagram.basepoint n.path x.1 y.1
      k) := by
  by_cases hd : 0 < n.diagram.genus + 1 - 1
  · exact (FloerTheory.GenericPaths.levelInputs_of_mem' hd n.isAdmissible
      n.mem_generic).finite x.1 x.2
      y.1 y.2 k
  · -- in genus zero there are no discs of index one
    obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := n.diagram)
    have hsub : Subsingleton n.diagram.SymProduct := by
      have : IsEmpty (Fin (n.diagram.genus + 1 - 1)) := ⟨fun i => absurd i.2 (by omega)⟩
      exact SymmetricProductSpace.isQuotientMap_mk.surjective.subsingleton
    have : IsEmpty (DiscLevels.LevelDisc n.diagram.lower n.diagram.upper n.diagram.basepoint n.path
        x.1 y.1 k) := ⟨fun t => by
      obtain ⟨u, ⟨-, hw, hφ, -⟩, -⟩ := t.1.2.2
      obtain ⟨c, c', hne⟩ :=
        GLUA.exists_ne_of_isMaslovIndex ha hb hab x.1.2 t.1.1.2 one_ne_zero hw hφ
      exact hne (Subsingleton.elim _ _)⟩
    infer_instance

/-- **The stabilisation map of a long neck** is one map, and it is bijective. -/
theorem existsUnique_isStabilisationMap_of_isLongNeck (n : FloerVertex X f s)
    {K : StabilisationDatum n.diagram n.path} {ε : ℝ} {D' : AnalyticDiagram X.orientation}
    {J' : D'.StructurePath} (long : IsLongNeck K ε s J') :
    ∃ σ, IsStabilisationMap K ε f s D' J' σ ∧ Function.Bijective σ ∧
      ∀ σ', IsStabilisationMap K ε f s D' J' σ' → σ' = σ := by
  obtain ⟨hg, hε, h, hp⟩ := long.1
  obtain ⟨σ, hσ⟩ := FloerTheory.NaturalityStabilisation.exists_isStabilisationMap hg hp
    (fun _ _ => FurtherProofs.CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s)
    fun x hx y hy _ _ hxx hyy k => levelCount_eq_of_isLongNeck long hp hx hy hxx hyy
      (finite_levelDisc_vertex n ⟨x, hx⟩ ⟨y, hy⟩ k)
  exact ⟨σ.toLinearMap, hσ, σ.bijective, fun _ hσ' =>
    FloerTheory.NaturalityStabilisation.isStabilisationMap_unique hσ' hσ⟩

/-- The path of a vertex is regular in low index on all sets of generators. -/
theorem isLowRegular_vertex [Fact (1 ≤ (3 : ℝ≥0∞))] (n : FloerVertex X f s)
    (hd : 0 < n.diagram.genus + 1 - 1) (S : Set n.diagram.Generator) :
    IsLowRegular (D := AnalyticBridge.pointed n.diagram hd) 3 S n.path :=
  fun x _ y _ φ _ _ _ u hu ⟨z, z', hne⟩ =>
    (FloerTheory.GenericPaths.isRegular_of_mem hd n.mem_generic).2 x y φ u hu <| by
      by_contra h
      push Not at h
      exact hne ((h z).trans (h z').symm)

variable {n' : FloerVertex X f s} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {K : StabilisationDatum D J} {ε : ℝ} {J' : n'.diagram.StructurePath}
  (long : IsLongNeck K ε s J')

include long

/-- **Continuation maps from a stretched path are bijective**, for families whose strips between the
generators of the `Spin^c` structure are cut out transversally. -/
theorem bijective_stretchedContinuation {T : ℝ} {U L}
    (h : IsStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) n'.diagram.marked
      n'.diagram.nearDiagonal n'.diagram.metric U J' n'.path T L)
    (htr : ∀ x ∈ n'.diagram.spinGenerators s, ∀ y ∈ n'.diagram.spinGenerators s,
      ∀ φ : WhitneyClass (torus (range ∘ n'.diagram.lower)) (torus (range ∘ n'.diagram.upper))
        x.1 y.1, ∀ u ∈ continuationModuli 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) L
          (torus (range ∘ n'.diagram.lower)) (torus (range ∘ n'.diagram.upper)) x.1 y.1 φ,
        IsTransverseStrip L φ u)
    {c : n'.diagram.homology J' f (n'.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hc : InducesOnHomology (continuationChainMap n'.diagram f s L) c) : Function.Bijective c :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd : 0 < n'.diagram.genus + 1 - 1 := by have := long.1.1; omega
  bijective_spinContinuation n'.diagram hd n'.isAdmissible
    (isLowRegular_of_isLongNeck long hd (by norm_num) ENNReal.ofNat_ne_top)
    (isLowRegular_vertex n' hd _) h htr hc

/-- **Continuation maps from a stretched path exist**: there is a family over the strip with
transversally cut out moduli spaces, of which those of index zero between generators of the `Spin^c`
structure are finite, and it induces a bijection of Floer groups. -/
theorem exists_bijective_stretchedContinuation :
    ∃ (L : StripFamily 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) n'.diagram.SymProduct)
        (c : n'.diagram.homology J' f (n'.diagram.spinGenerators s) →ₗ[(ZMod 2)[X]]
          n'.floerGroup),
      IsStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) n'.diagram.marked
        n'.diagram.nearDiagonal n'.diagram.metric univ J' n'.path 1 L ∧
      IsTransverseStripFamily L (torus (range ∘ n'.diagram.lower))
        (torus (range ∘ n'.diagram.upper)) ∧
      (∀ x ∈ n'.diagram.spinGenerators s, ∀ (y : n'.diagram.Generator)
        (φ : WhitneyClass (torus (range ∘ n'.diagram.lower)) (torus (range ∘ n'.diagram.upper))
          x.1 y.1), HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ n'.diagram.lower)
            (range ∘ n'.diagram.upper) φ 0 →
          (continuationModuli 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) L
            (torus (range ∘ n'.diagram.lower)) (torus (range ∘ n'.diagram.upper)) x.1 y.1
              φ).Finite) ∧
      InducesOnHomology (continuationChainMap n'.diagram f s L) c ∧ Function.Bijective c :=
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd : 0 < n'.diagram.genus + 1 - 1 := by have := long.1.1; omega
  exists_bijective_spinContinuation n'.diagram hd n'.isAdmissible
    (isLowRegular_of_isLongNeck long hd (by norm_num) ENNReal.ofNat_ne_top)
    (isLowRegular_vertex n' hd _) long.2.1 n'.mem_generic.1

end FurtherTheory.FloerNaturality

end
