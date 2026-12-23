/-
One path of almost complex structures is regular for finitely many pairs of Lagrangians.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Regular

/-!
# Regular paths for finitely many pairs

For a compact graded Lagrangian submanifold that is transverse to finitely many others there is one
admissible path of almost complex structures which is regular for all the pairs: for each pair
generic paths are.

## Main results

* `SymplecticKhovanov.exists_isFloerPath_isRegularFor`
-/

open EmbeddedKahler HeegaardFloer SeidelSmith Set
open scoped ContDiff ENNReal Manifold

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}

/-- **One path of structures is regular for finitely many pairs.** -/
theorem exists_isFloerPath_isRegularFor {I : Type*} [Finite I] {T : Set E} {X : I → Set E}
    {g : E → ℝ} {c : I → E → ℝ} (hι : IsKahlerEmbedding (d := d) ι)
    (hT : IsGradedLagrangian (range ι) η T g) (hTc : IsCompact T)
    (hX : ∀ i, IsGradedLagrangian (range ι) η (X i) (c i)) (hXc : ∀ i, IsCompact (X i))
    (ht : ∀ i, ∀ y ∈ T ∩ X i, tangent T y ⊓ tangent (X i) y = ⊥) :
    ∃ J, IsFloerPath (d := d) ι J ∧ ∀ i, IsRegularFor J (ι ⁻¹' T) (ι ⁻¹' X i) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hemb : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have := hemb.locallyCompactSpace
  have := hemb.isEmbedding.secondCountableTopology
  have hI := isFloerPath_complexStructurePath hι
  obtain _ | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty I
  · exact ⟨_, hI, isEmptyElim⟩
  obtain ⟨K, hK, hsub⟩ := exists_compact_superset (hemb.isCompact_preimage hTc)
  choose G hGδ hGd hG using fun i => exists_isGδ_dense_isRegularDisc hp hp' hι hI hT.2.1 (hX i).2.1
    hT.1 (hX i).1 hT.2.2.1 (hX i).2.2.1 hTc.isClosed (hXc i).isClosed
    (finite_inter_of_transverse hT.2.1 (hX i).2.1 hTc (hXc i) (ht i)) (ht i) isOpen_interior
    ((preimage_mono inter_subset_left).trans hsub) hK interior_subset
  have := baireSpace_compatiblePaths (Ω := kahlerForm ι) (U := interior K)
    (J₀ := complexStructurePath (d := d) M)
  have : Nonempty (compatiblePaths (kahlerForm ι) (interior K) (complexStructurePath (d := d) M)) :=
    ⟨_, mem_compatiblePaths_of_isFloerPath hI _⟩
  obtain ⟨J, hJ⟩ := (dense_iInter_of_Gδ hGδ hGd).nonempty
  have hJf := (hG i₀ J (mem_iInter.1 hJ i₀)).1
  exact ⟨J.1, hJf, fun i => IsStraightPair.isRegularFor
    (isStraightPair_preimage hι hT.2.1 (hX i).2.1 hT.1 (hX i).1 (ht i))
    (isTamedPath_of_isFloerPath hι hJf hT.2.2.1 (hX i).2.2.1) hI.1 hp hp'
    (hG i J (mem_iInter.1 hJ i)).2⟩

end SymplecticKhovanov
