/-
Generic admissible paths of a Kähler submanifold have regular discs.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Target
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.EndBasis
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.FormSpan
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fredholm
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.KahlerForm
import Canon.Lemmas.FurtherProofs.SeidelSmith.TransverseIsotopy

/-!
# Regular discs in Kähler submanifolds

Let two closed Lagrangian submanifolds of a closed Kähler submanifold of a Hermitian vector space be
transverse, with finitely many common points.  Change an admissible path of almost complex
structures inside a relatively compact open set that contains the common points.  For a generic
change all discs that are not constant are regular.

## Main results

* `SeidelSmith.exists_isGδ_dense_isRegularDisc`: generic paths.
* `SeidelSmith.exists_isFloerPath_isRegularDisc`: there is a path with regular discs.
-/

open Set Filter Function HeegaardFloer FloerAnalysis EmbeddedKahler
open scoped Manifold ContDiff Topology ENNReal
open FloerAnalysis.TR (IsRegularDisc)

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {L₀ L₁ : Set E}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {U K : Set M} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℂ E] in
/-- An admissible path is compatible with the Kähler form. -/
theorem mem_compatiblePaths_of_isFloerPath (hJ : IsFloerPath ι J₀) (U : Set M) :
    J₀ ∈ compatiblePaths (kahlerForm ι) U J₀ := by
  refine ⟨(isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ.1).2,
    fun s hs x => ⟨⟨hJ.1.1 s hs x, fun v w => (hJ.2.1 s hs x v w).1, fun v => ?_⟩, fun _ => rfl⟩⟩
  by_cases hv : v = 0
  · simp [hv]
  · exact ((hJ.2.1 s hs x v v).2 hv).le

/-- **Generic regularity.**  For a generic admissible path that agrees with a given one outside an
open set containing the common points, the discs that are not constant are regular. -/
theorem exists_isGδ_dense_isRegularDisc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hι : IsKahlerEmbedding (d := d) ι) (hJ₀ : IsFloerPath ι J₀)
    (h₀ : HigherBord.IsSubmanifold d L₀) (h₁ : HigherBord.IsSubmanifold d L₁)
    (hL₀ : L₀ ⊆ range ι) (hL₁ : L₁ ⊆ range ι)
    (hi₀ : ∀ y ∈ L₀, ∀ v ∈ tangent L₀ y, ∀ w ∈ tangent L₀ y, symplecticForm v w = 0)
    (hi₁ : ∀ y ∈ L₁, ∀ v ∈ tangent L₁ y, ∀ w ∈ tangent L₁ y, symplecticForm v w = 0)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁) (hfin : (L₀ ∩ L₁).Finite)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) (hU : IsOpen U)
    (hLU : ι ⁻¹' (L₀ ∩ L₁) ⊆ U) (hK : IsCompact K) (hUK : U ⊆ K) :
    ∃ G : Set (compatiblePaths (kahlerForm ι) U J₀), IsGδ G ∧ Dense G ∧ ∀ J ∈ G,
      IsFloerPath ι J.1 ∧ ∀ x y u, IsDiscBetween (ι ⁻¹' L₀) (ι ⁻¹' L₁) J.1 x y u →
        (∃ z z', u z ≠ u z') → IsRegularDisc p J.1 (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y u := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hemb : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have : T2Space M := hemb.isEmbedding.t2Space
  have : SecondCountableTopology M := hemb.isEmbedding.secondCountableTopology
  have hT := isStraightPair_preimage hι h₀ h₁ hL₀ hL₁ ht
  have hΩ := isSmoothForm_kahlerForm hι
  have S := hΩ.isPathStock (U := U) (J₀ := J₀) (isTamingForm_kahlerForm hι)
    (fun x hx v hv w hw => hi₀ _ hx _ (differentialAt_mem_tangent hι hv) _
      (differentialAt_mem_tangent hι hw))
    (fun x hx v hv w hw => hi₁ _ hx _ (differentialAt_mem_tangent hι hv) _
      (differentialAt_mem_tangent hι hw))
  have hfred : ∀ J ∈ compatiblePaths (kahlerForm ι) U J₀,
      HasFredholmDiscs p (ι ⁻¹' L₀) (ι ⁻¹' L₁) J := fun J hJ =>
    hT.hasFredholmDiscs (S.isTamedPath J hJ) hp hp' (isAlmostComplexPath_complexStructurePath hι)
      fun z hz => hT.exists_isEndBasis (S.isTamedPath J hJ) hz
  have hinj := injective_mfderiv_of_isKahlerEmbedding hι
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  have T := hT.isStripTarget (e := e ∘ ι) (hc₀.preimage hemb.continuous)
    (hc₁.preimage hemb.continuous)
    (show (ι ⁻¹' (L₀ ∩ L₁)).Finite from hfin.preimage hemb.injective.injOn)
    (e.contDiff.contMDiff.comp hι.1.contMDiff) (e.toHomeomorph.isClosedEmbedding.comp hemb)
    fun x => by
      rw [mfderiv_comp x (e.differentiable _).mdifferentiableAt
        ((hι.1.contMDiff x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, e.fderiv]
      exact e.injective.comp (hinj x)
  have := baireSpace_compatiblePaths (Ω := kahlerForm ι) (U := U) (J₀ := J₀)
  have : FirstCountableTopology (compatiblePaths (kahlerForm ι) U J₀) :=
    firstCountableTopology_smoothPaths
  obtain ⟨G, hGδ, hGd, hG⟩ := S.exists_isGδ_dense hT hfred hp hp' T
    fun J hJ x y u hu hne => hΩ.hasSpanningDirections hT hU hLU hJ (S.isTamedPath J hJ)
      (hfred J hJ) hp hp' hu hne
  obtain ⟨K₀, hK₀, hstd⟩ := hJ₀.2.2.1
  refine ⟨G, hGδ, hGd, fun J hJ => ⟨⟨(S.isTamedPath _ J.2).1, fun s hs x v w => ?_, ⟨K₀ ∪ K,
    hK₀.union hK, fun s hs x hx => ?_⟩, hι⟩, hG J hJ⟩⟩
  · have h : IsCompatible (kahlerForm ι x) (GLUB.flatPath J.1 s x) := (J.2.2 s hs x).1
    exact ⟨h.form_map v w, h.pos (hΩ.skew x) (hΩ.nondegenerate x)⟩
  · rw [(J.2.2 s hs x).2 fun h => hx (Or.inr (hUK h))]
    exact hstd s hs x fun h => hx (Or.inl h)

/-- **Paths with regular discs.**  Two transverse compact graded Lagrangian submanifolds have an
admissible path for which the discs that are not constant are regular. -/
theorem exists_isFloerPath_isRegularDisc (hp : 2 < p) (hp' : p ≠ ⊤)
    (hι : IsKahlerEmbedding (d := d) ι) {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ}
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) :
    ∃ J, IsFloerPath (d := d) ι J ∧ ∀ x y u, IsDiscBetween (ι ⁻¹' L₀) (ι ⁻¹' L₁) J x y u →
      (∃ z z', u z ≠ u z') → IsRegularDisc p J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y u := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hemb : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have := hemb.locallyCompactSpace
  obtain ⟨K, hK, hsub⟩ := exists_compact_superset (hemb.isCompact_preimage (hc₀.inter hc₁))
  have hI := isFloerPath_complexStructurePath hι
  obtain ⟨G, -, hGd, hG⟩ := exists_isGδ_dense_isRegularDisc hp hp' hι hI h₀.2.1 h₁.2.1 h₀.1 h₁.1
    h₀.2.2.1 h₁.2.2.1 hc₀.isClosed hc₁.isClosed
    (finite_inter_of_transverse h₀.2.1 h₁.2.1 hc₀ hc₁ ht) ht isOpen_interior hsub hK
    interior_subset
  have : Nonempty (compatiblePaths (kahlerForm ι) (interior K) (complexStructurePath (d := d) M)) :=
    ⟨_, mem_compatiblePaths_of_isFloerPath hI _⟩
  obtain ⟨J, hJ⟩ := hGd.nonempty
  exact ⟨J.1, hG J hJ⟩

end SeidelSmith
