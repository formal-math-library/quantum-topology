/-
The state sums with holonomies of a lens space for its two orientations.
-/
import Canon.Bridge.Proofs.Export.Manifold.TriangulatedLinks
import Canon.Lemmas.SharedLemmasB.TrivialHolonomy
import Canon.Lemmas.FurtherTheory.DefectTQFT.LensValue
import Canon.Lemmas.FurtherTheory.DijkgraafWitten.LensSpace
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists
import Canon.Lemmas.HQFT.DualSkeleton.Comparison
import Canon.Lemmas.TensorCat.VecG.RepresentativeFamily
import Canon.Lemmas.Triangulation.FundamentalOrientation

/-!
# The orientation in the state sum with holonomies

For a target with trivial fundamental group the state sum with holonomies of a closed oriented
3-manifold is the invariant of Barrett and Westbury of the opposite orientation.  For the vector
spaces graded by the cyclic group of order four and twisted by a cocycle, the lens space `L(4, 1)`
has the value `(1 - i) / 2`, and `(1 + i) / 2` with the opposite orientation.  So the state sum with
holonomies and the state sum on skeletons differ for one orientation of a manifold: they agree for
opposite orientations, by `HQFT.isGradedStateSum_iff_skeletonSum`.

## Main results

* `HQFT.LensFourOne.isGradedStateSum_iff`, `HQFT.LensFourOne.isGradedStateSum_neg_iff`: the
  values of the lens space for its two orientations.
* `HQFT.exists_isGradedStateSum_not_isSkeletonSum`: the state sum with holonomies is not the state
  sum on skeletons for the same orientation.
-/

open CategoryTheory TensorCat FurtherTheory.LensFourOne FiniteGauge Manifold3 groupCohomology
open scoped Manifold

noncomputable section

namespace HQFT

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

variable {G : Type} [Group G] [Subsingleton G] {X : Type} [TopologicalSpace X] {x : X}

namespace LensFourOne

/-- The orientation of the lens space `L(4, 1)`. -/
abbrev orientation : Manifold.Orientation (𝓡 3) Lens :=
  SphereQuotient.orientation Quaternion.quarterSubgroup

/-- The state sum of Dijkgraaf and Witten of the lens space `L(4, 1)`. -/
theorem dijkgraafWitten_eq {T : TriangulationB Lens} (oT : T.Orientation 3)
    (h : Manifold.IsFundamentalCycle orientation oT.singularChain) :
    T.dijkgraafWitten oT cocycle = (1 + Complex.I) / 2 := by
  rw [dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ T oT isMulCocycle₃_cocycle]
  exact (isDijkgraafWittenInvariant₃_iff _).1
    (isDijkgraafWittenInvariant_twistedPartitionFunction_of_chartedSpace isMulCocycle₃_cocycle
      orientation oT h)

/-- The grading of the vector spaces graded by the cyclic group of order four and twisted by a
cocycle, over a trivial group. -/
abbrev grading (G : Type) [Group G] :
    Grading G (VecG ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle)) :=
  VecG.gradingOfHom (1 : Multiplicative (ZMod 4) →* G)

/-- The state sum with holonomies of a triangulation of the lens space. -/
theorem gradedStateSum_eq {T : TriangulationB Lens} (oT : T.Orientation 3)
    (h : Manifold.IsFundamentalCycle orientation oT.singularChain)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (hγ : (grading G).IsGFusion ℂ) {n : G → ℕ} {S : ∀ a, Fin (n a) → _}
    (hS : ∀ a, (grading G).IsRepresentativeSimples ℂ a (S a))
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    gradedStateSum ℂ n S (fun a i => (hS a).end_scalar i) T oT α = (1 - Complex.I) / 2 ∧
      gradedStateSum ℂ n S (fun a i => (hS a).end_scalar i) T oT.negSigns α =
        (1 + Complex.I) / 2 := by
  have hJ (Y : VecG ℂ (mulCocycles₃.reverseInv cocycle isMulCocycle₃_cocycle))
      (hY : IsSimpleObject ℂ Y) : ∃! a : {Y : VecG ℂ _ // IsSimpleObject ℂ Y},
        a ∈ Set.range (fun g : Multiplicative (ZMod 4) => (⟨VecG.single ℂ _ g,
          VecG.isSimpleObject_single g⟩ : {Y : VecG ℂ _ // IsSimpleObject ℂ Y})) ∧
        Nonempty (Y ≅ a.1) := by
    obtain ⟨g, hg, hu⟩ := VecG.existsUnique_iso_single hY
    refine ⟨⟨VecG.single ℂ _ g, VecG.isSimpleObject_single g⟩, ⟨⟨g, rfl⟩, hg⟩, ?_⟩
    rintro _ ⟨⟨g', rfl⟩, hg'⟩
    rw [hu g' hg']
  refine ⟨?_, ?_⟩
  · rw [SharedLemmasB.TrivialHolonomy.gradedStateSum_eq_invariant hγ hS _ hJ T oT hK α,
      FurtherTheory.invariant_range_single cocycle isMulCocycle₃_cocycle hK _ hJ,
      TriangulationB.dijkgraafWitten_negSigns, dijkgraafWitten_eq oT h]
    rw [map_div₀, map_add, map_one, Complex.conj_I, Complex.conj_ofNat, ← sub_eq_add_neg]
  · rw [SharedLemmasB.TrivialHolonomy.gradedStateSum_eq_invariant hγ hS _ hJ T oT.negSigns hK α,
      FurtherTheory.invariant_range_single cocycle isMulCocycle₃_cocycle hK _ hJ,
      TriangulationB.Orientation.negSigns_negSigns, dijkgraafWitten_eq oT h]

/-- The lines represent the simple objects. -/
theorem exists_representatives (G : Type) [Group G] [Subsingleton G] :
    ∃ (n : G → ℕ) (S : ∀ a, Fin (n a) → VecG ℂ (mulCocycles₃.reverseInv cocycle
      isMulCocycle₃_cocycle)), (∀ a, (grading G).IsRepresentativeSimples ℂ a (S a)) ∧
        PivotalCategoryB.categoryDim ℂ (S 1) ≠ 0 := by
  let f : Fin 4 ≃ Multiplicative (ZMod 4) := (Fintype.equivFinOfCardEq (by simp)).symm
  let e' := fun a : G => (Equiv.subtypeUnivEquiv fun b : Multiplicative (ZMod 4) =>
    Subsingleton.elim ((1 : Multiplicative (ZMod 4) →* G) b) a).trans f.symm
  refine ⟨fun _ => 4, fun _ i => VecG.single ℂ _ (f i), fun a =>
    VecG.isRepresentativeSimples_fibre _ (fun b => ⟨1, Subsingleton.elim _ b⟩) a (e' a), ?_⟩
  simp [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype, VecG.scalarDim_eq]

/-- The lens space has the state sum with holonomies that all its triangulations have. -/
theorem isGradedStateSum_iff_eq (φ : FundamentalGroup.Concat X x ≃* G)
    (o : Manifold.Orientation (𝓡 3) Lens) (w : ℂ)
    (hw : ∀ (T : TriangulationB Lens) (oT : T.Orientation 3) (n : G → ℕ) (S : ∀ a, Fin (n a) → _)
      (hS : ∀ a, (grading G).IsRepresentativeSimples ℂ a (S a))
      (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G),
      T.complex.toPreAbstractSimplicialComplex.IsSingularManifold →
      Manifold.IsFundamentalCycle o oT.singularChain →
      gradedStateSum ℂ n S (fun a i => (hS a).end_scalar i) T oT α = w) (z : ℂ) :
    IsGradedStateSum ℂ (grading G) φ o (ContinuousMap.const Lens x) z ↔ z = w := by
  have := SphereQuotient.boundarylessManifold Quaternion.quarterSubgroup
  have hγ : (grading G).IsGFusion ℂ :=
    VecG.isGFusion_gradingOfHom _ fun b => ⟨1, Subsingleton.elim _ b⟩
  obtain ⟨n, S, hS, hdim⟩ := exists_representatives G
  obtain ⟨T, hT⟩ := FurtherTheory.SmoothTriangulation.exists_isOfClass_one (𝓡 3) Lens
  obtain ⟨oT, hoT⟩ := hT.exists_orientation_isFundamental o finrank_euclideanSpace_fin
  have hc := oT.isFundamentalCycle_singularChain_iff.2 hoT
  have : SecondCountableTopology Lens :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Lens
  have hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold :=
    Export.isSingularManifold_complex_of_manifold T
      (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        Canon.manifoldInterior_eq_univ_of_chartedSpace)
      (Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace)
  have hval : ∃ (T : TriangulationB Lens) (oT : T.Orientation 3) (g' : C(Lens, X))
      (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) (n : G → ℕ)
      (S : ∀ a, Fin (n a) → _) (hS : ∀ a, (grading G).IsRepresentativeSimples ℂ a (S a)),
      (grading G).IsGFusion ℂ ∧ PivotalCategoryB.categoryDim ℂ (S 1) ≠ 0 ∧
      T.complex.toPreAbstractSimplicialComplex.IsSingularManifold ∧
      Manifold.IsFundamentalCycle o oT.singularChain ∧
      (ContinuousMap.const Lens x).Homotopic g' ∧ HasEdgeHolonomy T g' φ α ∧
      w = gradedStateSum ℂ n S (fun a i => (hS a).end_scalar i) T oT α :=
    ⟨T, oT, ContinuousMap.const Lens x, fun _ => 1, n, S, hS, hγ, hdim, hK, hc, .refl _,
      fun e => ⟨Path.refl x, fun t => rfl, Subsingleton.elim _ _⟩, (hw T oT n S hS _ hK hc).symm⟩
  refine ⟨fun h => ((h w).1 hval).symm, ?_⟩
  rintro rfl z'
  refine ⟨?_, fun h => h ▸ hval⟩
  rintro ⟨T, oT, g', α, n, S, hS, -, -, hK, hc, -, -, rfl⟩
  exact hw T oT n S hS α hK hc

/-- **The state sum with holonomies of the lens space `L(4, 1)`.** -/
theorem isGradedStateSum_iff (φ : FundamentalGroup.Concat X x ≃* G) (z : ℂ) :
    IsGradedStateSum ℂ (grading G) φ orientation (ContinuousMap.const Lens x) z ↔
      z = (1 - Complex.I) / 2 :=
  isGradedStateSum_iff_eq φ _ _ (fun _ oT _ _ hS α hK hc => (gradedStateSum_eq oT hc hK
    (VecG.isGFusion_gradingOfHom _ fun b => ⟨1, Subsingleton.elim _ b⟩) hS α).1) z

/-- **The state sum with holonomies of the lens space `L(4, 1)` with the opposite orientation.** -/
theorem isGradedStateSum_neg_iff (φ : FundamentalGroup.Concat X x ≃* G) (z : ℂ) :
    IsGradedStateSum ℂ (grading G) φ (-orientation) (ContinuousMap.const Lens x) z ↔
      z = (1 + Complex.I) / 2 :=
  isGradedStateSum_iff_eq φ _ _ (fun _ oT _ _ hS α hK hc => by
    have h := hc.neg_orientation
    rw [Manifold.Orientation.neg_neg, ← TriangulationB.Orientation.singularChain_negSigns] at h
    have h' := (gradedStateSum_eq oT.negSigns h hK
      (VecG.isGFusion_gradingOfHom _ fun b => ⟨1, Subsingleton.elim _ b⟩) hS α).2
    rwa [TriangulationB.Orientation.negSigns_negSigns] at h') z

end LensFourOne

open LensFourOne in
/-- **The state sum with holonomies is not the state sum on skeletons for the same orientation.**
The two differ for the lens space `L(4, 1)`. -/
theorem exists_isGradedStateSum_not_isSkeletonSum (φ : FundamentalGroup.Concat X x ≃* G) :
    ∃ z : ℂ, IsGradedStateSum ℂ (grading G) φ orientation (ContinuousMap.const Lens x) z ∧
      ¬ IsSkeletonSum ℂ (grading G) φ orientation (ContinuousMap.const Lens x) z := by
  refine ⟨_, (isGradedStateSum_iff φ _).2 rfl, fun h => ?_⟩
  rw [← Manifold.Orientation.neg_neg orientation, ← isGradedStateSum_iff_skeletonSum,
    isGradedStateSum_neg_iff] at h
  have := congrArg Complex.im h
  norm_num at this

end HQFT

end
