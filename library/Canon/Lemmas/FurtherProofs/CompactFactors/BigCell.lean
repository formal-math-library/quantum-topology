/-
The big cell of the complexification of a simply connected compact Lie group.
-/
import Canon.Lemmas.Lie.CompactStrata.Exists
import Canon.Lemmas.FurtherProofs.BasicBundle.Disc
import Canon.Lemmas.FurtherProofs.BasicBundle.FamilyLine
import Canon.Lemmas.FurtherProofs.BasicBundle.Reductive
import Canon.Lemmas.FurtherProofs.CompactFactors.CellDatum
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Model

/-!
# The complexification of a simply connected compact Lie group

The complexification is a connected reductive group with a big cell and a simply connected root
datum, so two bundles under it on a curve are members of a family over the affine line.

## Main results

* `FurtherProofs.CompactFactors.exists_cellDatum_of_isComplexification`: the big cell.
* `FurtherProofs.CompactFactors.isReductive_of_isComplexification`
* `FurtherProofs.CompactFactors.exists_family_line_of_isComplexification`: lines of bundles.
-/

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra StackVerlinde.Bridge
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)
open scoped ContDiff Manifold TensorProduct

namespace FurtherProofs.CompactFactors

/-- Every place of a curve is the place of a rational point. -/
theorem exists_ratPlace_eq {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
    (y : CurveField.Complex.Surface (RationalFunctions X)) : ∃ x, ratPlace x = y := by
  let p := pointEquiv X y
  let x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X := Over.homMk p.1 (p.2.trans (by simp))
  exact ⟨x, (CurveBridge.placeEquiv X.hom).symm.injective <| Subtype.ext <|
    (closedPoint_ratPlace x).trans <| (congrArg x.left
      (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)).trans (basePoint_pointEquiv y)⟩

/-- An open set that contains all closed points but one is the complement of that point. -/
theorem eq_puncture {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
    {x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X} {U : X.left.Opens}
    (hU : ∀ y : CurveField.Complex.Surface (RationalFunctions X),
      (closedPoint y : X.left) ∈ U ↔ y ≠ ratPlace x) : U = puncture x := by
  have h (y) : (closedPoint y : X.left) ∈ U ↔ (closedPoint y : X.left) ∈ puncture x :=
    (hU y).trans (closedPoint_mem_puncture_iff x).symm
  obtain ⟨w, hw⟩ := exists_ne (ratPlace x)
  have hη {V : X.left.Opens} (hV : (closedPoint w : X.left) ∈ V) : genericPoint X.left ∈ V :=
    ((genericPoint_spec X.left).mem_open_set_iff V.2).2 (by simpa using ⟨_, hV⟩)
  refine TopologicalSpace.Opens.ext (Set.ext fun z ↦ ?_)
  rcases CurveBridge.eq_genericPoint_or_isClosed X.hom z with rfl | hz
  · exact iff_of_true (hη ((hU w).2 hw)) (hη ((h w).1 ((hU w).2 hw)))
  · have hc : closedPoint (CurveBridge.placeEquiv X.hom ⟨z, hz⟩) = ⟨z, hz⟩ :=
      (CurveBridge.placeEquiv X.hom).symm_apply_apply _
    have := h (CurveBridge.placeEquiv X.hom ⟨z, hz⟩)
    rwa [hc] at this

section Form

variable {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace K] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  (hK : LieAlgebra.IsKilling.IsSimplyConnectedCompactForm
    (K.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ) {G : Type*} [Group G]
  [TopologicalSpace G] (e : G ≃ₜ* K) {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Algebra.FiniteType ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)

include hK e hι

/-- The complexification of a simply connected compact form has a big cell. -/
theorem exists_cellDatum_of_isSimplyConnectedCompactForm :
    IsDomain A ∧ LieAlgebra.IsKilling ℂ (PointDerivation ℂ A) ∧
      ∃ (I : Type) (N : ℕ) (D : CellDatum ℂ A I (Fin N → ℤ) (Fin N → ℤ)),
        Submodule.span ℤ (Set.range D.P.coroot) = ⊤ := by
  classical
  obtain ⟨H, hH, b, F, τ₀, -, hF, hτ₀⟩ := LieStrata.exists_isCompactFrame hK
  obtain ⟨h, θ, D, hD, -⟩ := exists_cellDatum_of_base hK e hι b
    (Fintype.equivFin b.support).symm fun a ha ↦ by
      have h : LieStrata.cartanVec F (Pi.single ⟨a, ha⟩ 1) = F.h ⟨a, ha⟩ := by
        simp [LieStrata.cartanVec, Pi.single_apply]
      have h' := hτ₀.torusDir_mem (Pi.single ⟨a, ha⟩ 1)
      rwa [LieStrata.torusDir, map_smul, h, hF] at h'
  exact ⟨h, LieAlgebra.isKilling_of_equiv θ, _, _, D, hD⟩

end Form

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type}
  [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] [ChartedSpace E G]
  [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] {A : Type} [CommRing A]
  [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  (hι : IsComplexification ι)

include E hι

/-- **The big cell** of the complexification of a simply connected compact group. -/
theorem exists_cellDatum_of_isComplexification :
    IsDomain A ∧ LieAlgebra.IsKilling ℂ (PointDerivation ℂ A) ∧
      ∃ (I : Type) (N : ℕ) (D : CellDatum ℂ A I (Fin N → ℤ) (Fin N → ℤ)),
        Submodule.span ℤ (Set.range D.P.coroot) = ⊤ := by
  have := LowDimensionalTopology.isKilling_complexifiedLieAlgebra (E := E) (G := G)
  have : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨n, K, _, e, -, φ, -, hK, -⟩ := VerlindeVolume.exists_complexifiedModel E G
  exact exists_cellDatum_of_isSimplyConnectedCompactForm hK e hι

/-- **The complexification** of a simply connected compact group is connected and reductive. -/
theorem isReductive_of_isComplexification : IsDomain A ∧ IsReductive ℂ A := by
  obtain ⟨h, h', -⟩ := exists_cellDatum_of_isComplexification E hι
  exact ⟨h, isReductive_of_isKilling⟩

/-- **Two bundles lie on a line**: they are members of a family over the affine line. -/
theorem exists_family_line_of_isComplexification {X : Over (Spec (CommRingCat.of ℂ))}
    [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
    {y : CurveField.Complex.Surface (RationalFunctions X)}
    (hC : ∀ x : CurveField.Complex.Surface (RationalFunctions X),
      (closedPoint x : X.left) ∈ C.U₀ ↔ x ≠ y) (T T' : TwoChartTorsor A C.toTwoChartCurve ℂ) :
    ∃ F : TwoChartTorsor A C.toTwoChartCurve (Polynomial ℂ),
      Nonempty (TwoChartTorsor.Hom (Polynomial.aeval (0 : ℂ)) F T) ∧
        Nonempty (TwoChartTorsor.Hom (Polynomial.aeval (1 : ℂ)) F T') := by
  obtain ⟨h, h', I, N, D, hD⟩ := exists_cellDatum_of_isComplexification E hι
  obtain ⟨x, rfl⟩ := exists_ratPlace_eq y
  obtain ⟨t, ht⟩ := exists_isUniformizerAt x
  obtain ⟨d, -⟩ := exists_disc ht (eq_puncture hC)
  exact D.exists_family_line d hD T T'

end FurtherProofs.CompactFactors
