/-
All cappings of an admissible diagram around a core have the same hat groups.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Diffeomorphism
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.LocalParameter
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.TranslateMaps
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.LocalCount
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Step
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.BaseSystems
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedDiffeomorphism
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FloerApplications.Sutured.Split.Proofs.OuterMoves
import Canon.Lemmas.FloerApplications.Sutured.Split.Proofs.SplitExists
import Canon.Lemmas.FloerTheory.SuturedCappings.Proofs.Bend
import Canon.Lemmas.FloerTheory.SuturedCappings.Proofs.Isotopic
import Canon.Lemmas.FloerTheory.SuturedCappings.Proofs.SplitCores

/-!
# The hat groups do not depend on the capping

A bend of the lower side leads, after an isotopy and a diffeomorphism, to an outer split
stabilisation, which serves all cappings around its core.  Every capping around a large enough
compact set is carried to one of these by the isotopy and the diffeomorphism.  So any two cappings
of an admissible diagram around a large compact set have the same hat groups.

## Main results

* `FarFloer.Sutured.isMoveRelation_hatGroups`: isotopies and diffeomorphisms keep the hat groups.
* `FarFloer.Sutured.exists_core_hasSameHatGroups`: cappings around a core have the same hat groups.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Sutured

noncomputable section

namespace FarFloer.Sutured

open Based in
/-- Diffeomorphisms, small translates and small fingers of based diagrams with one basepoint keep
the hat groups. -/
theorem isMoveRelation_hatGroups :
    Isotopy.IsMoveRelation HasSameHatGroups ∧
      Isotopy.IsTranslateInvariant (Isotopy.OneBasepoint HasSameHatGroups) ∧
      Isotopy.IsFingerInvariant (Isotopy.OneBasepoint HasSameHatGroups) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hsame : ∀ P : BasedDiagram, P.IsAdmissible → HasSameHatGroups P P := fun _ hP =>
    hasSameHatGroups_self hP
  have hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P := fun _ hP =>
    hasHatSquareZero hP
  have hR := isMoveRelation_hasSameHatGroups (hasSameHatGroups_of_isPointedDiffeomorphism hsame
    fun _ _ F hD t₀ => Beltrami.Deformation.eventually_hasSameHatGroups F t₀ hD)
  have hbase : ∀ {N : MultiDiagram 3} (Δ : MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 2 := fun Δ _ =>
    hasTamedTriangleBase_of_tamed Signs.hasTamedTriangleSystems Δ (by decide) (by decide)
      (by decide)
  exact ⟨hR, Isotopy.isTranslateInvariant_hasSameHatGroups hR hsq fun _ _ =>
      Isotopy.hasHatTranslateMaps_of_signedEnds hasHatSignedEnds fun _ Δ _ =>
        hasTamedTriangleBase_of_tamed Signs.hasTamedTriangleSystems Δ (by decide) (by decide)
          (by decide),
    isFingerInvariant_hasSameHatGroups hsame hsq fun _ _ _ _ _ _ _ _ _ hQ hwit hG W =>
      hasHatFingerMaps_of_signedEnds hbase hasHatSignedEnds hQ hwit hG W⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

open Based in
/-- **The hat groups do not depend on the capping.**  An admissible diagram with circles has a
compact core such that all cappings whose open pieces hold it have the same hat groups. -/
theorem exists_core_hasSameHatGroups (D : BalancedDiagram γ) [Nonempty D.Surface]
    (hD : D.IsAdmissible) (hs : 0 < D.size) :
    ∃ K₀ : Set D.Surface, IsCompact K₀ ∧ ∀ {K K' : Set D.Surface} (C : D.Capping K)
      (C' : D.Capping K'), K₀ ⊆ C.map.source → K₀ ⊆ C'.map.source →
        HasSameHatGroups (cappedDiagram C hs) (cappedDiagram C' hs) := by
  obtain ⟨P, _, _, _, _, ι, hι⟩ := Sutured.EndFlow.exists_interiorModel M
  obtain ⟨V, hV⟩ := exists_isBend_lowerSide hι D
  obtain ⟨E, D₁, D₂, hE, hiso, hD₁, hdiff, hst, -, -⟩ :=
    exists_isOuterStabilisation_of_isBend hι D hD hV
  obtain ⟨D₂', e, W, σ, τ, c, -, hD₂', hsplit, hW⟩ := hst.exists_isSplitStabilisation hD₁
  obtain ⟨e', -, -, -, -⟩ := hiso.exists_smoothCircleIsotopy
  obtain ⟨-, g, σ', τ', -, hsurf⟩ := hdiff.exists_surfaceIso
  have hneE : Nonempty E.Surface := ⟨e' (Classical.arbitrary _)⟩
  have hne₁ : Nonempty D₁.Surface := ⟨g (Classical.arbitrary _)⟩
  have : Nonempty D₂'.Surface := ⟨c⟩
  have hsE : 0 < E.size := hiso.1.symm ▸ hs
  have hs₁ : 0 < D₁.size := hsurf.size_eq ▸ hsE
  obtain ⟨K₁, hK₁, hsame⟩ :=
    exists_core_hasSameHatGroups_of_isSplitStabilisation hsplit hW hD₁ hD₂' hs₁
  obtain ⟨hR, htr, hfi⟩ := isMoveRelation_hatGroups
  obtain ⟨K₀, hK₀, hback⟩ := exists_capping_related_of_isIsotopy hR.oneBasepoint htr hfi
    hiso.symm hE hD (hK₁.image g.symm.continuous) hsE hs
  refine ⟨K₀, hK₀, fun {K K'} C C' hC hC' => ?_⟩
  have key : ∀ {K'' : Set D.Surface} (C'' : D.Capping K''), K₀ ⊆ C''.map.source →
      ∃ C₁ : D₁.Capping K₁,
        HasSameHatGroups (cappedDiagram C'' hs) (cappedDiagram C₁ hs₁) := fun C'' hC'' => by
    obtain ⟨CE, hCE⟩ := hback C'' hC''
    obtain ⟨C₁, f, hf⟩ :=
      exists_capped_transported hsurf (hK₁.image g.symm.continuous) CE Subset.rfl hsE hs₁
    exact ⟨C₁, hR.trans (hR.symm (hCE.2 rfl)) (hR.diffeomorphism f
      (isAdmissible_cappedDiagram CE hsE hE) (isAdmissible_cappedDiagram C₁ hs₁ hD₁) hf)⟩
  obtain ⟨C₁, h₁⟩ := key C hC
  obtain ⟨C₂, h₂⟩ := key C' hC'
  exact hR.trans (hR.trans h₁ (hsame C₁ C₂ C₁.subset_source C₂.subset_source)) (hR.symm h₂)

end FarFloer.Sutured

end
