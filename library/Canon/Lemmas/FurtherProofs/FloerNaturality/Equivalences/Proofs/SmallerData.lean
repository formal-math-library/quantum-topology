/-
Triangle maps with a top generator in a corner for data with a smaller open set.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ChangedData
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Naturality

/-!
# Smaller data

Structures that are nearly symmetric for some data are so for every smaller open set about the
diagonal with the same metric.  So the triangle maps with a top generator in a corner are such maps
for the smaller data.

## Main results

* `FurtherProofs.FloerNaturality.IsUpperMap.of_subset`,
  `FurtherProofs.FloerNaturality.IsLowerMap.of_subset`: the maps.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ Δ' : MultiAnalyticData D} (hg : Δ'.metric = Δ.metric)
  (hV : Δ'.nearDiagonal ⊆ Δ.nearDiagonal) [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin D.k} {f : Flavour}
  {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {P Q R : D.PathOn}
include hg hV

/-- Regular paths are regular for smaller data. -/
theorem isRegularPath_of_subset (h : Δ.IsRegularPath 3 i j hij P) : Δ'.IsRegularPath 3 i j hij P :=
  isRegularPath_of_isNearlySymmetricPathFor h
    (hg ▸ FarFloer.Sutured.isNearlySymmetricPathFor_mono Δ'.data_conditions.2.1 hV h.path)

/-- Regular families are regular for smaller data. -/
theorem isRegularFamily_of_subset {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    (hP : Δ.IsRegularPath 3 i j hij (J i j)) (hQ : Δ.IsRegularPath 3 j l hjl (J j l))
    (hR : Δ.IsRegularPath 3 i l hil (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K) :
    Δ'.IsRegularFamily 3 J i j l K :=
  ⟨hK.1, hK.2.imp fun _ hT => ⟨hT.1, isTriangleFamily_of_subset
    (isTriangleData Δ' i j l (isRegularPath_of_subset hg hV hP).path
      (isRegularPath_of_subset hg hV hQ).path (isRegularPath_of_subset hg hV hR).path) hV
    (hg ▸ hT.2)⟩⟩

/-- Counts of triangles are such counts for smaller data. -/
theorem IsTriangleCount.of_subset {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)}
    {S₃ : Set (D.Generator i l)}
    {c : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}
    {J : Fin N → Fin N → D.PathOn} (hP : Δ.IsRegularPath 3 i j hij (J i j))
    (hQ : Δ.IsRegularPath 3 j l hjl (J j l)) (hR : Δ.IsRegularPath 3 i l hil (J i l))
    (hc : IsTriangleCount Δ 3 m J S₁ S₂ S₃ c) : IsTriangleCount Δ' 3 m J S₁ S₂ S₃ c := fun b =>
  (hc b).imp fun _ hK => ⟨isRegularFamily_of_subset hg hV hP hQ hR hK.1, hK.2⟩

/-- Maps with a top generator at the second vertex are such maps for smaller data. -/
theorem IsUpperMap.of_subset {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hφ : IsUpperMap Δ m f hjl P R φ) : IsUpperMap Δ' m f hjl P R φ := by
  obtain ⟨Q, θ, c, hQ, hθ, hc, rfl⟩ := hφ
  exact ⟨Q, θ, c, isRegularPath_of_subset hg hV hQ, hθ, hc.of_subset hg hV
    (by rwa [trianglePaths_fst _ _ _ hjl]) (by rwa [trianglePaths_snd _ _ _ hij])
    (by rwa [trianglePaths_top]), rfl⟩

/-- Maps with a top generator at the first vertex are such maps for smaller data. -/
theorem IsLowerMap.of_subset {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    {φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hQ : Δ.IsRegularPath 3 j l hjl Q) (hR : Δ.IsRegularPath 3 i l hil R)
    (hφ : IsLowerMap Δ m f hij Q R φ) : IsLowerMap Δ' m f hij Q R φ := by
  obtain ⟨P, θ, c, hP, hθ, hc, rfl⟩ := hφ
  exact ⟨P, θ, c, isRegularPath_of_subset hg hV hP, hθ, hc.of_subset hg hV
    (by rwa [trianglePaths_fst _ _ _ hjl]) (by rwa [trianglePaths_snd _ _ _ hij])
    (by rwa [trianglePaths_top]), rfl⟩

end FurtherProofs.FloerNaturality
