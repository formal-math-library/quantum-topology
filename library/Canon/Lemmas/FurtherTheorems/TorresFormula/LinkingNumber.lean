/-
Linking numbers of the components of a link in an oriented integral homology 3-sphere exist and are
unique.
-/
import Canon.Lemmas.Knot.MeridianInfiniteOrder
import Canon.Lemmas.FurtherTheorems.TorresFormula.OrientedTube
import Canon.FurtherTheorems.TorresFormula

/-!
# Linking numbers in homology spheres

## Main results

* `FurtherTheorems.TorresFormula.IsLinkingNumber.abelianizationCongr_linkingHomology`: the linking
  number does not depend on the tube.
* `FurtherTheorems.TorresFormula.existsUnique_isLinkingNumber`: existence and uniqueness.
-/

open scoped Manifold ContDiff
open Set

namespace FurtherTheorems.TorresFormula

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The linking number can be read from any tube that preserves orientation and any path. -/
theorem IsLinkingNumber.abelianizationCongr_linkingHomology {o : Manifold.Orientation (𝓡 3) M}
    {i j : Fin n} {l : ℤ} (hl : IsLinkingNumber o L i j l) (h : i ≠ j) {T : Knot.Tube L}
    (hT : T.PreservesOrientation o)
    (γ : Path (Manifold3.linkingBase L h) (T.framingBase i)) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).abelianizationCongr
      (Manifold3.linkingHomology L h) = T.meridianHomology i ^ l := by
  obtain ⟨hM, h', T', γ', hT', hl⟩ := hl
  have := hM.2.1
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : PathConnectedSpace ↥(range (L i))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i)
  let ε : Path (T'.framingBase i) (T.framingBase i) := PathConnectedSpace.somePath _ _
  rw [← abelianizationCongr_meridianHomology_eq hT hT' i ε, ← map_zpow,
    abelianizationCongr_mulEquivOfPath_eq γ (γ'.trans ε), abelianizationCongr_mulEquivOfPath_trans]
  exact congrArg _ hl

/-- In an oriented integral homology sphere the linking number of two different components of a link
exists and is unique. -/
theorem existsUnique_isLinkingNumber (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M n) {i j : Fin n} (h : i ≠ j) :
    ∃! l : ℤ, IsLinkingNumber o L i j l := by
  have := hM.2.1
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨T, hT⟩ := exists_tube_preservesOrientation L o
  have : PathConnectedSpace ↥(range (L i))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i)
  let γ : Path (Manifold3.linkingBase L h) (T.framingBase i) := PathConnectedSpace.somePath _ _
  obtain ⟨l, hl⟩ := T.exists_abelianization_eq_meridian_zpow_of_subsingleton_abelianization
    (fun x => (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv x).1 hM.2.2.2.2.2) i
    (T.meridianLoop i) (fun _ => rfl)
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).abelianizationCongr
      (Manifold3.linkingHomology L h))
  exact ⟨l, ⟨hM, h, T, γ, hT, hl⟩, fun l' hl' =>
    T.zpow_meridianHomology_injective_of_isIntegralHomologySphere hM o i
      ((hl'.abelianizationCongr_linkingHomology h hT γ).symm.trans hl)⟩

end FurtherTheorems.TorresFormula
