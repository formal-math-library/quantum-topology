/-
Finite volume of complete hyperbolic 3-manifolds.
-/
import Canon.Lemmas.Hyperbolic.FiniteVolumeQuotient
import Canon.Lemmas.Hyperbolic.Rigidity.Structure.DeckGroup

/-!
# Complete hyperbolic 3-manifolds of finite volume

The hyperbolic manifold of a complete hyperbolic structure, a quotient of hyperbolic 3-space, has
finite volume exactly when the volume of the structure, the volume of a fundamental domain, is
finite.

## Main results

* `Hyperbolic.CompleteStructure.isCompleteOfFiniteVolume_of_volume_lt_top`
* `Hyperbolic.CompleteStructure.hasFiniteVolume_ofCovering_iff`
-/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  (S : CompleteStructure X)

/-- The manifold of a complete hyperbolic structure of finite volume is complete of finite
volume. -/
theorem isCompleteOfFiniteVolume_of_volume_lt_top (h : S.volume < ⊤) :
    (ManifoldStructure.ofCovering S.isIsometricCovering_proj).IsCompleteOfFiniteVolume := by
  obtain ⟨F, hFm, hF, -, -⟩ := S.exists_fundamentalDomain MeasurableSet.univ fun p =>
    ⟨1, S.Γ.one_mem, mem_univ _⟩
  refine S.isCompleteOfFiniteVolume_ofCovering hFm (lt_of_le_of_lt ?_ h) fun p => ?_
  · refine le_iSup₂ (f := fun (B : Set UpperHalfSpace) (_ : B ∈ {B : Set UpperHalfSpace |
      MeasurableSet B ∧ ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' B) B}) => MeasureTheory.volume B) F
      ⟨hFm, fun g hg hne => disjoint_left.2 ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hgy
    refine hne (congrArg Subtype.val ((hF y).unique (y₁ := (⟨g, hg⟩ : S.Γ)) (y₂ := 1) hgy ?_))
    rwa [one_smul]
  · obtain ⟨g, hg, -⟩ := hF p
    exact ⟨g, g.2, hg⟩

/-- The manifold of a complete hyperbolic structure has finite volume exactly when the volume of
the structure is finite. -/
theorem hasFiniteVolume_ofCovering_iff :
    (ManifoldStructure.ofCovering S.isIsometricCovering_proj).HasFiniteVolume ↔ S.volume < ⊤ := by
  refine ⟨fun hv => ?_, fun h => (S.isCompleteOfFiniteVolume_of_volume_lt_top h).2⟩
  let _ : MeasurableSpace (HalfSpaceModel 2) := borel _
  have : BorelSpace (HalfSpaceModel 2) := ⟨rfl⟩
  obtain ⟨V, hV, hle⟩ := ManifoldStructure.exists_measure_le_of_hasFiniteVolume (n := 2)
    S.isIsometricCovering_proj hv
  refine lt_of_le_of_lt (iSup₂_le fun B hB => ?_) hV.lt_top
  rw [UpperHalfSpace.volume_eq_euclideanHausdorffMeasure,
    ← upperHalfSpaceIsometryEquiv.isometry.euclideanHausdorffMeasure_image B]
  refine hle _ (upperHalfSpaceIsometryEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.2
    hB.1) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  have h' : S.proj x = S.proj y :=
    (congrArg S.proj (upperHalfSpaceIsometryEquiv.symm_apply_apply x)).symm.trans
      (h.trans (congrArg S.proj (upperHalfSpaceIsometryEquiv.symm_apply_apply y)))
  obtain ⟨g, hg⟩ := S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 h'
  replace hg : (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) y = x := hg
  have h1 : (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) = 1 := by
    by_contra hne
    exact disjoint_left.1 (hB.2 g g.2 hne) ⟨y, hy, hg⟩ hx
  rw [← hg, h1]
  rfl

end CompleteStructure

end Hyperbolic

end
