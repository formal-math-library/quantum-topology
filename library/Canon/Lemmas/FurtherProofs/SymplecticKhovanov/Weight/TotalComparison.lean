/-
The comparison of a pair with itself, from the structure of the discs with poles.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Injection
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.OpenPart
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.Regular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedSigns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedSuspension
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ProductTarget

/-!
# The comparison of a pair with itself

The discs with poles lie in a suspension of a larger manifold, in which nothing moves.  Over the
manifold itself it is a comparison of the pair with itself, if the discs that leave the region of
rest are regular.

## Main results

* `SeidelSmith.IsConfinedMotion.isComparison_restrictPath`
-/

open EmbeddedKahler FloerAnalysis Function HeegaardFloer Set
open FloerAnalysis.TR (IsRegularDisc)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open SeidelSmith.StripIndex (IsPhasedPair)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Nonempty M]
  {ι : M → E} {L V K W W' : Set M} {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {gα gβ : M → ℝ} {deg : M → ℤ} {j : M → X}

/-- **The comparison of a pair with itself** that a structure on the suspension of a larger manifold
gives. -/
theorem IsConfinedMotion.isComparison_restrictPath
    (hW : IsConfinedMotion J (fun _ => id) L V W W') (hι : IsKahlerEmbedding (d := d) ι)
    (hJ : IsTamedFamily ι K J) (hs : IsStraightPair (d := d) L V) (hL : IsExactSubset (d := d) ι L)
    (hV : IsExactSubset (d := d) ι V) (hν : IsPhasedPair ν L V gα gβ)
    (hd : HasDegrees (d := d) L V gα gβ deg) (h₀ : IsRegularFor (J 0) L V)
    (h₁ : IsRegularFor (J 1) L V) (hj : IsChartExtension (Fin d → ℂ) j)
    (hX : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    {O : Set (X × PlanePair)} {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
    (hA : IsSheared (fun ζ => hj.extendPath (J (bend ζ))) O A)
    (hO : ∀ p ∈ O, p.1 ∈ j '' W' ∧ p.2 ∉ restRegion)
    (hreg : ∀ x y u,
      IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x y u →
        (∃ z, (u z).2 ∉ restRegion) → IsRegularDisc 4 A (restingSet (j '' L))
          (movingSet (fun _ => id) (j '' V)) x y u) :
    IsComparison J (fun _ => id) L V (fun _ => deg) (restrictPath (Prod.map j id) A) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have : T2Space M := hι.1.isEmbedding.t2Space
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hid (r : ℝ) : (fun _ : ℝ => (id : M → M)) r '' V = V := image_id V
  have hV' := hV
  obtain ⟨k, hk, hkV⟩ := hV
  have hF : IsExactMotion (d := d) ι (fun _ => id) (fun _ => id) V :=
    ⟨contMDiff_snd, contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ => k,
      hk.comp contMDiff_snd, fun _ _ => hkV⟩
  have hg : IsGradedMotion ν (fun _ => id) L V gα fun _ => gβ :=
    ⟨fun r _ => (hid r).symm ▸ hν, hν.continuousOn_snd.comp continuousOn_snd fun q hq => hq.2⟩
  have hs' (r : ℝ) : IsStraightPair (d := d) L ((fun _ : ℝ => (id : M → M)) r '' V) :=
    (hid r).symm ▸ hs
  have hd' (r : ℝ) : HasDegrees (d := d) L ((fun _ : ℝ => (id : M → M)) r '' V) gα gβ deg :=
    (hid r).symm ▸ hd
  have hr (r : ℝ) {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (h : IsRegularFor K L V) :
      IsRegularFor K L ((fun _ : ℝ => (id : M → M)) r '' V) := (hid r).symm ▸ h
  have hω := hL.inducedForm_eq_zero hι hs.flattened_fst
  -- the structure over the manifold
  have hK : IsSuspension J (Prod.map j id ⁻¹' O) (restrictPath (Prod.map j id) A) := hA.restrict
  have hKt := hK.isTamedPath hι hF hJ hω (hs' 0).flattened_snd
  have hT := isStraightPair_suspension hF (hs' 0) (hs' 1)
  have hI := isAlmostComplexPath_complexStructurePath hι
  have hI' := isAlmostComplexPath_complexStructurePath_suspension hι
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  have hi := hj'.isOpenEmbedding.injective
  have hJt (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : FloerAnalysis.Orientation.IsTamedPath L V (J r) :=
    (hJ.isTamedStructure r).isTamedPath hι hω (hV'.inducedForm_eq_zero hι hs.flattened_snd)
  have hpre (T : Set M) (S : Set PlanePair) :
      Prod.map j id ⁻¹' ((j '' T) ×ˢ S) = T ×ˢ S := by
    rw [preimage_prod_map_prod, preimage_image_eq _ hj.isOpenEmbedding.injective, preimage_id]
  have hreg' : IsRegularFor (restrictPath (Prod.map j id) A) (restingSet L)
      (movingSet (fun _ => id) V) := by
    refine SymplecticKhovanov.isRegularFor_of_comp hK (fun p hp => (hO _ hp).2) hF (hr 0 h₀)
      (hr 1 h₁) (j := ⟨Prod.map j id, hj'.isOpenEmbedding.continuous⟩) (hj'.isLocalDiffeomorph _)
      hi (fun _ => rfl) hj'.intertwinesPaths_restrictPath ?_ ?_ hT hKt hI'
      (SymplecticKhovanov.isStraightPair_planes (hj.isStraightPair_image hs))
      (hA.isTamedPath_extendPath hj fun ζ => hJt _ (bend_mem ζ)) ?_ (p := 4)
      (by norm_num) (by norm_num) hreg
    · exact hpre _ _
    · rw [SymplecticKhovanov.movingSet_id, SymplecticKhovanov.movingSet_id]
      exact hpre _ _
    · rw [complexStructurePath_prod]
      exact isAlmostComplexPath_prodPath hX isAlmostComplexPath_complexStructurePath_planePair
  obtain ⟨ν', gα', gβ', hg', hdeg⟩ := hg.exists_isPhasedPair hF
  have hd'' := hasDegrees_suspension (F := fun _ => id) (g := fun _ => gβ) (deg := fun _ => deg)
    hdeg (hd' 0) (hd' 1)
  have hi₀ := hs.hasIndices (hJt 0 h01) hI hν hd h₀
  have hi₁ := hs.hasIndices (hJt 1 h11) hI hν hd h₁
  exact ⟨⟨_, hK, fun p hp => (hO _ hp).2⟩, hKt, ⟨gα', gβ', hd''⟩,
    hT.hasIndices hKt hI' hg' hd'' hreg',
    hK.exists_isConfinedPair hι hF hJ hW
      (fun p hp => (hj.isOpenEmbedding.injective.mem_set_image).1 (hO _ hp).1) (hs' 0) (hs' 1) hL,
    (hid 0).symm ▸ hi₀, (hid 1).symm ▸ hi₁,
    (hid 0).symm ▸ fun _ _ _ hu hne => hs.degree_lt (hJt 0 h01) hp hp'
      (hi₀.hasRegularDiscs hI hs (hJt 0 h01) hp hp') hu hne⟩

end SeidelSmith
