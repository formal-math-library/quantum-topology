/-
Cohomology with signs does not change along isotopies.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Grading
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CommonFrames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.GeneratorRatio
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.GeneratorSigns
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.JoinedComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SameCohomology
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SignedSuspension
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SphereFrames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SuspendedFrames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.TamedPairs
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Invariance

/-!
# Invariance of cohomology with signs

The suspension of a motion has a framing when the two submanifolds are stably framed.  Its complex
with signs then compares the complexes of the two ends, for all systems of orientations.

## Main results

* `SeidelSmith.HasIndices.lowersDegree`: signed numbers lower the degree.
* `SeidelSmith.IsExactMotion.sameSignedCohomology`: motions.
* `SeidelSmith.sameSignedCohomology_of_isGradedPath`: isotopies of products of spheres.
* `SeidelSmith.IsTamedStructure.signedInjection`: differentials with signs have square zero.
* `SeidelSmith.IsTamedStructure.sameSignedCohomology`: all systems have the same cohomology.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open EmbeddedKahler Function
open SeidelSmith.StripIndex (IsPhasedPair)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : M → E} {F F' : ℝ → M → M} {L₀ L₁ : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)} {deg : ℝ → M → ℤ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M] in
/-- If the indices of the discs are the differences of the degrees of their ends, the signed numbers
lower the degree. -/
theorem HasIndices.lowersDegree {Tα Tβ : Set M} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {deg : M → ℤ} (h : HasIndices J Tα Tβ deg) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hfin : (Tα ∩ Tβ).Finite) : LowersDegree J Tα Tβ deg :=
  ⟨hfin, fun o x y hne => by
    obtain ⟨O, hO⟩ := nonempty_iff_ne_empty.2 (mt (signedCount_eq_zero o) hne)
    exact eq_add_of_sub_eq' ((mem_rigidStrips_iff hJ h x.2 y.2).1 hO).1⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M] in
/-- The images of a closed simply connected subset under a motion are closed and simply
connected. -/
theorem IsExactMotion.isClosed_image_and (hF : IsExactMotion (d := d) ι F F' L₁) (hc : IsClosed L₁)
    [SimplyConnectedSpace L₁] (r : ℝ) :
    IsClosed (F r '' L₁) ∧ SimplyConnectedSpace (F r '' L₁) := by
  let φ : M ≃ₜ M := ⟨⟨F r, F' r, hF.leftInverse r, hF.rightInverse r⟩,
    (hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).continuous,
    (hF.contMDiff_inv.comp (contMDiff_const.prodMk contMDiff_id)).continuous⟩
  exact ⟨φ.isClosedMap _ hc, (φ.image L₁).symm.toHomotopyEquiv.simplyConnectedSpace⟩

/-- A framed suspension compares the cohomologies for all systems of orientations. -/
theorem signedInjection_of_framed_suspension (hA : IsSuspension J O A)
    (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (hi : HasIndices A (restingSet L₀) (movingSet F L₁) (suspendedDegree deg))
    (hlt : ∀ x y u, IsDiscBetween L₀ (F 0 '' L₁) (J 0) x y u → (∃ z z', u z ≠ u z') →
      deg 0 y < deg 0 x)
    (hF : IsExactMotion (d := d) ι F F' L₁) (hs₀ : IsStraightPair (d := d) L₀ (F 0 '' L₁))
    (hs₁ : IsStraightPair (d := d) L₀ (F 1 '' L₁))
    (h₀ : HasIndices (J 0) L₀ (F 0 '' L₁) (deg 0)) (h₁ : HasIndices (J 1) L₀ (F 1 '' L₁) (deg 1))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : M × PlanePair → W} {θ : W → W →L[ℝ] ℝ} {kα kβ : W → ℝ} {K : Set (M × PlanePair)}
    (hconf : IsConfinedPair (restingSet L₀) (movingSet F L₁) A e θ kα kβ K)
    (hAt : IsTamedPath (restingSet L₀) (movingSet F L₁) A)
    {f : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)} (hf : f.ExtendsLocally)
    (hι : IsKahlerEmbedding (d := d) ι) (hJ₀ : IsTamedPath L₀ (F 0 '' L₁) (J 0))
    (hJ₁ : IsTamedPath L₀ (F 1 '' L₁) (J 1))
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁) {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {g₀ : M → ℝ}
    {g : ℝ → M → ℝ} (hν₀ : IsPhasedPair ν L₀ (F 0 '' L₁) g₀ (g 0))
    (hν₁ : IsPhasedPair ν L₀ (F 1 '' L₁) g₀ (g 1)) [SimplyConnectedSpace L₀]
    [SimplyConnectedSpace L₁] (R : Type*) [CommRing R] :
    SignedInjection R (J 0) L₀ (F 0 '' L₁) (deg 0) (J 1) L₀ (F 1 '' L₁) (deg 1) := by
  obtain ⟨hi₀, _⟩ := hF.isClosed_image_and hc₁ 0
  obtain ⟨hi₁, _⟩ := hF.isClosed_image_and hc₁ 1
  obtain ⟨o⟩ := nonempty_coherentOrientation (P := {A}) hf fun J hJ => hJ ▸ hAt
  have hd := hconf.signedDifferential_comp_self (𝒥 := {A}) hi hf rfl o R
  have key := fun k => exists_injective_of_signed_suspension hA hO hi hlt h₀ h₁
    hconf.finite_inter (fun _ hp _ hq => hconf.finite_rigidStrips_of_hasIndices hi
      (isAlmostComplexPath_complexStructurePath_suspension hι) hp hq) (mem_singleton A) o R hd k
  refine ⟨⟨(key 0).choose⟩, fun o₀ => ⟨?_, fun o₁ k => ?_⟩⟩
  · obtain ⟨o₀', -, hz, -⟩ := key 0
    obtain ⟨f₀, hf₀⟩ := hs₀.exists_differsAtGenerators hc₀ hi₀ hJ₀ hν₀ o₀' o₀
    exact (nonempty_signedCohomology_equiv hf₀ R (deg 0) 0).2 hz
  · obtain ⟨o₀', o₁', hz, φ, hφ⟩ := key k
    obtain ⟨f₀, hf₀⟩ := hs₀.exists_differsAtGenerators hc₀ hi₀ hJ₀ hν₀ o₀ o₀'
    obtain ⟨f₁, hf₁⟩ := hs₁.exists_differsAtGenerators hc₀ hi₁ hJ₁ hν₁ o₁' o₁
    obtain ⟨⟨e₀⟩, -⟩ := nonempty_signedCohomology_equiv hf₀ R (deg 0) k
    obtain ⟨⟨e₁⟩, -⟩ := nonempty_signedCohomology_equiv hf₁ R (deg 1) k
    exact ⟨e₁.toLinearMap ∘ₗ φ ∘ₗ e₀.toLinearMap, e₁.injective.comp (hφ.comp e₀.injective)⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M] in
/-- The suspension of stably framed subsets has a framing. -/
theorem exists_framedTori_suspension [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M]
    (hι : IsKahlerEmbedding (d := d) ι) (hF : IsExactMotion (d := d) ι F F' L₁)
    (hs₀ : IsStraightPair (d := d) L₀ (F 0 '' L₁)) (hex : IsExactSubset (d := d) ι L₀)
    {gα gβ : M × PlanePair → ℝ} (hd : HasDegrees (d := d + (1 + 1)) (restingSet L₀)
      (movingSet F L₁) gα gβ (suspendedDegree deg))
    (hfin : (restingSet L₀ ∩ movingSet F L₁).Finite) (hf₀ : IsStablyFramed d (ι '' L₀))
    (hf₁ : IsStablyFramed d (ι '' L₁)) :
    ∃ f : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁), f.ExtendsLocally := by
  have hL : GLUB.IsFlattened (d := d) L₁ := by
    have h := isFlattened_preimage (g := F 0) (g' := F' 0)
      (hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      (hF.contMDiff_inv.comp (contMDiff_const.prodMk contMDiff_id)) (hF.leftInverse 0)
      (hF.rightInverse 0) hs₀.flattened_snd
    rwa [preimage_image_eq _ (hF.leftInverse 0).injective] at h
  obtain ⟨a, ha⟩ := exists_isTangentFrame_restingSet hι hs₀.flattened_fst
    (hex.inducedForm_eq_zero hι hs₀.flattened_fst) hf₀
  obtain ⟨b, hb⟩ := exists_isTangentFrame_movingSet hι hF hL hf₁
  refine exists_framedTori_of_isTangentFrame (by omega) ha hb hfin fun x hx => ?_
  obtain ⟨B, θ, h, -⟩ := hd x hx
  exact ⟨B, θ, h⟩

/-- Cohomology with signs embeds along a comparison. -/
theorem IsComparison.signedInjection {K : Set M} {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ}
    {g₀ : M → ℝ} {g : ℝ → M → ℝ} (hA : IsComparison J F L₀ L₁ deg A)
    (hF : IsExactMotion (d := d) ι F F' L₁) (hι : IsKahlerEmbedding (d := d) ι)
    (hJ : IsTamedFamily ι K J) (hs₀ : IsStraightPair (d := d) L₀ (F 0 '' L₁))
    (hs₁ : IsStraightPair (d := d) L₀ (F 1 '' L₁)) (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (hex : IsExactSubset (d := d) ι L₀) (hg : IsGradedMotion ν F L₀ L₁ g₀ g)
    (hf₀ : IsStablyFramed d (ι '' L₀)) (hf₁ : IsStablyFramed d (ι '' L₁)) [SimplyConnectedSpace L₀]
    [SimplyConnectedSpace L₁] (R : Type*) [CommRing R] :
    SignedInjection R (J 0) L₀ (F 0 '' L₁) (deg 0) (J 1) L₀ (F 1 '' L₁) (deg 1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨O, hAs, hO⟩ := hA.exists_isSuspension
  obtain ⟨W, _, _, _, e, θ, kα, kβ, K', hconf⟩ := hA.exists_isConfinedPair
  obtain ⟨gα, gβ, hdeg⟩ := hA.exists_hasDegrees
  obtain ⟨f, hf⟩ := exists_framedTori_suspension hι hF hs₀ hex hdeg hconf.finite_inter hf₀ hf₁
  exact signedInjection_of_framed_suspension hAs hO hA.hasIndices hA.degree_lt hF hs₀ hs₁
    hA.hasIndices_start hA.hasIndices_end hconf hA.isTamedPath hf hι
    (hJ.isTamedPath hF hι hex h01 hs₀) (hJ.isTamedPath hF hι hex h11 hs₁) hc₀ hc₁
    (hg.isPhasedPair 0 h01) (hg.isPhasedPair 1 h11) R

variable [FiniteDimensional ℂ E] {K : Set M} {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {T₀ T₁ : Set M} {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {g₀ : M → ℝ} {g : ℝ → M → ℝ}
  {deg₀ deg₁ : M → ℤ}

/-- Cohomology with signs embeds along a motion. -/
theorem IsExactMotion.signedInjection (hF : IsExactMotion (d := d) ι F F' L₁)
    (hι : IsKahlerEmbedding (d := d) ι) (hK : IsCompact K) (hJ : IsTamedFamily ι K J)
    (hJ₀ : J 0 = J₀) (hJ₁ : J 1 = J₁) (hT₀ : F 0 '' L₁ = T₀) (hT₁ : F 1 '' L₁ = T₁)
    (hs₀ : IsStraightPair (d := d) L₀ T₀) (hs₁ : IsStraightPair (d := d) L₀ T₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁) (hex : IsExactSubset (d := d) ι L₀)
    (hg : IsGradedMotion ν F L₀ L₁ g₀ g) (hd₀ : HasDegrees (d := d) L₀ T₀ g₀ (g 0) deg₀)
    (hd₁ : HasDegrees (d := d) L₀ T₁ g₀ (g 1) deg₁) (hr₀ : IsRegularFor J₀ L₀ T₀)
    (hr₁ : IsRegularFor J₁ L₀ T₁) (hf₀ : IsStablyFramed d (ι '' L₀))
    (hf₁ : IsStablyFramed d (ι '' L₁)) [SimplyConnectedSpace L₀] [SimplyConnectedSpace L₁]
    (R : Type*) [CommRing R] : SignedInjection R J₀ L₀ T₀ deg₀ J₁ L₀ T₁ deg₁ := by
  obtain ⟨deg, rfl, rfl⟩ : ∃ deg : ℝ → M → ℤ, deg 0 = deg₀ ∧ deg 1 = deg₁ :=
    ⟨fun r => if r = 0 then deg₀ else deg₁, if_pos rfl, if_neg one_ne_zero⟩
  subst hJ₀ hJ₁ hT₀ hT₁
  obtain ⟨A, hA⟩ := hF.exists_isComparison hι hK hJ hs₀ hs₁ hc₀ hc₁ hex hg hd₀ hd₁ hr₀ hr₁
  exact hA.signedInjection hF hι hJ hs₀ hs₁ hc₀.isClosed hc₁.isClosed hex hg hf₀ hf₁ R

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [FiniteDimensional ℂ E] in
/-- The signed numbers at the start of a motion lower the degree. -/
theorem IsExactMotion.lowersDegree (hF : IsExactMotion (d := d) ι F F' L₁)
    (hι : IsKahlerEmbedding (d := d) ι) (hJ : IsTamedFamily ι K J) (hJ₀ : J 0 = J₀)
    (hT₀ : F 0 '' L₁ = T₀) (hs₀ : IsStraightPair (d := d) L₀ T₀) (hc₀ : IsCompact L₀)
    (hc₁ : IsCompact L₁) (hex : IsExactSubset (d := d) ι L₀) (hg : IsGradedMotion ν F L₀ L₁ g₀ g)
    (hd₀ : HasDegrees (d := d) L₀ T₀ g₀ (g 0) deg₀) (hr₀ : IsRegularFor J₀ L₀ T₀)
    [SimplyConnectedSpace L₁] : LowersDegree J₀ L₀ T₀ deg₀ := by
  subst hJ₀ hT₀
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ht := hJ.isTamedPath hF hι hex h01 hs₀
  exact (hs₀.hasIndices ht (isAlmostComplexPath_complexStructurePath hι) (hg.isPhasedPair 0 h01) hd₀
    hr₀).lowersDegree ht.1 (hs₀.finite_inter (hc₀.inter_right
      (hF.isClosed_image_and hc₁.isClosed 0).1))

/-- **The cohomology with signs does not change along a motion.** -/
theorem IsExactMotion.sameSignedCohomology (hF : IsExactMotion (d := d) ι F F' L₁)
    (hι : IsKahlerEmbedding (d := d) ι) (hK : IsCompact K) (hJ : IsTamedFamily ι K J)
    (hJ₀ : J 0 = J₀) (hJ₁ : J 1 = J₁) (hT₀ : F 0 '' L₁ = T₀) (hT₁ : F 1 '' L₁ = T₁)
    (hs₀ : IsStraightPair (d := d) L₀ T₀) (hs₁ : IsStraightPair (d := d) L₀ T₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁) (hex : IsExactSubset (d := d) ι L₀)
    (hg : IsGradedMotion ν F L₀ L₁ g₀ g) (hd₀ : HasDegrees (d := d) L₀ T₀ g₀ (g 0) deg₀)
    (hd₁ : HasDegrees (d := d) L₀ T₁ g₀ (g 1) deg₁) (hr₀ : IsRegularFor J₀ L₀ T₀)
    (hr₁ : IsRegularFor J₁ L₀ T₁) (hf₀ : IsStablyFramed d (ι '' L₀))
    (hf₁ : IsStablyFramed d (ι '' L₁)) [SimplyConnectedSpace L₀] [SimplyConnectedSpace L₁]
    (R : Type*) [CommRing R] : SameSignedCohomology R J₀ L₀ T₀ deg₀ J₁ L₀ T₁ deg₁ 0 := by
  have hJ₀' : (fun r => J (1 - r)) 1 = J₀ := by simpa using hJ₀
  have hJ₁' : (fun r => J (1 - r)) 0 = J₁ := by simpa using hJ₁
  have hT₀' : (fun r => F (1 - r)) 1 '' L₁ = T₀ := by simpa using hT₀
  have hT₁' : (fun r => F (1 - r)) 0 '' L₁ = T₁ := by simpa using hT₁
  have hd₀' : HasDegrees (d := d) L₀ T₀ g₀ ((fun r => g (1 - r)) 1) deg₀ := by simpa using hd₀
  have hd₁' : HasDegrees (d := d) L₀ T₁ g₀ ((fun r => g (1 - r)) 0) deg₁ := by simpa using hd₁
  exact (hF.signedInjection hι hK hJ hJ₀ hJ₁ hT₀ hT₁ hs₀ hs₁ hc₀ hc₁ hex hg hd₀ hd₁ hr₀ hr₁ hf₀ hf₁
    ℤ).sameSignedCohomology (hF.reverse.signedInjection hι hK hJ.reverse hJ₁' hJ₀' hT₁' hT₀' hs₁ hs₀
      hc₀ hc₁ hex hg.reverse hd₁' hd₀' hr₁ hr₀ hf₀ hf₁ ℤ)
    (hF.lowersDegree hι hJ hJ₀ hT₀ hs₀ hc₀ hc₁ hex hg hd₀ hr₀)
    (hF.reverse.lowersDegree hι hJ.reverse hJ₁' hT₁' hs₁ hc₀ hc₁ hex hg.reverse hd₁' hr₁) R

section Isotopy

open FurtherTheory.SymplecticKhovanov

variable {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ : E → ℝ} {f : ℝ → E → E} {θ : E → ℝ → ℝ}

omit [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
/-- The preimage of a simply connected subset of the image is simply connected. -/
theorem simplyConnectedSpace_preimage (hι : Topology.IsEmbedding ι) {L : Set E} (h : L ⊆ range ι)
    [SimplyConnectedSpace L] : SimplyConnectedSpace (ι ⁻¹' L) := by
  have e := hι.homeomorphImage (ι ⁻¹' L)
  rw [image_preimage_eq_of_subset h] at e
  exact e.toHomotopyEquiv.simplyConnectedSpace

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M]
  [FiniteDimensional ℂ E] in
/-- A product of spheres is simply connected and stably framed. -/
theorem simplyConnected_preimage_of_isSpherePower (hι : Topology.IsEmbedding ι) {L : Set E}
    (h : L ⊆ range ι) {n : ℕ} (hL : SymplecticKhovanov.IsSpherePower n L) :
    SimplyConnectedSpace (ι ⁻¹' L) ∧ IsStablyFramed (2 * n) (ι '' (ι ⁻¹' L)) := by
  have := (simplyConnected_of_isSpherePower hL).1
  refine ⟨simplyConnectedSpace_preimage hι h, ?_⟩
  rw [image_preimage_eq_of_subset h]
  exact isStablyFramed_of_isSpherePower hL

omit [T2Space M] in
/-- **Floer cohomology with signs does not change** along isotopies of graded Lagrangian products of
spheres. -/
theorem sameSignedCohomology_of_isGradedPath {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {G : E → W} (hι : IsKahlerEmbedding (d := d) ι)
    (hY : IsRegularFibre G (range ι)) (hη : IsVolumeFormOn (range ι) η)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (hc₀ : IsCompact L₀)
    (hf : IsGradedPath η (fun _ => range ι) L₁ f θ) (hK : IsCompact K)
    (hJ₀ : IsTamedStructure ι K J₀) (hJ₁ : IsTamedStructure ι K J₁)
    (ht₀ : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥)
    (ht₁ : ∀ y ∈ L₀ ∩ f 1 '' L₁, tangent L₀ y ⊓ tangent (f 1 '' L₁) y = ⊥)
    (hr₀ : IsRegularFor J₀ (ι ⁻¹' L₀) (ι ⁻¹' L₁))
    (hr₁ : IsRegularFor J₁ (ι ⁻¹' L₀) (ι ⁻¹' (f 1 '' L₁)))
    (hd₀ : ∀ x, ι x ∈ L₀ → ι x ∈ L₁ → HasMaslovDegree (range ι) (ι x) (tangent L₀ (ι x))
      (θ₀ (ι x)) (tangent L₁ (ι x)) (θ (ι x) 0) (deg₀ x))
    (hd₁ : ∀ x, ι x ∈ L₀ → ∀ y ∈ L₁, f 1 y = ι x → HasMaslovDegree (range ι) (ι x)
      (tangent L₀ (ι x)) (θ₀ (ι x)) (tangent (f 1 '' L₁) (ι x)) (θ y 1) (deg₁ x))
    {n : ℕ} (hd : d = 2 * n) (hs₀ : SymplecticKhovanov.IsSpherePower n L₀)
    (hs₁ : SymplecticKhovanov.IsSpherePower n L₁) (R : Type*) [CommRing R] :
    SameSignedCohomology R J₀ (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg₀ J₁ (ι ⁻¹' L₀) (ι ⁻¹' (f 1 '' L₁)) deg₁
      0 := by
  subst hd
  have : T2Space M := hι.1.isEmbedding.t2Space
  obtain ⟨F, F', J, g, hF, hJ, hJ0, hJ1, hF0, hF1, hst₀, hst₁, hc, hc', hex, hg, hdeg₀, hdeg₁⟩ :=
    exists_isGradedMotion hι hY hη h₀ hc₀ hf hJ₀ hJ₁ ht₀ ht₁ hd₀ hd₁
  have hr : L₁ ⊆ range ι := fun y hy => by
    have h := hf.mapsTo 0 (left_mem_Icc.2 zero_le_one) hy
    rwa [hf.zero y hy] at h
  obtain ⟨_, hfr₀⟩ := simplyConnected_preimage_of_isSpherePower hι.1.isEmbedding h₀.1 hs₀
  obtain ⟨_, hfr₁⟩ := simplyConnected_preimage_of_isSpherePower hι.1.isEmbedding hr hs₁
  exact hF.sameSignedCohomology hι hK hJ hJ0 hJ1 hF0 hF1 hst₀ hst₁ hc hc' hex hg hdeg₀ hdeg₁ hr₀ hr₁
    hfr₀ hfr₁ R

omit [T2Space M] in
/-- Two simply connected, stably framed graded Lagrangian submanifolds have systems of orientations,
all with differentials of square zero and with the same cohomology. -/
theorem IsTamedStructure.signedInjection (hJ : IsTamedStructure ι K J₀) (hK : IsCompact K)
    (hι : IsKahlerEmbedding (d := d) ι) (hη : IsVolumeFormOn (range ι) η) {θ₁ : E → ℝ}
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥)
    (hr : IsRegularFor J₀ (ι ⁻¹' L₀) (ι ⁻¹' L₁))
    (hdeg : ∀ x, ι x ∈ L₀ → ι x ∈ L₁ → HasMaslovDegree (range ι) (ι x) (tangent L₀ (ι x))
      (θ₀ (ι x)) (tangent L₁ (ι x)) (θ₁ (ι x)) (deg₀ x)) [SimplyConnectedSpace L₀]
    [SimplyConnectedSpace L₁] (hf₀ : IsStablyFramed d L₀) (hf₁ : IsStablyFramed d L₁) (R : Type*)
    [CommRing R] :
    SignedInjection R J₀ (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg₀ J₀ (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg₀ := by
  have : T2Space M := hι.1.isEmbedding.t2Space
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨k, hk, hkL⟩ := isExactSubset_preimage hι h₁ hc₁.isClosed
  have hF : IsExactMotion (d := d) ι (fun _ => id) (fun _ => id) (ι ⁻¹' L₁) :=
    ⟨contMDiff_snd, contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ => k,
      hk.comp contMDiff_snd, fun _ _ => hkL⟩
  obtain ⟨J', hJ', h0, h1⟩ := exists_isTamedFamily hι hJ hJ
  have hst := isStraightPair_preimage hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 ht
  have hν := isPhasedPair_pullbackVolume hι hη h₀.2.2.2.2 h₁.2.2.2.2
  have hg : IsGradedMotion (pullbackVolume hι η) (fun _ => id) (ι ⁻¹' L₀) (ι ⁻¹' L₁) (θ₀ ∘ ι)
      fun _ => θ₁ ∘ ι := ⟨fun r _ => by rwa [image_id], hν.continuousOn_snd.comp
        continuousOn_snd fun q hq => hq.2⟩
  have hdeg' : HasDegrees (d := d) (ι ⁻¹' L₀) (ι ⁻¹' L₁) (θ₀ ∘ ι) (θ₁ ∘ ι) deg₀ := fun x hx =>
    exists_isEndBasis_of_hasMaslovDegree hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 hx (hdeg x hx.1 hx.2)
  have := simplyConnectedSpace_preimage hι.1.isEmbedding h₀.1
  have := simplyConnectedSpace_preimage hι.1.isEmbedding h₁.1
  exact hF.signedInjection hι hK hJ' h0 h1 (image_id _) (image_id _) hst hst
    ((hι.1.isEmbedding.isInducing.isCompact_preimage_iff h₀.1).2 hc₀)
    ((hι.1.isEmbedding.isInducing.isCompact_preimage_iff h₁.1).2 hc₁)
    (isExactSubset_preimage hι h₀ hc₀.isClosed) hg hdeg' hdeg' hr hr
    (by rwa [image_preimage_eq_of_subset h₀.1]) (by rwa [image_preimage_eq_of_subset h₁.1]) R

omit [T2Space M] in
/-- **All systems of orientations** of two graded Lagrangian products of spheres have the same
cohomology with signs. -/
theorem IsTamedStructure.sameSignedCohomology (hJ : IsTamedStructure ι K J₀) (hK : IsCompact K)
    (hι : IsKahlerEmbedding (d := d) ι) (hη : IsVolumeFormOn (range ι) η) {θ₁ : E → ℝ}
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥)
    (hr : IsRegularFor J₀ (ι ⁻¹' L₀) (ι ⁻¹' L₁))
    (hdeg : ∀ x, ι x ∈ L₀ → ι x ∈ L₁ → HasMaslovDegree (range ι) (ι x) (tangent L₀ (ι x))
      (θ₀ (ι x)) (tangent L₁ (ι x)) (θ₁ (ι x)) (deg₀ x)) {n : ℕ} (hd : d = 2 * n)
    (hs₀ : SymplecticKhovanov.IsSpherePower n L₀) (hs₁ : SymplecticKhovanov.IsSpherePower n L₁)
    (R : Type*) [CommRing R] :
    SameSignedCohomology R J₀ (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg₀ J₀ (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg₀ 0 := by
  subst hd
  have := (simplyConnected_of_isSpherePower hs₀).1
  have := (simplyConnected_of_isSpherePower hs₁).1
  have key := hJ.signedInjection hK hι hη h₀ h₁ hc₀ hc₁ ht hr hdeg
    (isStablyFramed_of_isSpherePower hs₀) (isStablyFramed_of_isSpherePower hs₁) ℤ
  have hT := hJ.isTamedPath_preimage hι h₀ h₁
  have hst := isStraightPair_preimage hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 ht
  have hl := (hst.hasIndices hT (isAlmostComplexPath_complexStructurePath hι)
    (isPhasedPair_pullbackVolume hι hη h₀.2.2.2.2 h₁.2.2.2.2) (fun x hx =>
      exists_isEndBasis_of_hasMaslovDegree hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 hx (hdeg x hx.1 hx.2))
    hr).lowersDegree hT.1 (hst.finite_inter
      ((hι.1.isEmbedding.isInducing.isCompact_preimage_iff (inter_subset_left.trans h₀.1)).2
        (hc₀.inter hc₁)))
  exact key.sameSignedCohomology key hl hl R

end Isotopy

end SeidelSmith
