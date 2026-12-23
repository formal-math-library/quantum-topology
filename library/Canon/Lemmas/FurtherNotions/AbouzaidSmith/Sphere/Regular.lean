/-
The discs between two spheres in a quadric are cut out transversally.
-/
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.Kernel
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.AngleDegree
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.ConstantDisc

/-!
# Transversality of the discs over the bigon

The linearised equation along a disc over the bigon has at most two independent solutions, which is
its index.  So it is onto, and the derivative of the slope at the centre is an isomorphism from the
solutions to the complex numbers.

## Main results

* `FurtherNotions.AbouzaidSmith.Sphere.isRegularFor_spheres`: the discs are cut out transversally.
-/

open Set Metric Module EmbeddedKahler HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FurtherTheory.SymplecticKhovanov (IsExactPath)
open SymplecticKhovanov (Slice fibre fibreVolume symmetricPoints)
open SeidelSmith (rootValue lineCondition IsDiscBetween IsRegularFor)
open SeidelSmith.PointCondition (centre)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.AbouzaidSmith.Sphere

/-- The degrees of the poles. -/
def poleDegree (Q : Slice 1) : ℤ := if 0 < (entries Q).2.2.re then 0 else 2

theorem poleDegree_one : poleDegree (pole 1) = 0 := by simp [poleDegree, entries_pole]

theorem poleDegree_neg_one : poleDegree (pole (-1)) = 2 := by
  rw [poleDegree, entries_pole, if_neg (by norm_num)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * 1) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℂ) ∞ M] {ι : M → Slice 1}
  (hι : IsKahlerEmbedding (d := 2 * 1) ι)
  (hrange : range ι = fibre 1 fun k => (symmetricPoints 1 k : ℂ))
  (hM : IsExactPath (2 * 1) (fun _ => fibre 1 fun k => (symmetricPoints 1 k : ℂ)) roundSphere motion)
  {x y : M} {φ : WhitneyClass (ι ⁻¹' roundSphere) (ι ⁻¹' bentSphere) x y} {r : StripRep (2 * 1) M}
  {u : C(closedBall (0 : ℂ) 1, M)} {a : ℝ} {c : Circle}
include hι hrange hM

/-- **There are at most two independent solutions** along a disc over the bigon. -/
theorem not_linearIndependent_kernel (huc : ∀ z, ι (u z) = translate a (sphereDisc c) z)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (2 * 1) → ℂ) (complexStructurePath (d := 2 * 1) M) u)
    (hr : r.IsOver φ) (hmap : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q))
    (hlin : r.IsLinearization (complexStructurePath (d := 2 * 1) M))
    {ξ : Fin (2 + 1) → ℝ × ℝ → Fin (2 * 1) → ℂ} (hξ : ∀ i, ξ i ∈ stripSections (2 * 1) ∧
      r.operator (complexStructurePath (d := 2 * 1) M) (ξ i) = 0) : ¬ LinearIndependent ℝ ξ := by
  intro hli
  have hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x =>
      rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0 i j := contMDiff_rootValue hι 0
  let L : (ℝ × ℝ → Fin (2 * 1) → ℂ) →ₗ[ℝ] ℂ := ((lineCondition (fun x =>
    rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0) hv).form (r.map centre) ∘L
      r.frame centre).toLinearMap ∘ₗ LinearMap.proj centre
  let K : Submodule ℝ (ℝ × ℝ → Fin (2 * 1) → ℂ) :=
    (LinearMap.ker (isLinearMap_operator r (complexStructurePath (d := 2 * 1) M)).mk').map
      (sectionSubmodule (2 * 1)).subtype
  have hK : ∀ η ∈ K, η ∈ stripSections (2 * 1) ∧
      r.operator (complexStructurePath (d := 2 * 1) M) η = 0 := by
    rintro _ ⟨η, hη, rfl⟩
    exact ⟨η.2, hη⟩
  have hξK : ∀ i, ξ i ∈ K := fun i => ⟨⟨ξ i, (hξ i).1⟩, (hξ i).2, rfl⟩
  have h1 : LinearIndependent ℝ (L ∘ ξ) := hli.map_injOn L fun η hη η' hη' h => by
    have h2 : Submodule.span ℝ (range ξ) ≤ K := Submodule.span_le.2 (range_subset_iff.2 hξK)
    have h3 := hK _ (K.sub_mem (h2 hη) (h2 hη'))
    exact sub_eq_zero.1 (eq_zero_of_form_eq_zero hι hM hrange huc hu hr hmap hlin h3.1 h3.2 hv
      ((map_sub L η η').trans (sub_eq_zero.2 h)))
  have h2 := h1.fintype_card_le_finrank
  rw [Complex.finrank_real_complex, Fintype.card_fin] at h2
  omega

/-- **The discs between the spheres are cut out transversally.** -/
theorem isRegularFor_spheres {θ₀ θ₁ : Slice 1 → ℝ} (hη : IsVolumeFormOn (range ι) (fibreVolume 1))
    (h₀ : IsGradedLagrangian (range ι) (fibreVolume 1) roundSphere θ₀)
    (h₁ : IsGradedLagrangian (range ι) (fibreVolume 1) bentSphere θ₁)
    (hdeg : ∀ z, ι z ∈ roundSphere ∩ bentSphere → HasMaslovDegree (range ι) (ι z)
      (tangent roundSphere (ι z)) (θ₀ (ι z)) (tangent bentSphere (ι z)) (θ₁ (ι z))
        (poleDegree (ι z))) :
    IsRegularFor (complexStructurePath (d := 2 * 1) M) (ι ⁻¹' roundSphere) (ι ⁻¹' bentSphere) := by
  have : T2Space M := hι.1.isEmbedding.t2Space
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have htr : ∀ Q ∈ roundSphere ∩ bentSphere, tangent roundSphere Q ⊓ tangent bentSphere Q = ⊥ :=
    fun Q hQ => by
      obtain ⟨z, rfl⟩ := h₀.1 hQ.1
      obtain ⟨d, e, α, he, h⟩ := hdeg z hQ
      exact SeidelSmith.HasAngleDegree.inf_eq_bot ⟨d, e, α, he.linearIndependent, h⟩
  have hT := SeidelSmith.isStraightPair_preimage hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 htr
  have hJ := SeidelSmith.isTamedPath_of_isFloerPath hι (SeidelSmith.isFloerPath_complexStructurePath hι)
    h₀.2.2.1 h₁.2.2.1
  have hI := SeidelSmith.isAlmostComplexPath_complexStructurePath hι
  intro x hx y hy φ u hu
  have hu' := hu
  obtain ⟨-, hw, rfl, hh⟩ := hu
  have hD : IsDiscBetween _ _ _ x y u := ⟨hx, hy, hw, hh⟩
  obtain ⟨rfl, hux⟩ | ⟨hx', hy', a, c, huc⟩ := disc_cases hι hrange hD
  · exact hT.exists_isCutOutWithIndex hJ hI hx hy hu' hp hp'
      (hux ▸ hT.isRegularDisc_const hJ hx hp hp')
  · obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := hT.exists_sectionChart hJ (3 : ℝ≥0∞) hx hy hw hh
    obtain ⟨hr, -⟩ := hT.linearisation_eq hJ hp hp' hD hΦ hξ
    obtain ⟨hm, hl⟩ := hT.isLinearization_section hJ hp hp' hD hΦ hξ
    exact ⟨2, hT.isCutOutWithIndex_of_independent hJ hI
      (SeidelSmith.isPhasedPair_pullbackVolume hι hη h₀.2.2.2.2 h₁.2.2.2.2)
      (fun z hz => SeidelSmith.exists_isEndBasis_of_hasMaslovDegree hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 hz
        (hdeg z hz)) hx hy hr hm hl (by rw [hx', hy', poleDegree_one, poleDegree_neg_one]; rfl)
      fun ξ hξ => not_linearIndependent_kernel hι hrange hM huc hh hr hm hl hξ⟩

end FurtherNotions.AbouzaidSmith.Sphere
