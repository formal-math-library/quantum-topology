/-
Frames of the contact planes at the ends of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Index.NormalisedSection
import Canon.Lemmas.EmbeddedContact.IndexLimits.FamilyIndex
import Canon.Lemmas.FloerApplications.Taubes.Frames.ContactPlanes
import Canon.Lemmas.FloerApplications.Taubes.Frames.EndHeight
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic

/-!
# Frames at the ends of a curve

There is a section of the contact planes that spans with its image under the almost complex
structure the area one on the orbits at the ends of a holomorphic curve.  Near the punctures its
normal part and its part in the contact planes have no zeros.

## Main results

* `FarFloer.Taubes.exists_isEndFrame`: these sections exist.
* `FarFloer.Taubes.eventually_parts_ne_zero`: their parts near a puncture.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- The orbits at the ends of a curve are framed. -/
theorem IsEndFrame.exists_isFrameOn (h : IsEndFrame α J v σ ψ) :
    ∃ (C : v.Domain → Set M) (m : v.Domain → ℕ), ∀ p ∈ v.punctures, v.IsEnd α p (σ p) (C p) (m p) ∧
      IsFrameOn α ψ (C p) ∧ ∀ y ∈ C p, Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] = 1 := by
  choose! C m hC h1 using h.exists_isEnd
  refine ⟨C, m, fun p hp => ⟨hC p hp, fun y hy => ⟨h.contact_apply y, fun h0 => ?_⟩, h1 p hp⟩⟩
  have h2 := h1 p hp y hy
  rw [ContinuousAlternatingMap.map_coord_zero _ 0 h0] at h2
  exact zero_ne_one h2

/-- **The ends of curves** have frames of area one. -/
theorem exists_isEndFrame [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J) :
    ∃ σ ψ, IsEndFrame α J v σ ψ := by
  obtain ⟨ψ₀, hψ₀, hψ₀α, hψ₀C⟩ := exists_isFrameOn_reebOrbits hα hn
  choose! σ C m hC using hv.2.2.2.2.2.2.1
  have hCo (p) (hp : p ∈ v.punctures) : C p ∈ reebOrbits α := (hC p hp).mem_reebOrbits
  obtain ⟨ψ, hψ, hψα, -, hψ1, -⟩ := exists_normalised_section hα hJ hψ₀ hψ₀α
    (K := ⋃ p ∈ v.punctures, C p)
    (v.punctures.isCompact_biUnion fun p hp => isCompact_of_mem_reebOrbits hα (hCo p hp))
    fun y hy => by
      obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 hy
      exact (hψ₀C _ (hCo p hp) y hy).2
  exact ⟨σ, ψ, hψ, hψα, fun p hp => ⟨C p, m p, hC p hp, fun y hy => hψ1 y (mem_biUnion hp hy)⟩⟩

/-- Near a puncture a section of the contact planes without zeros on the orbit has none. -/
theorem eventually_section_ne_zero [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {p : v.Domain} {s : ℤˣ} {C : Set M} {m : ℕ}
    (hC : v.IsEnd α p s C m) (hψC : IsFrameOn α ψ C) : ∀ᶠ z in 𝓝[≠] p, ψ (v.map z).2 ≠ 0 := by
  have h0 := hα.1.extDeriv.contMDiff_apply_vectorFields hψ
    fun x => IsSmoothEndomorphism.contMDiffAt_along hJ.1 (f := id) (hψ x)
  have h1 := (isOpen_lt continuous_const h0.continuous).mem_nhdsSet.2 fun y hy =>
    (hJ.2.2.2 y _ (hψα y)).2 (hψC y hy).2
  filter_upwards [(hC.tendsToEnd hα).near h1] with z hz h
  exact (hz 0 ⟨le_rfl, zero_le_one⟩).ne' (ContinuousAlternatingMap.map_coord_zero _ 0 h)

/-- Near a puncture the section has normal and contact parts without zeros. -/
theorem eventually_parts_ne_zero [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {p : v.Domain} (hp : p ∈ v.punctures) {s : ℤˣ} {C : Set M}
    {m : ℕ} (hC : v.IsEnd α p s C m) (hψC : IsFrameOn α ψ C) :
    ∀ᶠ z in 𝓝[≠] p, normalPart α J v z (0, ψ (v.map z).2) ≠ 0 ∧
      contactPart α v z (0, ψ (v.map z).2) ≠ 0 := by
  filter_upwards [eventually_section_ne_zero hα hJ hψ hψα hC hψC,
    eventually_normalPart_ne_zero hα hJ hn hv hp] with z h1 h2
  have h3 : contactCovector α (v.map z).2 (ψ (v.map z).2) = 0 :=
    (contactCovector_apply _ _).trans (hψα _)
  refine ⟨h2 _ h3 h1, fun h => h1 ?_⟩
  let w : Space := ψ (v.map z).2
  have h4 : w - contactCovector α (v.map z).2 w • reebVector α (v.map z).2 = 0 :=
    congrArg Prod.snd ((contactPart_apply z (0, w)).symm.trans h)
  rwa [show contactCovector α (v.map z).2 w = 0 from h3, zero_smul, sub_zero] at h4

end FarFloer.Taubes
