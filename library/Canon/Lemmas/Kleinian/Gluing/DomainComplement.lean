/-
The limit set of gluing data is connected.
-/
import Canon.Lemmas.Kleinian.Gluing.DenseAttracting
import Canon.Lemmas.Topology.DiscComplement
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The rest of the sphere outside the discs of gluing data

When the discs of gluing data are Jordan discs whose boundaries lie outside the union of all their
translates, the rest of the sphere is connected: every translate is an open disc bounded by a
curve in the rest.

## Main results

* `Kleinian.Gluing.GluingData.isConnected_compl_domain`: the statement.
-/

open Set Hyperbolic
open scoped OnePoint

noncomputable section

namespace Kleinian.Gluing.GluingData

variable {I J : Type*} (𝒢 : GluingData I J)

/-- An element of a group maps the union of the translates of its discs into itself. -/
theorem sphereMap_mem_domain {i : I} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ 𝒢.G i)
    {x : OnePoint ℂ} (hx : x ∈ 𝒢.domain i) : sphereMap g x ∈ 𝒢.domain i := by
  simp only [domain, mem_iUnion] at hx ⊢
  obtain ⟨j, hj, h, hh, y, hy, rfl⟩ := hx
  exact ⟨j, hj, g * h, mul_mem hg hh, y, hy, sphereMap_mul g h y⟩

/-- **The rest of the sphere is connected.** -/
theorem isConnected_compl_domain (hjordan : ∀ j, IsJordanDisc (𝒢.U j))
    (hfr : ∀ j, frontier (𝒢.U j) ⊆ (𝒢.domain (𝒢.piece j))ᶜ) (i : I) :
    IsConnected (𝒢.domain i)ᶜ := by
  have : LocallyConnectedSpace (OnePoint ℂ) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : LocallyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    exact (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp)).locallyConnectedSpace
  set U : {jg : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace) //
      𝒢.piece jg.1 = i ∧ jg.2 ∈ 𝒢.G i} → Set (OnePoint ℂ) :=
    fun jg => sphereMap jg.1.2 '' 𝒢.U jg.1.1
  have hdom : 𝒢.domain i = ⋃ jg, U jg := by
    ext x
    simp only [domain, U, mem_iUnion]
    exact ⟨fun ⟨j, hj, g, hg, h⟩ => ⟨⟨(j, g), hj, hg⟩, h⟩,
      fun ⟨⟨(j, g), hj, hg⟩, h⟩ => ⟨j, hj, g, hg, h⟩⟩
  have hJ : ∀ jg, IsJordanDisc (U jg) := fun jg => (hjordan _).sphereMap_image _
  have hsub : ∀ jg, frontier (U jg) ⊆ (⋃ jg, U jg)ᶜ := by
    rintro ⟨⟨j, g⟩, hj, hg⟩
    rw [← hdom, show U ⟨(j, g), hj, hg⟩ = sphereHomeomorph g '' 𝒢.U j from rfl,
      ← (sphereHomeomorph g).image_frontier]
    rintro _ ⟨y, hy, rfl⟩ hmem
    refine hfr j hy (hj.symm ▸ ?_)
    have := 𝒢.sphereMap_mem_domain (inv_mem hg) hmem
    rwa [show sphereMap g⁻¹ (sphereHomeomorph g y) = y from sphereMap_inv_apply g y] at this
  have hfc : ∀ jg, IsConnected (frontier (U jg)) := fun jg => by
    obtain ⟨e, he, hr⟩ := (hJ jg).isSimpleClosedCurve_frontier
    exact hr ▸ isConnected_range he.continuous
  rw [hdom]
  refine ⟨?_, isPreconnected_compl_iUnion_of_frontier (fun jg => (hJ jg).isOpen)
    (fun jg => (hJ jg).isConnected.isPreconnected) (fun jg => (hfc jg).isPreconnected) hsub⟩
  rcases isEmpty_or_nonempty {jg : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace) //
      𝒢.piece jg.1 = i ∧ jg.2 ∈ 𝒢.G i} with h | ⟨⟨jg⟩⟩
  · simp only [iUnion_of_empty, compl_empty, univ_nonempty]
  · exact (hfc jg).nonempty.mono (hsub jg)

end Kleinian.Gluing.GluingData
