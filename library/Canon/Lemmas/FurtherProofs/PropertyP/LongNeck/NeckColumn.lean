/-
The loops and the column of tori of the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LoopSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.SheetColumn

/-!
# The column of the neck of genus two

The loops of the perturbation of the neck of genus two do not meet the strip of the lower sheet
between the holes, and this strip is a column of tori.

## Main definition

* `FurtherProofs.PropertyP.lowStrip G low`: the translates of the strip.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.isLoopSum`: the term of the neck is a sum of terms of
  loops off the strip.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_isColumnSystem`: the column.
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type*} {G : Type*} [Group G] [MulAction G N] {low : ℝ × ℂ → N}

variable (G) in
/-- The translates of the strip of the lower sheet between the holes. -/
def lowStrip (low : ℝ × ℂ → N) : Set N := {y | ∃ g : G, g • y ∈ low '' quietStrip}

theorem smul_mem_lowStrip (g : G) {y : N} (hy : y ∈ lowStrip G low) : g • y ∈ lowStrip G low := by
  obtain ⟨g', h⟩ := hy
  exact ⟨g' * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N]
  [ChartedSpace H N] {d d' : Fin 3 → G} {up : ℝ × ℂ → N}

theorem isOpen_lowStrip (hp : IsSheet I d' low) (hG : ∀ g : G, Continuous (g • · : N → N)) :
    IsOpen (lowStrip G low) := by
  have h1 : IsOpen (low '' quietStrip) := by
    have h2 : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℂ) I ∞ low quietStrip := fun x =>
      hp.isLocalDiffeomorphAt x (quiet_subset (.inl x.2)).1
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← h2.isLocalHomeomorphOn.map_nhds_eq hx]
    exact Filter.image_mem_map (isOpen_quietStrip.mem_nhds hx)
  exact isOpen_iff_mem_nhds.2 fun y ⟨g, hy⟩ =>
    Filter.mem_of_superset ((h1.preimage (hG g)).mem_nhds hy) fun z hz => ⟨g, hz⟩

namespace IsFramedNeck

/-- **The column of tori** in the strip. -/
theorem exists_isColumnSystem {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
    {e : Fin 3 → (x : N) → TangentSpace I x} (hN : IsFramedNeck I e pairTwist d d' up low) :
    ∃ Ψ : Unit → TorusColumn I N (Fin 2 → ℤˣ), IsColumnSystem (lowStrip (Fin 2 → ℤˣ) low) Ψ := by
  have := hN.preconnectedSpace
  obtain ⟨Ψ, -, -, h⟩ := hN.isSheet_low.exists_torusColumn hN.anticommute
  refine ⟨fun _ => Ψ, fun _ x => ⟨1, columnCoord x, columnCoord_mem x, ?_⟩,
    fun y => ⟨(), ?_, fun _ _ => rfl⟩⟩
  · rw [one_smul, h]
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _

/-- **The term of the neck** is a sum of terms of loops off the strip. -/
theorem isLoopSum [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] [BoundarylessManifold I N]
    [Finite G] {e : Fin 3 → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]} {κ : Fin 2 → ℝ → ℝ → ℝ}
    (hN : IsFramedNeck I e q d d' up low) (he : IsLocalFrameOn I E ∞ e univ)
    (hκ : IsLoopProfile κ) : (hN.term he hκ).IsLoopSum hN.isTwist (lowStrip G low) := by
  have h1 : ∀ k, ∀ y ∈ lowStrip G low, (hN.layer he hκ k).weight y = 0 := fun k y hy => by
    obtain ⟨g, x, hx, h⟩ := hy
    rw [← (hN.layer he hκ k).weight_smul g, ← h, hN.weight_low (quiet_subset (.inl hx))]
  exact .add (.layer (hN.isLoopCoordinates 0) (isLoopWeight hN.isSheet_up hκ 0) (h1 0))
    (.layer (hN.isLoopCoordinates 1) (isLoopWeight hN.isSheet_up hκ 1) (h1 1))

end IsFramedNeck

end FurtherProofs.PropertyP
