/-
Points of an orbifold near which the projection has the orbits of a finite group as fibres.
-/
import Mathlib.GroupTheory.GroupAction.Quotient
import Canon.Lemmas.FurtherProofs.Orbifold.Order

/-!
# Local orbits

If near a point of an orbifold the points over the same point are the orbits of a finite group, then
the order of the local group divides that of this group.

## Main result

* `FurtherProofs.Orbifold.hasOrderAt_card`
-/

open scoped Manifold Topology
open Set Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {G : Type*} [Group G] [Finite G] {P : Type*} [TopologicalSpace P]
  [MulAction G P] [ContinuousConstSMul G P]

/-- **The order of the local group** divides that of a finite group whose orbits are the fibres of
the projection. -/
theorem hasOrderAt_card {f : P → Cover I X} {p : P} (hp : ∀ g : G, g • p = p)
    (hf : map f (𝓝 p) = 𝓝 (f p)) {A : Set P} (hA : A ∈ 𝓝 p) (hi : InjOn f A)
    (h : ∀ v ∈ A, ∀ w ∈ A, (proj (f v) : X) = proj (f w) ↔ ∃ g : G, g • v = w) :
    HasOrderAt I (Nat.card G) (f p) := fun O hO => by
  have h1 : A ∩ f ⁻¹' O ∈ 𝓝 p := inter_mem hA (mem_map.1 (hf ▸ hO))
  set D : Set P := ⋂ g : G, (g • · : P → P) ⁻¹' (A ∩ f ⁻¹' O)
  have hD : D ∈ 𝓝 p := iInter_mem.2 fun g =>
    (continuous_const_smul g).continuousAt.preimage_mem_nhds ((hp g).symm ▸ h1)
  have hDA : D ⊆ A ∩ f ⁻¹' O := fun v hv => by simpa using mem_iInter.1 hv 1
  have hDG (g : G) {v : P} (hv : v ∈ D) : g • v ∈ D := mem_iInter.2 fun k => by
    simpa [mul_smul] using mem_iInter.1 hv (k * g)
  refine ⟨f '' D, hf ▸ image_mem_map hD, image_subset_iff.2 fun v hv => (hDA hv).2, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ -
  have h2 : f '' D ∩ proj ⁻¹' {(proj (f v) : X)} = f '' MulAction.orbit G v := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨w, hw, rfl⟩, hwv⟩
      exact mem_image_of_mem f ((h v (hDA hv).1 w (hDA hw).1).1 (mem_singleton_iff.1 hwv).symm)
    · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨mem_image_of_mem f (hDG g hv),
        ((h v (hDA hv).1 _ (hDA (hDG g hv)).1).2 ⟨g, rfl⟩).symm⟩
  have h3 : MulAction.orbit G v ⊆ A := range_subset_iff.2 fun g => (hDA (hDG g hv)).1
  rw [h2, (hi.mono h3).ncard_image, ← MulAction.index_stabilizer]
  exact Subgroup.index_dvd_card _

end FurtherProofs.Orbifold
