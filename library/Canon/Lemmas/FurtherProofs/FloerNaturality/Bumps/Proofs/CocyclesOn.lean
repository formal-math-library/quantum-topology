/-
Local cocycles on subsets of a space.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled

/-!
# Local cocycles on subsets

A function on a space may be a local cocycle on a subset only. Such cocycles are pulled back along
continuous maps and changed by potentials, and one on an open set that is trivial off a closed part
of it is extended to the space by `1`.

## Main definitions

* `FurtherProofs.FloerNaturality.IsCocycleOn`

## Main results

* `FurtherProofs.FloerNaturality.IsCocycleOn.exists_extension`: extension by `1`.
-/

noncomputable section

open Set Filter FloerAnalysis
open scoped Topology

namespace FurtherProofs.FloerNaturality

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G] {φ : X → X → G}
  {A B : Set X}

/-- The function is a local cocycle on the set. -/
def IsCocycleOn (φ : X → X → G) (A : Set X) : Prop := IsLocalCocycle fun x y : A => φ x y

theorem isCocycleOn_iff : IsCocycleOn φ A ↔ (∀ x ∈ A, φ x x = 1) ∧
    ∀ x ∈ A, ∀ᶠ y in 𝓝[A] x, ∀ᶠ z in 𝓝[A] y, φ x z = φ x y * φ y z := by
  have h : ∀ x : A, (∀ᶠ y : A in 𝓝 x, ∀ᶠ z : A in 𝓝 y, φ x z = φ x y * φ y z) ↔
      ∀ᶠ y in 𝓝[A] (x : X), ∀ᶠ z in 𝓝[A] y, φ x z = φ x y * φ y z := fun x => by
    rw [← eventually_nhds_subtype_iff A x fun y => ∀ᶠ z in 𝓝[A] y, φ x z = φ x y * φ y z]
    exact eventually_congr (.of_forall fun y =>
      eventually_nhds_subtype_iff A y fun z => φ x z = φ x y * φ y z)
  exact ⟨fun hφ => ⟨fun x hx => hφ.self ⟨x, hx⟩, fun x hx => (h ⟨x, hx⟩).1 (hφ.trans _)⟩,
    fun hφ => ⟨fun x => hφ.1 x x.2, fun x => (h x).2 (hφ.2 x x.2)⟩⟩

/-- Cocycles are pulled back along continuous maps. -/
theorem IsCocycleOn.comap (hφ : IsCocycleOn φ A) {g : Y → X} {S : Set Y} (hg : ContinuousOn g S)
    (hgS : MapsTo g S A) : IsCocycleOn (fun x y => φ (g x) (g y)) S :=
  isLocalCocycle_comap hφ (g := hgS.restrict g S A) (hg.mapsToRestrict hgS)

/-- A continuous map into the set pulls the cocycle back to one of the whole space. -/
theorem IsCocycleOn.isLocalCocycle_comp (hφ : IsCocycleOn φ A) {g : Y → X} (hg : Continuous g)
    (hgA : ∀ y, g y ∈ A) : IsLocalCocycle fun x y => φ (g x) (g y) :=
  isLocalCocycle_comap hφ (g := fun y => ⟨g y, hgA y⟩) (hg.subtype_mk hgA)

theorem IsCocycleOn.mono (hφ : IsCocycleOn φ A) (h : B ⊆ A) : IsCocycleOn φ B :=
  hφ.comap continuousOn_id h

/-- A change by a potential keeps the cocycle. -/
theorem IsCocycleOn.gauge (hφ : IsCocycleOn φ A) (u : X → G) :
    IsCocycleOn (fun x y => (u x)⁻¹ * φ x y * u y) A :=
  ⟨fun x => by simp [hφ.self x], fun x => (hφ.trans x).mono fun y hy => hy.mono fun z hz => by
    simp only [hz, mul_assoc, mul_inv_cancel_left]⟩

open Classical in
/-- A cocycle on an open set that is trivial off a closed part of it is extended by `1`. -/
theorem IsCocycleOn.exists_extension (hφ : IsCocycleOn φ A) (hA : IsOpen A) (hB : IsClosed B)
    (hBA : B ⊆ A) (h1 : ∀ x ∈ A \ B, ∀ᶠ y in 𝓝 x, φ x y = 1) :
    ∃ α : X → X → G, IsLocalCocycle α ∧ (∀ x ∈ A, ∀ᶠ y in 𝓝 x, α x y = φ x y) ∧
      ∀ x ∉ B, ∀ᶠ y in 𝓝 x, α x y = 1 := by
  obtain ⟨hs, ht⟩ := isCocycleOn_iff.1 hφ
  let α : X → X → G := fun x y => if x ∈ A ∧ y ∈ A then φ x y else 1
  have hα : ∀ x ∈ A, ∀ y ∈ A, α x y = φ x y := fun x hx y hy => if_pos ⟨hx, hy⟩
  have hα1 : ∀ x ∉ B, ∀ᶠ y in 𝓝 x, α x y = 1 := fun x hx => by
    by_cases hxA : x ∈ A
    · filter_upwards [h1 x ⟨hxA, hx⟩, hA.mem_nhds hxA] with y hy hyA
      rw [hα x hxA y hyA, hy]
    · exact .of_forall fun y => if_neg fun h => hxA h.1
  refine ⟨α, ⟨fun x => ?_, fun x => ?_⟩, fun x hx => ?_, hα1⟩
  · by_cases hx : x ∈ A
    · rw [hα x hx x hx, hs x hx]
    · exact if_neg fun h => hx h.1
  · by_cases hx : x ∈ A
    · filter_upwards [hA.nhdsWithin_eq hx ▸ ht x hx, hA.mem_nhds hx] with y hy hyA
      filter_upwards [hA.nhdsWithin_eq hyA ▸ hy, hA.mem_nhds hyA] with z hz hzA
      rw [hα x hx z hzA, hα x hx y hyA, hα y hyA z hzA, hz]
    · have hxB : x ∉ B := fun h => hx (hBA h)
      filter_upwards [hB.isOpen_compl.mem_nhds hxB] with y hy
      filter_upwards [hα1 y hy] with z hz
      rw [hz, show α x z = 1 from if_neg fun h => hx h.1, show α x y = 1 from
        if_neg fun h => hx h.1, one_mul]
  · filter_upwards [hA.mem_nhds hx] with y hy using hα x hx y hy

end FurtherProofs.FloerNaturality

end
