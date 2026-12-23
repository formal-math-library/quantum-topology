/-
Compact sets of an orbifold and of the manifold over it.
-/
import Mathlib.Geometry.Manifold.Metrizable
import Canon.Lemmas.FurtherProofs.Orbifold.Space

/-!
# Compact sets of an orbifold

A compact set of an orbifold is covered by the interior of a compact set of the manifold over it,
and compact sets of this manifold meet the fibres in boundedly many points.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.exists_isCompact_cover`.
* `FurtherProofs.Orbifold.OrbifoldSpace.exists_encard_fiber_le`.
-/

open scoped Manifold Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- **A compact set over a compact set.** -/
theorem exists_isCompact_cover {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ L : Set (Cover I X), IsCompact L ∧ L ⊆ proj ⁻¹' U ∧ K ⊆ proj '' interior L := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := Cover I X) I
  refine hK.induction_on (p := fun K => ∃ L : Set (Cover I X), IsCompact L ∧ L ⊆ proj ⁻¹' U ∧
    K ⊆ proj '' interior L) ⟨∅, isCompact_empty, empty_subset _, empty_subset _⟩
    (fun s t hst ⟨L, h1, h2, h3⟩ => ⟨L, h1, h2, hst.trans h3⟩)
    (fun s t ⟨L, h1, h2, h3⟩ ⟨L', h1', h2', h3'⟩ => ⟨L ∪ L', h1.union h1', union_subset h2 h2',
      union_subset (h3.trans (image_mono (interior_mono subset_union_left)))
        (h3'.trans (image_mono (interior_mono subset_union_right)))⟩) fun x hx => ?_
  obtain ⟨L, hL, h1, h2⟩ := exists_compact_subset (hU.preimage (continuous_proj (I := I)))
    (x := lift x) (by rw [mem_preimage, proj_lift]; exact hKU hx)
  refine ⟨proj '' interior L, mem_nhdsWithin_of_mem_nhds ?_, L, hL, h2, subset_rfl⟩
  have h3 := (isOpenMap_proj (I := I) (X := X)).image_mem_nhds (isOpen_interior.mem_nhds h1)
  rwa [proj_lift] at h3

/-- **Compact sets meet the fibres in boundedly many points.** -/
theorem exists_encard_fiber_le {L : Set (Cover I X)} (hL : IsCompact L) :
    ∃ m : ℕ, ∀ x : X, (L ∩ proj ⁻¹' {x}).encard ≤ m := by
  refine hL.induction_on (p := fun L => ∃ m : ℕ, ∀ x : X, (L ∩ proj ⁻¹' {x}).encard ≤ m)
    ⟨0, fun x => by simp⟩
    (fun s t hst ⟨m, hm⟩ => ⟨m, fun x => (encard_le_encard (inter_subset_inter_left _ hst)).trans
      (hm x)⟩)
    (fun s t ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨m + m', fun x => ?_⟩) fun y _ => ?_
  · rw [union_inter_distrib_right, Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (hm x) (hm' x))
  · obtain ⟨W, hW, hy, s, -, h2, -⟩ := exists_orbit y
    refine ⟨W, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hy), s.card, fun x => ?_⟩
    rcases (W ∩ proj ⁻¹' {x}).eq_empty_or_nonempty with h | ⟨u, hu, rfl⟩
    · simp [h]
    · refine (encard_le_encard (h2 u hu)).trans ((encard_image_le _ _).trans ?_)
      rw [encard_coe_eq_coe_finsetCard]

end FurtherProofs.Orbifold.OrbifoldSpace
