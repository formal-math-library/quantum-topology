/-
Representations of surface groups whose centraliser is the centre.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.DensePair
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Surface

/-!
# A representation whose centraliser is the centre

Two elements of a compact connected Lie group that generate a dense subgroup together with the
centre, taken in opposite order for the first two handles, are a representation of the surface group
whose centraliser is the centre.

## Main results

* `Goldman.nonempty_centralLocus`
-/

open MeasureTheory FlatConnection LowDimensionalTopology.TwistedHodge
open scoped Manifold ContDiff commutatorElement

namespace Goldman

/-- The relator at a family of elements. -/
theorem lift_mk_surfaceWord {G : Type*} [Group G] {g : ℕ} (ρ : Fin g × Fin 2 → G) :
    FreeGroup.lift ρ (FreeGroup.mk (surfaceWord g)) =
      ((List.finRange g).map fun i => ⁅ρ (i, 0), ρ (i, 1)⁆).prod := by
  rw [FreeGroup.lift_mk, surfaceWord]
  simp [List.flatMap, List.prod_flatten, commutatorElement_def, mul_assoc, Function.comp_def]

/-- **Some representation of a surface group in a compact connected Lie group has the centre as its
centraliser.** -/
theorem nonempty_centralLocus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type}
    [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G]
    [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {g : ℕ} (hg : 2 ≤ g) :
    (centralLocus (RelatorGroup g) G).Nonempty := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  borelize G
  have : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) :=
    ⟨Measure.haarMeasure_self⟩
  let μ : Measure G := (Measure.haarMeasure ⊤).inv
  have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  -- two elements that generate a dense subgroup together with the centre
  obtain ⟨⟨s, t⟩, hst⟩ := (CompactErgodicity.ae_pair_dense_mod_center_lieGroup E μ).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hg
  let ρ : Fin (n + 2) × Fin 2 → G := fun p =>
    (Fin.cons ![s, t] (Fin.cons ![t, s] fun _ => 1) : Fin (n + 2) → Fin 2 → G) p.1 p.2
  have hρ : ∀ r ∈ ({FreeGroup.mk (surfaceWord (n + 2))} : Set (FreeGroup (Fin (n + 2) × Fin 2))),
      FreeGroup.lift ρ r = 1 := by
    rintro _ rfl
    rw [lift_mk_surfaceWord]
    simp [ρ, List.finRange_succ, Function.comp_def, commutatorElement_def, mul_assoc]
  refine ⟨PresentedGroup.toGroup hρ, fun h hh => ?_⟩
  have hcomm : ∀ x, h * ρ x = ρ x * h := fun x => by
    have h1 := DFunLike.congr_fun hh (PresentedGroup.of x)
    simpa [mul_inv_eq_iff_eq_mul] using h1
  have htop := hst (Subgroup.centralizer {h}) (Set.isClosed_centralizer _)
    (Subgroup.center_le_centralizer _)
    (Subgroup.mem_centralizer_singleton_iff.2 (hcomm (0, 0)).symm)
    (Subgroup.mem_centralizer_singleton_iff.2 (hcomm (0, 1)).symm)
  exact Subgroup.mem_center_iff.2 fun k =>
    Subgroup.mem_centralizer_singleton_iff.1 (htop ▸ Subgroup.mem_top k)

end Goldman
