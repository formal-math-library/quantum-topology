/-
Diagonal maps with two signs.
-/
import Canon.Lemmas.FurtherNotions.SignedEdges.SurfaceMaps

/-!
# Diagonal maps with two signs

Where the differential of a complex on generators and levels vanishes, the map that keeps one
generator and changes the sign of another acts on homology, and there it is neither the identity nor
its negative.

## Main results

* `FurtherNotions.SignedEdges.eq_of_inducesOnHomology`: where the differential vanishes, two maps that
  induce the same map of homology agree.
* `FurtherNotions.SignedEdges.IsDiagonal.exists_ne`: the map with two signs.
-/

open scoped Polynomial
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherNotions.SignedEdges

variable {G : Type*} {L : Set ℤ} {c₀ c : G → G → ℤ → ℤ} {ε : G → ℤˣ}

/-- Where the differential vanishes, two maps that induce the same map of homology agree. -/
theorem eq_of_inducesOnHomology (hd : levelDifferential c₀ L = 0)
    {F F' : (G × L →₀ ℤ) →ₗ[ℤ] (G × L →₀ ℤ)}
    {m : levelHomology c₀ L →ₗ[ℤ[X]] levelHomology c₀ L} (h : InducesOnHomology F m)
    (h' : InducesOnHomology F' m) : F = F' := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨hv₁, e₁⟩ := h.2.2 v fun P => LinearMap.congr_fun hd _
  obtain ⟨hv₂, e₂⟩ := h'.2.2 v fun P => LinearMap.congr_fun hd _
  have e := (Submodule.Quotient.eq _).1 (e₁.symm.trans e₂)
  simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
    AddSubgroupClass.coe_sub] at e
  erw [hd] at e
  simpa only [LinearMap.range_zero, Submodule.bot_coe, Set.image_singleton, map_zero,
    Submodule.span_singleton_eq_bot.2, Submodule.mem_bot, sub_eq_zero,
    EmbeddingLike.apply_eq_iff_eq] using e

/-- **A diagonal map with two signs**: where the differential vanishes, it acts on homology, and not
as the identity or its negative. -/
theorem IsDiagonal.exists_ne (hd : levelDifferential c₀ L = 0) (h : IsDiagonal ε c) {x y : G}
    (hxy : ε x ≠ ε y) (i : L) : ∃ m : levelHomology c₀ L →ₗ[ℤ[X]] levelHomology c₀ L,
      InducesOnHomology (levelMap c L) m ∧ m ≠ LinearMap.id ∧ m ≠ -LinearMap.id := by
  have hU : levelMap c L ∘ₗ lowerLevel ℤ G L = lowerLevel ℤ G L ∘ₗ levelMap c L := by
    refine Finsupp.lhom_ext fun p r => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h.levelMap_single]
    simp only [lowerLevel, Finsupp.linearCombination_single]
    split_ifs
    · rw [Finsupp.smul_single, Finsupp.smul_single, h.levelMap_single]
      simp
    · simp
  obtain ⟨m, hm⟩ := exists_inducesOnHomology (cG := c₀) (cG' := c₀)
    (show levelMap c L ∘ₗ levelDifferential c₀ L = levelDifferential c₀ L ∘ₗ levelMap c L by
      rw [hd, LinearMap.comp_zero, LinearMap.zero_comp]) hU
  have key : ∀ k : ℤ, m = k • LinearMap.id → ∀ z : G, (ε z : ℤ) = k := fun k hk z => by
    have h1 := LinearMap.congr_fun (eq_of_inducesOnHomology hd hm
      (hk ▸ FarFloer.ContactIndependence.ScalarMaps.inducesOnHomology_smul_id k))
      (Finsupp.single (z, i) 1)
    rw [h.levelMap_single] at h1
    simpa using DFunLike.congr_fun h1 (z, i)
  exact ⟨m, hm, fun e => hxy (Units.ext ((key 1 (e.trans (one_smul ℤ _).symm) x).trans
    (key 1 (e.trans (one_smul ℤ _).symm) y).symm)), fun e => hxy (Units.ext
      ((key (-1) (e.trans (neg_one_smul ℤ _).symm) x).trans
        (key (-1) (e.trans (neg_one_smul ℤ _).symm) y).symm))⟩

end FurtherNotions.SignedEdges

end
