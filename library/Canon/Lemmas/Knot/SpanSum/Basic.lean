/-
Two-sided spanning surfaces of the summands give one of a connected sum.
-/
import Canon.Lemmas.Knot.SpanSum.Capped
import Canon.Lemmas.Knot.SpanSum.Glue

/-!
# Spanning surfaces of a connected sum from spanning surfaces of the summands

Let `F₁` and `F₂` be two-sided spanning surfaces of knots `K₁` and `K₂` of `ℝ³`.  Then `K₁` and
`K₂` are isotopic to knots `k₁` and `k₂` which are the summands of a sum position, and the sum
`k` has a two-sided spanning surface, the boundary sum of copies of `F₁` and `F₂`, whose
Bruschlinsky group is the product of those of `F₁` and `F₂`
(`Knot.exists_isSumPosition_isOrientedSpan_linearEquiv`); in particular its rank is at most the
sum of the two ranks (`Knot.exists_isSumPosition_isOrientedSpan`).  This is the inequality
`g(K₁ # K₂) ≤ g(K₁) + g(K₂)` for the genus, in terms of spanning surfaces.

The knots are put in cap position together with their surfaces
(`Knot.IsOrientedSpan.exists_isRightCapped_flat`, `Knot.IsOrientedSpan.exists_isLeftCapped_flat`)
and the two surfaces are cut along the plane `x = 0` and glued
(`Knot.IsSumPosition.exists_isOrientedSpan_glue`).
-/

open Set Module
open scoped Manifold ContDiff

universe u

/-- Over a commutative domain the rank of a product of two modules is at most the sum of the
ranks: the ranks add as cardinals, and the rank as a natural number is zero when the cardinal is
infinite. -/
theorem Module.finrank_prod_le_add (R : Type*) [CommRing R] [IsDomain R] (M N : Type u)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] :
    finrank R (M × N) ≤ finrank R M + finrank R N := by
  have h := LinearMap.rank_range_add_rank_ker (LinearMap.fst R M N)
  rw [Submodule.range_fst, rank_top, LinearMap.ker_fst,
    rank_range_of_injective _ LinearMap.inr_injective] at h
  unfold finrank
  rw [← h]
  by_cases hM : Module.rank R M < Cardinal.aleph0
  · by_cases hN : Module.rank R N < Cardinal.aleph0
    · rw [Cardinal.toNat_add hM hN]
    · rw [Cardinal.toNat_apply_of_aleph0_le ((not_lt.1 hN).trans (self_le_add_left _ _))]
      exact Nat.zero_le _
  · rw [Cardinal.toNat_apply_of_aleph0_le ((not_lt.1 hM).trans (self_le_add_right _ _))]
    exact Nat.zero_le _

namespace Knot

variable {K₁ K₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
  {ν₁ ν₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The boundary sum of spanning surfaces of two knots.**  If `F₁` and `F₂` are two-sided
spanning surfaces of the knots `K₁` and `K₂` of `ℝ³`, then there are knots `k₁`, `k₂`, `k` in
sum position, with `k₁` isotopic to `K₁` and `k₂` to `K₂`, and a two-sided spanning surface `F`
of the sum `k` on which the classes of maps to the circle are the pairs of classes on `F₁` and
on `F₂`. -/
theorem exists_isSumPosition_isOrientedSpan_linearEquiv
    (h₁ : IsOrientedSpan K₁ F₁ ν₁) (h₂ : IsOrientedSpan K₂ F₂ ν₂) :
    ∃ (k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      k₁.IsotopicB K₁ ∧ k₂.IsotopicB K₂ ∧ IsSumPosition (k₁ 0) (k₂ 0) (k 0) ∧
      IsOrientedSpan k F ν ∧
      Nonempty (Bruschlinsky.H1 F ≃ₗ[ℤ] Bruschlinsky.H1 F₁ × Bruschlinsky.H1 F₂) := by
  obtain ⟨k₁, G₁, μ₁, η₁, hη₁, hiso₁, hG₁, ⟨e₁⟩, hcap₁, hflat₁⟩ := h₁.exists_isRightCapped_flat
  obtain ⟨k₂, G₂, μ₂, η₂, hη₂, hiso₂, hG₂, ⟨e₂⟩, hcap₂, hflat₂⟩ := h₂.exists_isLeftCapped_flat
  obtain ⟨k, -, hk⟩ := exists_isSumPosition_of_capped k₁ k₂ hcap₁ hcap₂
  -- both surfaces are flat on the slab of half-width `δ`
  have hmono : ∀ {A D U V : Set (EuclideanSpace ℝ (Fin 3))}, A ∩ U = D ∩ U → V ⊆ U →
      A ∩ V = D ∩ V := by
    intro A D U V h hVU
    ext x
    constructor
    · rintro ⟨hxA, hxV⟩
      have hx : x ∈ A ∩ U := ⟨hxA, hVU hxV⟩
      rw [h] at hx
      exact ⟨hx.1, hxV⟩
    · rintro ⟨hxD, hxV⟩
      have hx : x ∈ A ∩ U := by
        rw [h]
        exact ⟨hxD, hVU hxV⟩
      exact ⟨hx.1, hxV⟩
  have hδ : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have hflat₁' : G₁ ∩ {p | -min η₁ η₂ < p 0} = planeDisc ∩ {p | -min η₁ η₂ < p 0} :=
    hmono hflat₁ fun p hp => lt_of_le_of_lt (neg_le_neg (min_le_left η₁ η₂)) hp
  have hflat₂' : G₂ ∩ {p | p 0 < min η₁ η₂} = planeDisc ∩ {p | p 0 < min η₁ η₂} :=
    hmono hflat₂ fun p hp => lt_of_lt_of_le hp (min_le_right η₁ η₂)
  obtain ⟨ν, hν, ⟨e⟩⟩ := hk.exists_isOrientedSpan_glue hG₁ hG₂ hδ hflat₁' hflat₂'
  exact ⟨k₁, k₂, k, _, ν, hiso₁, hiso₂, hk, hν,
    ⟨e.trans (LinearEquiv.prodCongr (Bruschlinsky.pullbackEquiv e₁.symm)
      (Bruschlinsky.pullbackEquiv e₂.symm))⟩⟩

/-- **Spanning surfaces of the summands give one of a sum.**  If `F₁` and `F₂` are two-sided
spanning surfaces of the knots `K₁` and `K₂` of `ℝ³`, then there are knots `k₁`, `k₂`, `k` in
sum position, with `k₁` isotopic to `K₁` and `k₂` to `K₂`, and a two-sided spanning surface `F`
of the sum `k` whose Bruschlinsky group has rank at most the sum of the ranks of those of `F₁`
and `F₂`. -/
theorem exists_isSumPosition_isOrientedSpan
    (h₁ : IsOrientedSpan K₁ F₁ ν₁) (h₂ : IsOrientedSpan K₂ F₂ ν₂) :
    ∃ (k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      k₁.IsotopicB K₁ ∧ k₂.IsotopicB K₂ ∧ IsSumPosition (k₁ 0) (k₂ 0) (k 0) ∧
      IsOrientedSpan k F ν ∧
      finrank ℤ (Bruschlinsky.H1 F) ≤
        finrank ℤ (Bruschlinsky.H1 F₁) + finrank ℤ (Bruschlinsky.H1 F₂) := by
  obtain ⟨k₁, k₂, k, F, ν, hiso₁, hiso₂, hk, hν, ⟨e⟩⟩ :=
    exists_isSumPosition_isOrientedSpan_linearEquiv h₁ h₂
  refine ⟨k₁, k₂, k, F, ν, hiso₁, hiso₂, hk, hν, ?_⟩
  rw [e.finrank_eq]
  exact Module.finrank_prod_le_add ℤ _ _

end Knot
