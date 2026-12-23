/-
The ends of a cobordism of links with an arc.
-/
import Canon.InstantonFloer.Cobordism

/-!
# The ends of a cobordism of links with an arc

On its two ends the data on a cobordism are those of the cylinders over the two links.

## Main results

* `SingularInstanton.CobordismData.complement_of_nonpos`,
  `SingularInstanton.CobordismData.complement_of_one_le`: the complements.
* `SingularInstanton.CobordismData.metric_of_nonpos`,
  `SingularInstanton.CobordismData.metric_of_one_le`: the metrics.
-/

open Metric Set
open scoped Quaternion

noncomputable section

namespace SingularInstanton.CobordismData

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {S : Set (ℝ × ℍ[ℝ])}
  {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} (c : CobordismData S a₁ a₀) {t : ℝ}

/-- On the incoming end the complement is that of the first link and its arc. -/
theorem complement_of_nonpos (ht : t ≤ 0) : c.complement t = Γ₁.complement := by
  ext x
  have h := Set.ext_iff.1 (c.sheet_ends.1 t ht) x
  simp only [mem_preimage, mem_ofPred_eq] at h
  simp only [complement, sliceComplement, ArcLink.complement, ArcLink.singularSet, mem_ofPred_eq,
    c.mem_iff_of_nonpos t ht, h, not_or]

/-- On the outgoing end the complement is that of the second link and its arc. -/
theorem complement_of_one_le (ht : 1 ≤ t) : c.complement t = Γ₀.complement := by
  ext x
  have h := Set.ext_iff.1 (c.sheet_ends.2 t ht) x
  simp only [mem_preimage, mem_ofPred_eq] at h
  simp only [complement, sliceComplement, ArcLink.complement, ArcLink.singularSet, mem_ofPred_eq,
    c.mem_iff_of_one_le t ht, h, not_or]

/-- On the incoming end the metric is the product with the metric of the first link. -/
theorem metric_of_nonpos (ht : t ≤ 0) {x : ℍ[ℝ]} (hx : x ∈ Γ₁.complement) :
    c.metric t x = productGram (a₁.metric x) :=
  c.metric_ends.1 t ht x hx.1 fun i θ e => hx.2 (.inl ⟨i, θ, e⟩)

/-- On the outgoing end the metric is the product with the metric of the second link. -/
theorem metric_of_one_le (ht : 1 ≤ t) {x : ℍ[ℝ]} (hx : x ∈ Γ₀.complement) :
    c.metric t x = productGram (a₀.metric x) :=
  c.metric_ends.2 t ht x hx.1 fun i θ e => hx.2 (.inl ⟨i, θ, e⟩)

end SingularInstanton.CobordismData
