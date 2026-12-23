/-
The values of closed dotted surfaces respect the local relations.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ClosedValue

/-!
# Closed dotted surfaces and the local relations

The value of a closed surface with dots, a polynomial over `𝔽₂`, respects the sphere relation, the
dot relation and the neck-cutting relation in a window of space.

## Main results

* `Supplements.closedValue_eq_zero_of_sphere`
* `Supplements.closedValue_eq_of_dottedSphere`
* `Supplements.closedValue_eq_add_of_neck`
-/

open Set Topology FurtherNotions ComparisonTheorems.WehrliEmbedded
open FurtherNotions.AnnularCobordism (sphere neck caps)

namespace Supplements

variable {e : ℂ × ℝ → ℂ × ℝ} {p q : ℂ × ℝ} {F F₁ F₂ P P₁ P₂ : Set (ℂ × ℝ)}

/-- A surface with a split sphere without dots has the value zero. -/
theorem closedValue_eq_zero_of_sphere (he : IsOpenEmbedding e) (hF : IsHypersurface F)
    (hFc : IsCompact F) (h : e ⁻¹' F = sphere) (hP : e ⁻¹' P = ∅) : closedValue F P = 0 := by
  have h1 : P ∩ e '' sphere = ∅ := by rw [← image_preimage_inter, hP, empty_inter, image_empty]
  rw [closedValue_of_sphere hF hFc he h, h1, ncard_empty, closedFactor, if_neg (by simp), zero_mul]

/-- A split sphere with one dot does not change the value. -/
theorem closedValue_eq_of_dottedSphere (he : IsOpenEmbedding e) (hF : IsHypersurface F)
    (hFc : IsCompact F) (hPF : P ⊆ F) (h : e ⁻¹' F = sphere) (hP : e ⁻¹' P = {p})
    (h₁ : e ⁻¹' F₁ = ∅) (hF₁ : F \ range e = F₁ \ range e) (hP₁ : P \ range e = P₁ \ range e) :
    closedValue F P = closedValue F₁ P₁ := by
  have hp : p ∈ sphere := h.subset (hPF (hP.symm.subset rfl))
  have h1 : P ∩ e '' sphere = {e p} := by
    rw [← image_preimage_inter, hP, inter_eq_left.2 (singleton_subset_iff.2 hp), image_singleton]
  have h2 : F \ range e = F₁ := by
    rw [hF₁, sdiff_eq_left, disjoint_right]
    rintro _ ⟨q, rfl⟩ hq
    exact h₁.subset hq
  rw [closedValue_of_sphere hF hFc he h, h1, ncard_singleton, closedFactor, if_pos (by simp),
    pow_zero, one_mul, h2]
  refine closedValue_congr fun x hx => ?_
  have h3 : x ∉ range e := (h2.symm.subset hx).2
  simpa [h3] using Set.ext_iff.1 hP₁ x

/-- The value of a surface with a neck is the sum of the values of the two surfaces in which the
neck is cut and one of the two caps carries a dot. -/
theorem closedValue_eq_add_of_neck (he : IsOpenEmbedding e) (hp : 0 < p.2) (hq : q.2 < 0)
    (hF : IsHypersurface F) (hFc : IsCompact F) (hPf : P.Finite) (h : e ⁻¹' F = neck)
    (hP : e ⁻¹' P = ∅) (h₁ : IsHypersurface F₁) (hc₁ : IsCompact F₁) (hPF₁ : P₁ ⊆ F₁)
    (hF₁ : e ⁻¹' F₁ = caps) (hP₁ : e ⁻¹' P₁ = {p}) (ho₁ : F \ range e = F₁ \ range e)
    (hd₁ : P \ range e = P₁ \ range e) (hPF₂ : P₂ ⊆ F₂) (hF₂ : e ⁻¹' F₂ = caps)
    (hP₂ : e ⁻¹' P₂ = {q}) (ho₂ : F \ range e = F₂ \ range e) (hd₂ : P \ range e = P₂ \ range e) :
    closedValue F P = closedValue F₁ P₁ + closedValue F₂ P₂ := by
  have hdis : Disjoint P (range e) := by
    rw [disjoint_iff_inter_eq_empty, ← image_preimage_eq_inter_range, hP, image_empty]
  have key : ∀ {Q : Set (ℂ × ℝ)} {r : ℂ × ℝ}, e ⁻¹' Q = {r} → P \ range e = Q \ range e →
      Q = insert (e r) P := fun {Q r} hQ h => by
    rw [← inter_union_sdiff Q (range e), ← h, hdis.sdiff_eq_left, ← image_preimage_eq_inter_range,
      hQ, image_singleton, singleton_union]
  have h12 : F₂ = F₁ := by
    rw [← inter_union_sdiff F₂ (range e), ← inter_union_sdiff F₁ (range e), ← ho₁, ← ho₂,
      ← image_preimage_eq_inter_range, ← image_preimage_eq_inter_range, hF₁, hF₂]
  rw [key hP₁ hd₁, key hP₂ hd₂, h12]
  exact closedValue_of_neck hF hFc h₁ hc₁ he h hF₁ ho₁ hPf hdis
    (hF₁.subset (hPF₁ (hP₁.symm.subset rfl))) hp (hF₂.subset (hPF₂ (hP₂.symm.subset rfl))) hq

end Supplements
