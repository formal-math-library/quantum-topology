/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.Matchings
import Canon.MarkedSurface.BandGraph.Collection

/-!
# Every crossing record has one element

The snake graph of a path of triangles with a crossing has one minimal matching and each perfect
matching one height set, so the weighted sum over the perfect matchings, divided by the crossing
monomial and by the sum of the height monomials in the semifield, is one element.

## Main results

* `FurtherTheory.existsUnique_isMatchingQuotient`: existence and uniqueness.
-/

open ClusterAlgebra Cluster MarkedSurface
open scoped Classical

noncomputable section

namespace FurtherTheory

variable {P F ι Δ E : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- **The snake graph of a path with a crossing gives exactly one element.** -/
theorem existsUnique_isMatchingQuotient (S₀ : SemifieldSeed P F ι) {side : Δ → Fin 3 → ι ⊕ E}
    {d : ℕ} (hd : 0 < d) (q : CrossingPath side d) :
    ∃! z, ∃ Pmin J s, IsMatchingQuotient S₀ q Pmin J s z := by
  obtain ⟨Pmin, hmin, hu⟩ := q.existsUnique_isMinimalMatching hd
  choose! J hJ hJu using fun Q (hQ : q.IsPerfectMatching Q) => q.existsUnique_isHeightSet hmin hQ
  have hmem : ∀ Q, Q ∈ q.perfectMatchings ↔ q.IsPerfectMatching Q := fun Q => by
    simp [CrossingPath.perfectMatchings]
  obtain ⟨s, hs⟩ : ∃ s : P, (s : WithZero P) =
      ∑ Q ∈ q.perfectMatchings, ((∏ j ∈ J Q, S₀.y (q.label j) : P) : WithZero P) :=
    Finset.sum_induction_nonempty _ (fun x => ∃ s : P, (s : WithZero P) = x)
      (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, WithZero.coe_add a b⟩)
      ⟨Pmin, (hmem _).2 hmin.1⟩ fun Q _ => ⟨_, rfl⟩
  have hne : SemifieldSeed.coeff s * (∏ j, S₀.x (q.label j)) ≠ (0 : F) :=
    mul_ne_zero ((Group.isUnit s).map _).ne_zero
      (Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _)
  refine ⟨_, ⟨Pmin, J, s, hmin, hJ, hs, mul_div_cancel₀ _ hne⟩, ?_⟩
  rintro z ⟨Pmin', J', s', hmin', hJ', hs', he⟩
  obtain rfl := hu _ hmin'
  have h : ∀ Q ∈ q.perfectMatchings, J' Q = J Q := fun Q hQ =>
    hJu Q ((hmem Q).1 hQ) _ (hJ' Q ((hmem Q).1 hQ))
  rw [Finset.sum_congr rfl fun Q hQ => by rw [h Q hQ]] at hs' he
  obtain rfl : s' = s := WithZero.coe_inj.1 (hs'.trans hs.symm)
  exact (eq_div_iff hne).2 ((mul_comm _ _).trans he)

end FurtherTheory

end
