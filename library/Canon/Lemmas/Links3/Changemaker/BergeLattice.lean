/-
Changemakers whose lattice is of Berge type.
-/
import Canon.Lemmas.Links3.Changemaker.VertexBasis
import Canon.Lemmas.FurtherTheorems.BergeKnots.TableOfList
import Canon.Published3.Changemaker.BergeLattice

/-!
# Changemakers whose lattice is of Berge type

## Main results

* `Published3.isBergeLattice_perp`: a changemaker with a vertex basis whose pair is on the list.
-/

namespace Published3

open Matrix FurtherTheorems.BergeKnots

/-- The lattice of a changemaker with a vertex basis whose pair is on the Berge list. -/
theorem isBergeLattice_perp {n : ℕ} {σ : Fin (n + 1) → ℤ} (h : Greene.IsChangemaker σ)
    (hσ : Greene.HasBergeBasis σ) : IsBergeLattice (Greene.perp σ) := by
  obtain ⟨x, hx, hp⟩ := hσ
  obtain ⟨p, hp'⟩ := Int.eq_ofNat_of_zero_le (Greene.num_pos _ hx.two_le).le
  have hp0 : 0 < p := by exact_mod_cast hp' ▸ Greene.num_pos _ hx.two_le
  rw [hp', ← vertexBasisClass_eq_weightSum] at hp
  refine ⟨σ, ⟨h.zero_eq, h.monotone,
    (Greene.isChangemaker_iff_exists_subset_sum_eq h.zero_eq h.monotone).1 h⟩, rfl, x,
    (isVertexBasis_perp_iff h x).2 hx, p, ?_⟩
  rw [continuant, chainPair_eq]
  rcases hp with hp | hp
  · obtain ⟨k, hk, hpk⟩ := exists_isBergePair hp0 hp
    exact ⟨k, hpk, hp', .inl hk.symm⟩
  · obtain ⟨k, hk, hpk⟩ := exists_isBergePair hp0 hp
    exact ⟨k, hpk, hp', .inr (by simpa using hk.symm.neg)⟩

end Published3
