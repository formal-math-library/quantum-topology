/-
The opposite of an orientation on chains.
-/
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.SelfPairing
import Mathlib.Data.Finsupp.Pointwise

/-!
# The opposite orientation

The chains whose negatives represent an orientation represent the opposite orientation, and the
intersection form changes its sign.

## Main results

* `AlgebraicTopology.IsOrientation.reverse`, `AlgebraicTopology.Oriented.selfPairing_reverse`.
-/

open Set Module

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {M : Type} [TopologicalSpace M] {n k : ℕ} {O : singularChain M n → M → Prop}

/-- The chains with negatives representing an orientation represent an orientation. -/
theorem IsOrientation.reverse (hO : IsOrientation O) (hn : n ≠ 0) :
    IsOrientation fun z x => O (-z) x := by
  obtain ⟨R, hRR, hdet⟩ := exists_linearIsometryEquiv_det_neg hn
  intro x
  obtain ⟨e, hx, he⟩ := hO x
  exact ⟨e.transHomeomorph R.toHomeomorph, hx, fun y hy z =>
    (he y hy (-z)).trans (isOrientationCycleAt_transHomeomorph_iff_neg (e := e) hRR hdet hy z).symm⟩

namespace Oriented

variable [T2Space M] [CompactSpace M]

/-- The intersection form of the opposite orientation is the negative form. -/
theorem selfPairing_reverse (hO : IsOrientation O) (hO' : IsOrientation fun z x => O (-z) x)
    (hk : k + k = n) : selfPairing hO' hk = -selfPairing hO hk := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO isCompact_univ
  have hv : IsVanishingOn ψ (univ : Set M)ᶜ := by
    rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  have hz' : IsOrientedFundamentalChain (fun z x => O (-z) x) (univ : Set M) (-z) :=
    ⟨by rw [map_neg]; exact Submodule.neg_mem _ hz.1, fun x hx => by
      show O (- -z) x
      rw [neg_neg]
      exact hz.2 x hx⟩
  rw [selfPairing_mk_eq hO' hk hφ hψ isCompact_univ hv hz', LinearMap.neg_apply,
    LinearMap.neg_apply, selfPairing_mk_eq hO hk hφ hψ isCompact_univ hv hz, map_neg]

end Oriented

end FurtherProofs.RationalSurgery.AlgebraicTopology
