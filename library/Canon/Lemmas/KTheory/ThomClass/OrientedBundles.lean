/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ThomClass.ThomNorm

/-!
# `K`-oriented vector bundles and generators on the fibres

An equivariant vector bundle over a compact Hausdorff space with a class on its total space is a
`K`-oriented vector bundle exactly when the restriction of the class to the fibre over each point
freely generates the `K`-group of the fibre with compact supports over the representation ring of
the stabiliser and, multiplied by its complex conjugate, is the Thom class of the complexified
fibre.  If the stabilisers are connected, the second condition says only that the restriction
generates over the integers without the action, so that the rank is even.

## Main results

* `KTheory.KOrientedBundle.exists_eq_iff_conjClass`: the criterion for every compact group.
* `KTheory.KOrientedBundle.exists_eq_iff_isFreeGenerator`: the criterion for connected stabilisers.
* `KTheory.KOrientedBundle.even_finrank`: the rank is even.
-/

namespace KTheory.KOrientedBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  {E : EquivariantVectorBundle G X} {u : E.totalK}

/-- The rank of a `K`-oriented vector bundle is even. -/
theorem even_finrank (N : KOrientedBundle G X) (x : X) : Even (Module.finrank ℝ (N.Fibre x)) := by
  obtain ⟨_, S, -⟩ := N.isThomClass x
  exact ⟨S.m, S.finrank_eq.trans (two_mul S.m)⟩

/-- A class on an equivariant vector bundle makes it a `K`-oriented vector bundle exactly when it is
a Thom class. -/
theorem exists_eq_iff_isThomClass :
    (∃ N : KOrientedBundle G X, (⟨N.toEquivariantVectorBundle, N.thomClass⟩ :
      Σ E : EquivariantVectorBundle G X, E.totalK) = ⟨E, u⟩) ↔ E.IsThomClass u := by
  refine ⟨?_, fun h => ⟨⟨E, u, h⟩, rfl⟩⟩
  rintro ⟨⟨E', u', h⟩, hN⟩
  cases hN
  exact h

/-- **`K`-oriented vector bundles over every compact group**: a class on an equivariant vector
bundle makes it a `K`-oriented vector bundle exactly when its restriction to the fibre over each
point freely generates the `K`-group of the fibre with compact supports over the representation ring
of the stabiliser and, multiplied by its complex conjugate, gives the Thom class of the exterior
algebra of the complexified fibre. -/
theorem exists_eq_iff_conjClass :
    (∃ N : KOrientedBundle G X, (⟨N.toEquivariantVectorBundle, N.thomClass⟩ :
      Σ E : EquivariantVectorBundle G X, E.totalK) = ⟨E, u⟩) ↔ ∀ x v,
      v = ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1 →
      IsFreeGenerator v ∧ ∃ (q : E.Fibre x → ℝ)
        (T : SpinorModule (MulAction.stabilizer G x) (E.Fibre x × E.Fibre x)
          fun w => q w.1 + q w.2), T.IsComplexification ∧
          (trivialPairing _ _ _).IsProduct v (conjClass v) T.thomClass :=
  exists_eq_iff_isThomClass.trans EquivariantVectorBundle.isThomClass_iff_conjClass

/-- **`K`-oriented vector bundles with connected stabilisers**: a class on an equivariant vector
bundle makes it a `K`-oriented vector bundle exactly when its restriction to the fibre over each
point freely generates the `K`-group of the fibre with compact supports, over the representation
ring of the stabiliser and, without the action, over the integers.  The second condition holds in
even rank only. -/
theorem exists_eq_iff_isFreeGenerator [∀ x : X, ConnectedSpace (MulAction.stabilizer G x)] :
    (∃ N : KOrientedBundle G X, (⟨N.toEquivariantVectorBundle, N.thomClass⟩ :
      Σ E : EquivariantVectorBundle G X, E.totalK) = ⟨E, u⟩) ↔ ∀ x,
      IsFreeGenerator ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1 ∧
      IsFreeGenerator (scalarRestrict (⊥ : Subgroup (MulAction.stabilizer G x))
        ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1) :=
  exists_eq_iff_isThomClass.trans EquivariantVectorBundle.isThomClass_iff_isFreeGenerator

end KTheory.KOrientedBundle
