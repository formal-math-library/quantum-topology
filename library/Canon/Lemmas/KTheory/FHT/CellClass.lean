/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellBottClass
import Canon.Lemmas.KTheory.FHT.CellTwist

/-!
# The classes of a cell over multiples of the Bott class

The class of a cell whose class on the compactification is the Bott class times sums of
characters is the same combination of the multiples of the class over the Bott class, which is a
generator pulled back from the trivial group up to sign.

## Main results

* `KTheory.CompactOperatorBundle.eq_sum_of_cellK_eq_exteriorMul`: the classes over the multiples
  of the Bott class.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable (K : Type*) {Y Q : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace Q] [MulAction K Q]
  (σ : CompactOperatorBundle K (WithTrivialAction K Y) ℂ Q)
  (S : SubMulAction K (WithTrivialAction K Y)) (hS : ∀ y, y ∈ S) (j : ℕ) {k : ℕ}
  (e : (Y × EuclideanSpace ℝ (Fin j)) ≃L[ℝ] (Fin (2 * k) → ℝ))

/-- **The classes of the cell over multiples of the Bott class.**  The class over the Bott class
times two sums of characters is the sum of the multiples of the class over the Bott class. -/
theorem eq_sum_of_cellK_eq_exteriorMul {A B : Type*} [Fintype A] [Fintype B] (a : A → ℤ)
    (χ : A → (K →* ℂ)) (hχ : ∀ s, Continuous (χ s)) (b : B → ℤ) (ω : B → (K →* ℂ))
    (hω : ∀ t, Continuous (ω t)) {w x : σ.PartK S j} (hw : cellK K σ S hS j w = bottClass K e)
    (hx : cellK K σ S hS j x =
      exteriorMul (WithTrivialAction K (Y × EuclideanSpace ℝ (Fin j)))
        (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id)
        (exteriorMul (WithTrivialAction K (Y × EuclideanSpace ℝ (Fin j)))
          (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) (bottClass K e)
          (∑ s, a s • charClass (χ s) (hχ s)))
        (∑ t, b t • charClass (ω t) (hω t))) :
    x = ∑ t, ∑ s, (b t * a s) • twistPart (hω t) σ S j (twistPart (hχ s) σ S j w) := by
  refine injective_cellK K σ S hS j (hx.trans ?_)
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
    mul_smul, cellK_twistPart, hw, Finset.smul_sum]

end KTheory.CompactOperatorBundle
