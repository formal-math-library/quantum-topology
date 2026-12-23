/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.NilpotentConjugate
import Canon.Lemmas.LanglandsTheory.LoopPosition.Cartan

/-!
# The Iwasawa decomposition of loops with values in a field extension

Let `G` be a split reductive group over `k` with a weight basis of a representation, and let `K` be
a field over `k`. Every loop of `G` over `K` becomes an arc after a multiplication by a loop with a
triangular matrix.

## Main results

* `HopfAlgebra.WeightRep.exists_mul_eq_toLoopGroup`
-/

universe u

open AlgebraicGeometry (LoopGroup ArcGroup)
open Multiplicative (ofAdd)
open scoped LaurentSeries PowerSeries TensorProduct

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  (V : WeightRep D.torus n) (b : D.P.Base) [Finite ι] [D.P.IsReduced] [Module.Finite ℤ X]

/-- **Loops are arcs up to triangular loops.** -/
theorem exists_mul_eq_toLoopGroup {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {K : Type u}
    [Field K] [Algebra k K] (g : LoopGroup k H K) :
    ∃ (p : LoopGroup k H K) (a : ArcGroup k H K), g * p = ArcGroup.toLoopGroup k H K a ∧
      ∀ i j, V.exps r i < V.exps r j → V.mat p i j = 0 := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Infinite K := .of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨D', hP, hT⟩ := D.exists_extension K
  obtain ⟨V', hc, hχ⟩ : ∃ V' : WeightRep D'.torus n, V'.c = (fun i j ↦ 1 ⊗ₜ V.c i j) ∧
      V'.χ = V.χ := by
    rw [hT]
    exact ⟨V.extension K, rfl, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : D'.P.Base, ∀ i, b'.IsPos i ↔ b.IsPos i := by
    rw [hP]
    exact ⟨b, fun _ ↦ Iff.rfl⟩
  have : D'.P.IsReduced := hP ▸ inferInstance
  obtain ⟨g', hg'⟩ := (extensionPoints H K K⸨X⸩).surjective g⁻¹
  obtain ⟨u, hu, y, h, hg⟩ := D'.exists_loopUnipotent_mul b' g'
  refine ⟨extensionPoints H K K⸨X⸩ (u * D'.tpow (ofAdd y)), extensionPoints H K K⟦X⟧ h⁻¹, ?_, ?_⟩
  · rw [← LanglandsTheory.extensionPoints_toLoopGroup, ← inv_inv g, ← hg', ← map_inv, ← map_mul, hg]
    congr 1
    rw [map_inv]
    group
  · intro i j hij
    have hmat : V.mat (extensionPoints H K K⸨X⸩ (u * D'.tpow (ofAdd y))) i j =
        V'.mat (u * D'.tpow (ofAdd y)) i j := by
      rw [mat_apply, mat_apply, hc]
      rfl
    rw [hmat, V'.mat_mul, V'.mat_tpow, Matrix.mul_diagonal]
    refine mul_eq_zero_of_left (not_not.1 fun hne ↦ ?_) _
    rcases (V'.isUnitriangular_mat b' hu).1.1 i j hne with rfl | h1
    · exact lt_irrefl _ hij
    · have h2 := h1.2 r fun i hi ↦ hP ▸ hr i ((hb' i).1 hi)
      rw [exps, exps, hχ, hP] at h2
      exact lt_asymm hij h2

end HopfAlgebra.WeightRep
