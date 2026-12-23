/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Restrictions of a product given by structure constants

Let `mid` be the bilinear map on the free module on a set `Θ` with the structure constants `α`.  A
bilinear map on the span of a part `S` of `Θ` is the restriction of `mid` exactly when it has the
constants `α` and none of them leads out of `S`.

## Main statements

* `FurtherTheory.MiddleProduct.restriction_iff`.
-/

namespace FurtherTheory.MiddleProduct

variable {k L : Type*} [CommRing k] {Θ S : Set L} {α : L → L → L → k → Prop}

/-- A bilinear map `mul` on the span of a part `S` of `Θ` has the structure constants `α` of the
bilinear map `mid` on the span of `Θ`, and none of them leads out of `S`, exactly when `mul` is the
restriction of `mid`. -/
theorem restriction_iff (mul : LinearMap.BilinMap k (S →₀ k) (S →₀ k))
    (mid : LinearMap.BilinMap k (Θ →₀ k) (Θ →₀ k))
    (hmid : ∀ p q : Θ, ∀ r c, α p q r c ↔
      c = Finsupp.mapDomain Subtype.val (mid (Finsupp.single p 1) (Finsupp.single q 1)) r) :
    (S ⊆ Θ ∧ (∀ p q : S, ∀ r ∉ S, α p q r 0) ∧
      ∀ p q r : S, α p q r (mul (Finsupp.single p 1) (Finsupp.single q 1) r)) ↔
    ∃ hS : S ⊆ Θ, ∀ u v, Finsupp.mapDomain (Set.inclusion hS) (mul u v) =
      mid (Finsupp.mapDomain (Set.inclusion hS) u) (Finsupp.mapDomain (Set.inclusion hS) v) := by
  have hval : ∀ (hS : S ⊆ Θ) (x : S →₀ k), Finsupp.mapDomain Subtype.val
      (Finsupp.mapDomain (Set.inclusion hS) x) = Finsupp.mapDomain Subtype.val x := fun hS x =>
    Finsupp.mapDomain_comp.symm
  have hin : ∀ (x : S →₀ k) (r : S), Finsupp.mapDomain Subtype.val x r.1 = x r := fun x r =>
    Finsupp.mapDomain_apply Subtype.val_injective x r
  have hout : ∀ (x : S →₀ k) {r : L}, r ∉ S → Finsupp.mapDomain Subtype.val x r = 0 :=
    fun x r hr => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨r', e⟩ => hr (e ▸ r'.2)
  rw [← exists_prop]
  refine exists_congr fun hS => ?_
  have key : ∀ (p q : S) r c, α p q r c ↔ c = Finsupp.mapDomain Subtype.val
      (mid (Finsupp.mapDomain (Set.inclusion hS) (Finsupp.single p 1))
        (Finsupp.mapDomain (Set.inclusion hS) (Finsupp.single q 1))) r := fun p q r c => by
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    exact hmid (Set.inclusion hS p) (Set.inclusion hS q) r c
  simp only [key]
  constructor
  · rintro ⟨hcl, hmul⟩ u v
    set incl : (S →₀ k) →ₗ[k] (Θ →₀ k) := Finsupp.lmapDomain k k (Set.inclusion hS)
    suffices e : mul.compr₂ incl = mid.compl₁₂ incl incl from LinearMap.congr_fun₂ e u v
    refine Finsupp.lhom_ext fun p c => Finsupp.lhom_ext fun q c' => ?_
    rw [← Finsupp.smul_single_one p c, ← Finsupp.smul_single_one q c']
    simp only [map_smul, LinearMap.smul_apply]
    congr 2
    refine Finsupp.mapDomain_injective Subtype.val_injective (Finsupp.ext fun r => ?_)
    change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) r = _
    rw [hval]
    by_cases hr : r ∈ S
    · exact (hin _ ⟨r, hr⟩).trans (hmul p q ⟨r, hr⟩)
    · exact (hout _ hr).trans (hcl p q r hr)
  · intro h
    simp only [← h, hval]
    exact ⟨fun p q r hr => (hout _ hr).symm, fun p q r => (hin _ r).symm⟩

end FurtherTheory.MiddleProduct
