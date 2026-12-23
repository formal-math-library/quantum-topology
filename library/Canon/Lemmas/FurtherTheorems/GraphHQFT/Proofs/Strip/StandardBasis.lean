/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.DualBases

/-!
# Sums over the standard vectors

The vectors `vec` and `covec` between two objects are dual bases under the trace of composites.  So
a sum over them of coordinates times a multilinear function is a value of this function, and a sum
over pairs of dual vectors does not depend on the basis.

## Main results

* `MultilinearMap.finsum_eq`: multilinear functions of sums.
* `FurtherTheory.GraphHQFT.finsum_contract`: the sum over the states of a family.
* `FurtherTheory.GraphHQFT.finsum_dual_iso`: sums over dual vectors and isomorphisms.
-/

open CategoryTheory
open StateSum (sphericalTrace)

universe w v u

noncomputable section

section Multilinear

variable {k : Type*} [CommSemiring k] {H : Type*}

/-- A sum over families of numbers that vanishes for large numbers. -/
theorem finsum_eq_sum_piFinset {M : Type*} [AddCommMonoid M] [Fintype H] [DecidableEq H] (N : H → ℕ)
    {f : (H → ℕ) → M} (hf : ∀ n h, N h ≤ n h → f n = 0) :
    ∑ᶠ n, f n = ∑ n ∈ Fintype.piFinset fun h => Finset.range (N h), f n := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
  exact fun h => not_le.1 fun hle => hn (hf n h hle)

/-- **A multilinear function of sums** over numbers. -/
theorem MultilinearMap.finsum_eq [Finite H] {V : H → Type*} [∀ h, AddCommMonoid (V h)]
    [∀ h, Module k (V h)]
    (Θ : MultilinearMap k V k) (N : H → ℕ) {b : ∀ h, ℕ → V h} (hb : ∀ h n, N h ≤ n → b h n = 0)
    {c : H → ℕ → k} {x : ∀ h, V h} (hx : ∀ h, ∑ n ∈ Finset.range (N h), c h n • b h n = x h) :
    ∑ᶠ n : H → ℕ, (∏ᶠ h, c h (n h)) * Θ (fun h => b h (n h)) = Θ x := by
  classical
  have := Fintype.ofFinite H
  rw [finsum_eq_sum_piFinset N fun n h hn => by
    rw [Θ.map_coord_zero h (hb h _ hn), mul_zero], ← funext hx, Θ.map_sum_finset]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Θ.map_smul_univ, finprod_eq_prod_of_fintype, smul_eq_mul]

end Multilinear

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] (hC : IsNonDegenerate C)

include hC

/-- A morphism in the standard vectors. -/
theorem sum_vec {X Y : C} (x : X ⟶ Y) : ∑ n ∈ Finset.range (Module.finrank k (X ⟶ Y)),
    sphericalTrace k X (x ≫ covec k X Y n) • vec k X Y n = x := by
  rw [← Fin.sum_univ_eq_sum_range fun n => sphericalTrace k X (x ≫ covec k X Y n) • vec k X Y n]
  exact sum_trace_covec hC x

/-- A morphism in the dual standard vectors. -/
theorem sum_covec {X Y : C} (y : Y ⟶ X) : ∑ n ∈ Finset.range (Module.finrank k (X ⟶ Y)),
    sphericalTrace k X (vec k X Y n ≫ y) • covec k X Y n = y := by
  rw [← Fin.sum_univ_eq_sum_range fun n => sphericalTrace k X (vec k X Y n ≫ y) • covec k X Y n]
  exact sum_trace_vec hC y

variable {H : Type*} [Finite H] {X Y Y' : H → C}

/-- **The sum over the states of a family of morphisms**: coordinates times a multilinear function
of the standard vectors. -/
theorem finsum_contract (x : ∀ h, X h ⟶ Y h)
    (Θ : MultilinearMap k (fun h => X h ⟶ Y h) k) :
    ∑ᶠ n : H → ℕ, (∏ᶠ h, sphericalTrace k (X h) (x h ≫ covec k (X h) (Y h) (n h))) *
      Θ (fun h => vec k (X h) (Y h) (n h)) = Θ x :=
  Θ.finsum_eq (fun h => Module.finrank k (X h ⟶ Y h)) (fun _ _ => vec_eq_zero) fun _ => sum_vec hC _

/-- **Sums over dual vectors and isomorphisms**: the standard vectors may be taken on both sides of
isomorphisms, for a function that is multilinear in the vectors and in the dual vectors. -/
theorem finsum_dual_iso (φ : ∀ h, Y h ≅ Y' h)
    (T : (∀ h, X h ⟶ Y' h) → (∀ h, Y' h ⟶ X h) → k)
    (hT : ∀ v, ∃ Φ : MultilinearMap k (fun h => X h ⟶ Y' h) k, ∀ u, Φ u = T u v)
    (hT' : ∀ u, ∃ Φ : MultilinearMap k (fun h => Y' h ⟶ X h) k, ∀ v, Φ v = T u v) :
    ∑ᶠ n : H → ℕ, T (fun h => vec k (X h) (Y' h) (n h)) (fun h => covec k (X h) (Y' h) (n h)) =
      ∑ᶠ n : H → ℕ, T (fun h => vec k (X h) (Y h) (n h) ≫ (φ h).hom)
        fun h => (φ h).inv ≫ covec k (X h) (Y h) (n h) := by
  classical
  have := Fintype.ofFinite H
  have h₁ : ∀ n : H → ℕ, T (fun h => vec k (X h) (Y' h) (n h))
      (fun h => covec k (X h) (Y' h) (n h)) = ∑ᶠ m : H → ℕ, (∏ᶠ h, sphericalTrace k (X h)
        (vec k (X h) (Y' h) (n h) ≫ (φ h).inv ≫ covec k (X h) (Y h) (m h))) *
          T (fun h => vec k (X h) (Y h) (m h) ≫ (φ h).hom) fun h => covec k (X h) (Y' h) (n h) := by
    intro n
    obtain ⟨Φ, hΦ⟩ := hT fun h => covec k (X h) (Y' h) (n h)
    simp only [← hΦ]
    refine (Φ.finsum_eq (fun h => Module.finrank k (X h ⟶ Y h))
      (b := fun h m => vec k (X h) (Y h) m ≫ (φ h).hom) (c := fun h m => sphericalTrace k (X h)
        (vec k (X h) (Y' h) (n h) ≫ (φ h).inv ≫ covec k (X h) (Y h) m)) (fun h m hm => ?_)
          fun h => ?_).symm
    · rw [vec_eq_zero hm, Limits.zero_comp]
    · have := congrArg (· ≫ (φ h).hom) (sum_vec (k := k) hC (vec k (X h) (Y' h) (n h) ≫ (φ h).inv))
      simpa only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, Iso.inv_hom_id,
        Category.comp_id] using this
  have h₂ : ∀ m : H → ℕ, T (fun h => vec k (X h) (Y h) (m h) ≫ (φ h).hom)
      (fun h => (φ h).inv ≫ covec k (X h) (Y h) (m h)) = ∑ᶠ n : H → ℕ, (∏ᶠ h, sphericalTrace k (X h)
        (vec k (X h) (Y' h) (n h) ≫ (φ h).inv ≫ covec k (X h) (Y h) (m h))) *
          T (fun h => vec k (X h) (Y h) (m h) ≫ (φ h).hom) fun h => covec k (X h) (Y' h) (n h) := by
    intro m
    obtain ⟨Φ, hΦ⟩ := hT' fun h => vec k (X h) (Y h) (m h) ≫ (φ h).hom
    simp only [← hΦ]
    exact (Φ.finsum_eq (fun h => Module.finrank k (X h ⟶ Y' h)) (fun _ _ => covec_eq_zero)
      fun h => sum_covec hC _).symm
  have h₀ : ∀ n m : H → ℕ, ∀ h, Module.finrank k (X h ⟶ Y' h) ≤ n h ∨
      Module.finrank k (X h ⟶ Y h) ≤ m h → (∏ᶠ h, sphericalTrace k (X h)
        (vec k (X h) (Y' h) (n h) ≫ (φ h).inv ≫ covec k (X h) (Y h) (m h))) = 0 := by
    intro n m h hn
    rw [finprod_eq_prod_of_fintype]
    refine Finset.prod_eq_zero (Finset.mem_univ h) ?_
    rcases hn with hn | hn
    · rw [vec_eq_zero hn, Limits.zero_comp, map_zero]
    · rw [covec_eq_zero hn, Limits.comp_zero, Limits.comp_zero, map_zero]
  simp only [h₁, h₂]
  rw [finsum_eq_sum_piFinset (fun h => Module.finrank k (X h ⟶ Y' h)) fun n h hn =>
      finsum_eq_zero_of_forall_eq_zero fun m => by rw [h₀ n m h (.inl hn), zero_mul],
    finsum_eq_sum_piFinset (fun h => Module.finrank k (X h ⟶ Y h)) fun m h hm =>
      finsum_eq_zero_of_forall_eq_zero fun n => by rw [h₀ n m h (.inr hm), zero_mul]]
  have h₃ := fun n : H → ℕ => finsum_eq_sum_piFinset (fun h => Module.finrank k (X h ⟶ Y h))
    (f := fun m : H → ℕ => (∏ᶠ h, sphericalTrace k (X h)
        (vec k (X h) (Y' h) (n h) ≫ (φ h).inv ≫ covec k (X h) (Y h) (m h))) *
          T (fun h => vec k (X h) (Y h) (m h) ≫ (φ h).hom) fun h => covec k (X h) (Y' h) (n h))
    fun m h hm => by rw [h₀ n m h (.inr hm), zero_mul]
  have h₄ := fun m : H → ℕ => finsum_eq_sum_piFinset (fun h => Module.finrank k (X h ⟶ Y' h))
    (f := fun n : H → ℕ => (∏ᶠ h, sphericalTrace k (X h)
        (vec k (X h) (Y' h) (n h) ≫ (φ h).inv ≫ covec k (X h) (Y h) (m h))) *
          T (fun h => vec k (X h) (Y h) (m h) ≫ (φ h).hom) fun h => covec k (X h) (Y' h) (n h))
    fun n h hn => by rw [h₀ n m h (.inl hn), zero_mul]
  simp only [h₃, h₄]
  exact Finset.sum_comm

end FurtherTheory.GraphHQFT

end
