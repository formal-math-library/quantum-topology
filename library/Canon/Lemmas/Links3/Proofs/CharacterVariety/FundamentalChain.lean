/-
Two cycles for the fundamental class of a surface group.
-/
import Canon.Other.Proofs.CharacterVariety.GoldmanForm
import Canon.Lemmas.Goldman.Parabolic.RelatorChain
import Canon.Lemmas.Links3.Goldman.FoxChain
import Canon.Published3.Goldman.FundamentalCycle

/-!
# Two cycles for the fundamental class of a surface group

`Canon.CharacterVariety.fundamentalChain a b` multiplies out every commutator `⁅aᵢ, bᵢ⁆` by itself
and then the commutators.  It is a cycle only up to the degenerate cells `(1, 1)`, two for every
handle. `Published3.surfaceFundamentalCycle a b` is the cycle that the Fox derivatives of the
relation give. Both have the same homology class.

## Main results

* `Published3.Links.FundamentalChain.sub_surfaceFundamentalCycle_mem`: the difference of the two
  chains is a boundary.
* `Published3.Links.FundamentalChain.exists_H2π_eq`: the two classes are equal.
-/

open groupHomology Canon.CharacterVariety
open scoped commutatorElement

namespace Published3.Links.FundamentalChain

variable {π : Type} [Group π] {g : ℕ}

/-- The two chains of a commutator `⁅x, y⁆` that comes after the product `P` differ by a boundary
and by twice the cell `(1, 1)`. -/
theorem commutator_mem (P x y : π) :
    (Finsupp.single (x, y) 1 + Finsupp.single (x * y, x⁻¹) 1 - Finsupp.single (x, x⁻¹) 1 +
      Finsupp.single (x * y * x⁻¹, y⁻¹) 1 - Finsupp.single (y, y⁻¹) 1 +
      Finsupp.single (P, ⁅x, y⁆) 1 - Finsupp.single (1, 1) 2 -
      (Finsupp.single (P, x) 1 + Finsupp.single (P * x, y) 1 -
        Finsupp.single (P * (x * y * x⁻¹), x) 1 - Finsupp.single (P * ⁅x, y⁆, y) 1) :
      π × π →₀ ℤ) ∈ boundaries₂ (Rep.trivial ℤ π ℤ) := by
  have hB : ∀ a b c : π, (Finsupp.single (b, c) 1 - Finsupp.single (a * b, c) 1 +
      Finsupp.single (a, b * c) 1 - Finsupp.single (a, b) 1 : π × π →₀ ℤ) ∈
        boundaries₂ (Rep.trivial ℤ π ℤ) := fun a b c =>
    ⟨Finsupp.single (a, b, c) 1, (d₃₂_single (A := Rep.trivial ℤ π ℤ) (a, b, c) 1).trans (by simp)⟩
  have h := Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (hB P x (y * (x⁻¹ * y⁻¹))) (hB (P * x) y (x⁻¹ * y⁻¹))) (hB (P * x * y) x⁻¹ y⁻¹))
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (hB x y (x⁻¹ * y⁻¹)) (hB (x * y) x⁻¹ y⁻¹))
      (hB (P * x * y * x⁻¹) x x⁻¹)) (hB (P * (x * y * x⁻¹ * y⁻¹)) y y⁻¹))
      (hB (P * x * y * x⁻¹) 1 1)) (hB (P * (x * y * x⁻¹ * y⁻¹)) 1 1))
  convert h using 1
  rw [commutatorElement_def, show (2 : ℤ) = 1 + 1 from rfl, Finsupp.single_add]
  simp only [mul_assoc, mul_one, inv_mul_cancel, mul_inv_cancel]
  abel

/-- **Two cycles for the fundamental class.**  The chain of the proofs, less the cell `(1, 1)` twice
for every handle, differs from the official cycle by a boundary. -/
theorem sub_surfaceFundamentalCycle_mem (a b : Fin g → π) :
    fundamentalChain a b - Finsupp.single (1, 1) (2 * g : ℤ) - surfaceFundamentalCycle a b ∈
      boundaries₂ (Rep.trivial ℤ π ℤ) := by
  have h := Submodule.sum_mem (boundaries₂ (Rep.trivial ℤ π ℤ))
    fun (i : Fin g) (_ : i ∈ Finset.univ) => commutator_mem (commutatorPrefix a b i) (a i) (b i)
  have h2 : (Finsupp.single (1, 1) (2 * g : ℤ) : π × π →₀ ℤ) =
      ∑ _ : Fin g, Finsupp.single (1, 1) 2 := by
    simp [mul_comm]
  rwa [h2, surfaceFundamentalCycle_eq, fundamentalChain, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]

/-- If the product of the commutators is `1`, the official chain is a cycle: it differs by a
boundary from the chain of the relation, whose boundary is known. -/
theorem surfaceFundamentalCycle_mem (a b : Fin g → π)
    (h : (List.ofFn fun i => ⁅a i, b i⁆).prod = 1) :
    surfaceFundamentalCycle a b ∈ cycles₂ (Rep.trivial ℤ π ℤ) := by
  have h₁ := Submodule.add_mem _
    (mem_cycles₂_of_mem_boundaries₂ _ (surfaceFundamentalCycle_sub_relatorChain_mem a b ![]))
    (LinearMap.mem_ker.2 ((Goldman.d₂₁_relatorChain (a := a) (b := b) (c := ![]) (by
      rw [Goldman.commutatorPrefix_self, h, List.ofFn_zero, List.prod_nil, mul_one])).trans
        (by simp)))
  rwa [sub_add_cancel] at h₁

/-- **The fundamental class of a surface group.**  If the product of the commutators is `1`, the
chain of the proofs, less the degenerate cells `(1, 1)`, is a cycle, and it has the same class in
the second homology group as the official cycle. -/
theorem exists_H2π_eq (a b : Fin g → π) (h : (List.ofFn fun i => ⁅a i, b i⁆).prod = 1) :
    ∃ hc : fundamentalChain a b - Finsupp.single (1, 1) (2 * g : ℤ) ∈ cycles₂ (Rep.trivial ℤ π ℤ),
      H2π (Rep.trivial ℤ π ℤ) ⟨_, hc⟩ = H2π (Rep.trivial ℤ π ℤ) ⟨surfaceFundamentalCycle a b,
        surfaceFundamentalCycle_mem a b h⟩ := by
  have h1 := sub_surfaceFundamentalCycle_mem a b
  have h2 := Submodule.add_mem _ (mem_cycles₂_of_mem_boundaries₂ _ h1)
    (surfaceFundamentalCycle_mem a b h)
  rw [sub_add_cancel] at h2
  exact ⟨h2, (H2π_eq_iff _ _).2 h1⟩

end Published3.Links.FundamentalChain
