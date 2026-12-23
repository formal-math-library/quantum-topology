/-
The class in the second homology of a group of a product of commutators equal to one.
-/
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# The second homology class of a product of commutators

A list of pairs `(aᵢ, bᵢ)` of elements of a group `G` with `[a₁, b₁] ⋯ [aₙ, bₙ] = 1` gives a
two-cycle of the inhomogeneous chains of `G` with trivial integral coefficients.  For two
homomorphisms `A`, `B` of `G` to the integers the cochain `(g, h) ↦ A g * B h` is a cocycle, and
its value on this cycle is `∑ (A aᵢ * B bᵢ - A bᵢ * B aᵢ)`.

## Main definitions

* `groupHomology.homPairing A B`: the value of the cocycle on two-chains.
* `groupHomology.commutatorChain p L`: the two-chain of a list of pairs read from `p`.

## Main results

* `groupHomology.commutatorChain_mem_cycles₂`
* `groupHomology.homPairing_commutatorChain`
* `groupHomology.homPairing_eq_of_H2π_eq`
-/

open Finsupp

noncomputable section

namespace groupHomology

variable {G : Type} [Group G]

/-- The value of the product of two homomorphisms to the integers on two-chains. -/
def homPairing (A B : G →* Multiplicative ℤ) : (G × G →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun x => ((A x.1).toAdd * (B x.2).toAdd) • LinearMap.id

/-- The pairing on a single two-chain. -/
@[simp]
theorem homPairing_single (A B : G →* Multiplicative ℤ) (x : G × G) (n : ℤ) :
    homPairing A B (single x n) = (A x.1).toAdd * (B x.2).toAdd * n := by
  simp [homPairing, mul_assoc]

/-- The product of two homomorphisms to the integers vanishes on boundaries. -/
theorem homPairing_d₃₂ (A B : G →* Multiplicative ℤ) (y : G × G × G →₀ ℤ) :
    homPairing A B (d₃₂ (Rep.trivial ℤ G ℤ) y) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single x n =>
    rw [d₃₂_single]
    simp [map_add, map_sub]
    ring

/-- Cycles with one class have one value. -/
theorem homPairing_eq_of_H2π_eq (A B : G →* Multiplicative ℤ)
    {z z' : cycles₂ (Rep.trivial ℤ G ℤ)}
    (h : H2π (Rep.trivial ℤ G ℤ) z = H2π (Rep.trivial ℤ G ℤ) z') :
    homPairing A B z.1 = homPairing A B z'.1 := by
  obtain ⟨y, hy⟩ := (H2π_eq_iff _ _).1 h
  refine sub_eq_zero.1 ?_
  rw [← map_sub]
  exact hy ▸ homPairing_d₃₂ A B y

/-- Naturality of the value. -/
theorem homPairing_mapDomain {H : Type} [Group H] (f : G →* H) (A B : H →* Multiplicative ℤ)
    (z : G × G →₀ ℤ) :
    homPairing A B (mapDomain (Prod.map f f) z) = homPairing (A.comp f) (B.comp f) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [mapDomain_add, map_add, hu, hv]
  | single x n => simp [mapDomain_single]

/-- The two-chain of the commutator of `a` and `b` read from `p`. -/
def commutatorBlock (p a b : G) : G × G →₀ ℤ :=
  single (p, a) 1 + single (p * a, b) 1 + single (p * a * b, a⁻¹) 1 +
    single (p * a * b * a⁻¹, b⁻¹) 1 - single (a, a⁻¹) 1 - single (b, b⁻¹) 1 - single (1, 1) 2

/-- The two-chain of a list of pairs, their commutators read in turn from `p`. -/
def commutatorChain : G → List (G × G) → (G × G →₀ ℤ)
  | _, [] => 0
  | p, (a, b) :: L => commutatorBlock p a b + commutatorChain (p * a * b * a⁻¹ * b⁻¹) L

/-- The differential of a two-simplex with integral coefficients. -/
theorem d₂₁_single_trivial (g h : G) (n : ℤ) :
    d₂₁ (Rep.trivial ℤ G ℤ) (single (g, h) n : G × G →₀ ℤ) =
      (single h n - single (g * h) n + single g n : G →₀ ℤ) :=
  (d₂₁_single (A := Rep.trivial ℤ G ℤ) (g, h) n).trans (by simp)

/-- The boundary of the chain of one commutator. -/
theorem d₂₁_commutatorBlock (p a b : G) :
    d₂₁ (Rep.trivial ℤ G ℤ) (commutatorBlock p a b) =
      (single p (1 : ℤ) - single (p * a * b * a⁻¹ * b⁻¹) (1 : ℤ) : G →₀ ℤ) := by
  simp only [commutatorBlock, map_add, map_sub]
  erw [d₂₁_single_trivial, d₂₁_single_trivial, d₂₁_single_trivial, d₂₁_single_trivial,
    d₂₁_single_trivial, d₂₁_single_trivial, d₂₁_single_trivial]
  simp [show (single (1 : G) (2 : ℤ) : G →₀ ℤ) = single 1 1 + single 1 1 by
    rw [← single_add]; norm_num]
  abel

/-- The boundary of the chain of a product of commutators. -/
theorem d₂₁_commutatorChain (p : G) (L : List (G × G)) :
    d₂₁ (Rep.trivial ℤ G ℤ) (commutatorChain p L) =
      (single p (1 : ℤ) -
        single (p * (L.map fun x => x.1 * x.2 * x.1⁻¹ * x.2⁻¹).prod) (1 : ℤ) : G →₀ ℤ) := by
  induction L generalizing p with
  | nil => simp [commutatorChain]
  | cons x L ih =>
    simp only [commutatorChain, map_add, ih, List.map_cons, List.prod_cons]
    erw [d₂₁_commutatorBlock]
    simp only [mul_assoc]
    abel

/-- Commutators with product one give a cycle. -/
theorem commutatorChain_mem_cycles₂ {L : List (G × G)}
    (h : (L.map fun x => x.1 * x.2 * x.1⁻¹ * x.2⁻¹).prod = 1) :
    commutatorChain 1 L ∈ cycles₂ (Rep.trivial ℤ G ℤ) := by
  show d₂₁ (Rep.trivial ℤ G ℤ) (commutatorChain 1 L) = 0
  rw [d₂₁_commutatorChain, h, mul_one, sub_self]

/-- The value of the product of two homomorphisms on the chain of a list of pairs. -/
theorem homPairing_commutatorChain (A B : G →* Multiplicative ℤ) (p : G) (L : List (G × G)) :
    homPairing A B (commutatorChain p L) =
      (L.map fun x => (A x.1).toAdd * (B x.2).toAdd - (A x.2).toAdd * (B x.1).toAdd).sum := by
  induction L generalizing p with
  | nil => simp [commutatorChain]
  | cons x L ih =>
    simp only [commutatorChain, commutatorBlock, map_add, map_sub, homPairing_single, ih,
      List.map_cons, List.sum_cons, map_mul, map_inv, toAdd_mul, toAdd_inv, map_one, toAdd_one]
    ring

end groupHomology
