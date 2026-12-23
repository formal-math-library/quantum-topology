/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SemifieldSeed
import Canon.Cluster.TropicalSemifield
import Canon.Lemmas.MarkedSurface.SnakeGraph.GoodMatchingsSum
import Canon.Lemmas.MarkedSurface.SnakeGraph.Matchings
import Canon.MarkedSurface.BandGraph.GoodMatching
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Weighted sums over the matchings of a snake graph or of a band graph

The minimal matching is the one matching whose height set is empty; for principal coefficients
its height monomial absorbs the auxiliary sum, which is then one; and a weighted sum of matchings
in the field of a seed, with a non-negative integer multiple of a monomial added, is not zero.

## Main results

* `FurtherTheory.heightSet_minimal`, `FurtherTheory.heightSet_nonempty`: the empty height set.
* `FurtherTheory.sum_coe_eq_one`, `FurtherTheory.prod_ne_one`: the tropical semifield.
* `FurtherTheory.sum_add_natCast_mul_ne_zero`: positivity.
-/

open Cluster ClusterAlgebra
open scoped Classical

noncomputable section

namespace FurtherTheory

open MarkedSurface

section Paths

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- The height set of the minimal matching is empty. -/
theorem heightSet_minimal {Pmin : Finset c.SnakeEdge} {J : Finset (Fin d)}
    (hP : c.IsMinimalMatching Pmin) (hJ : c.IsHeightSet Pmin Pmin J) : J = ∅ :=
  (c.existsUnique_isHeightSet hP hP.1).unique hJ ⟨hP, hP.1, fun e => by simp⟩

/-- Any other matching has a tile in its height set. -/
theorem heightSet_nonempty {Pmin Q : Finset c.SnakeEdge} {J : Finset (Fin d)}
    (hJ : c.IsHeightSet Pmin Q J) (hQ : Q ≠ Pmin) : J.Nonempty := by
  refine Finset.nonempty_iff_ne_empty.2 fun h => hQ (Finset.ext fun e => ?_)
  simpa [h] using hJ.2.2 e

/-- The minimal matching descends to a good matching of the band graph. -/
theorem minimal_mem_goodMatchings (hc : c.IsClosed) {Pmin : Finset c.SnakeEdge}
    (hP : c.IsMinimalMatching Pmin) : Pmin ∈ c.goodMatchings := by
  refine c.mem_goodMatchings.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hP.1⟩, ?_⟩
  rw [hP.eq_zero]
  refine (c.good_iff hc hc.1 _).2 ?_
  cases c.closingTurn hc.1 <;> simp

/-- Weights of matchings commute with homomorphisms. -/
theorem map_matchingWeight {A B : Type*} [CommMonoid A] [CommMonoid B] (f : A →* B) (w : ι → A)
    (Q : Finset c.SnakeEdge) :
    f (c.matchingWeight w Q) = c.matchingWeight (fun i => f (w i)) Q := by
  rw [CrossingPath.matchingWeight, CrossingPath.matchingWeight, map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  cases c.edgeLabel e <;> simp

/-- Weights of good matchings commute with homomorphisms. -/
theorem map_goodWeight (hc : c.IsClosed) {A B : Type*} [CommMonoid A] [CommMonoid B]
    (f : A →* B) (w : ι → A) (Q : Finset c.SnakeEdge) :
    f (c.goodWeight hc w Q) = c.goodWeight hc (fun i => f (w i)) Q := by
  rw [CrossingPath.goodWeight, CrossingPath.goodWeight, map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  cases c.bandLabel hc b <;> simp

/-- With all weights one every matching weighs one. -/
theorem matchingWeight_one {A : Type*} [CommMonoid A] (Q : Finset c.SnakeEdge) :
    c.matchingWeight (fun _ => (1 : A)) Q = 1 :=
  Finset.prod_eq_one fun e _ => by cases c.edgeLabel e <;> rfl

/-- With all weights one every good matching weighs one. -/
theorem goodWeight_one (hc : c.IsClosed) {A : Type*} [CommMonoid A] (Q : Finset c.SnakeEdge) :
    c.goodWeight hc (fun _ => (1 : A)) Q = 1 :=
  Finset.prod_eq_one fun b _ => by cases c.bandLabel hc b <;> rfl

end Paths

section Tropical

variable {κ P : Type*} [CoefficientSemifield P] {gen : κ → P}

/-- A non-empty product of generators of a tropical semifield is not one. -/
theorem prod_ne_one (hgen : IsTropicalSemifield gen) {α : Type*} (l : α → κ) {J : Finset α}
    (hJ : J.Nonempty) : ∏ j ∈ J, gen (l j) ≠ 1 := fun h => by
  obtain ⟨e, he, -⟩ := hgen
  obtain ⟨j₀, hj₀⟩ := hJ
  have h' := congrArg (fun p => (e p).toAdd (l j₀)) h
  simp only [map_prod, toAdd_prod, he, toAdd_ofAdd, map_one, toAdd_one, Finsupp.finsetSum_apply,
    Finsupp.zero_apply] at h'
  have := Finset.single_le_sum (f := fun j => (Finsupp.single (l j) (1 : ℤ)) (l j₀))
    (fun j _ => by simp [Finsupp.single_apply]; split <;> norm_num) hj₀
  simp only [h', Finsupp.single_eq_same] at this
  omega

/-- In a tropical semifield a sum of monomials in the generators, one of which is one, is one. -/
theorem sum_coe_eq_one (hgen : IsTropicalSemifield gen) {α β : Type*} (l : α → κ)
    {A : Finset β} {J : β → Finset α} {b : β} (hb : b ∈ A) (hJ : J b = ∅) :
    ∑ Q ∈ A, ((∏ j ∈ J Q, gen (l j) : P) : WithZero P) = (1 : P) := by
  obtain ⟨e, he, hadd⟩ := hgen
  have hnn : ∀ Q, 0 ≤ (e (∏ j ∈ J Q, gen (l j))).toAdd := fun Q => by
    rw [map_prod, toAdd_prod]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [he, toAdd_ofAdd]
    exact Finsupp.single_nonneg.2 zero_le_one
  have key : ∀ C : Finset β,
      ((1 : P) : WithZero P) + ∑ Q ∈ C, ((∏ j ∈ J Q, gen (l j) : P) : WithZero P) = (1 : P) := by
    intro C
    induction C using Finset.induction_on with
    | empty => simp
    | insert Q C hQ ih =>
      rw [Finset.sum_insert hQ, add_left_comm, ih, ← WithZero.coe_add]
      refine congrArg _ (e.injective (Multiplicative.toAdd.injective ?_))
      rw [hadd, map_one, toAdd_one]
      exact inf_eq_right.2 (hnn Q)
  rw [← Finset.add_sum_erase _ _ hb, hJ, Finset.prod_empty]
  exact key _

end Tropical

section Positivity

variable {ι κ P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F ι)

/-- A sum of monomials of the cluster with coefficients in the semifield, with `k` times a further
one added, is not zero if the sum has a term: at coefficients and variables one it counts the
terms. -/
theorem sum_add_natCast_mul_ne_zero {A : Finset κ} (hA : A.Nonempty) (g : κ → P)
    (m : κ → MvPolynomial ι (MonoidAlgebra ℤ P)) (hm : ∀ Q ∈ A,
      MvPolynomial.eval₂ ((MonoidAlgebra.lift ℤ ℤ P 1).toRingHom) (fun _ => (1 : ℤ)) (m Q) = 1)
    (k : ℕ) (s : P) {α : Type*} (B : Finset α) (l : α → ι) :
    ∑ Q ∈ A, SemifieldSeed.coeff (g Q) * MvPolynomial.aeval S₀.x (m Q) +
      k * (SemifieldSeed.coeff s * ∏ j ∈ B, S₀.x (l j)) ≠ 0 := by
  intro h
  set p : MvPolynomial ι (MonoidAlgebra ℤ P) :=
    ∑ Q ∈ A, MvPolynomial.C (MonoidAlgebra.of ℤ P (g Q)) * m Q +
      (k : MvPolynomial ι (MonoidAlgebra ℤ P)) * (MvPolynomial.C (MonoidAlgebra.of ℤ P s) * ∏ j ∈
          B, MvPolynomial.X (l j)) with hp
  have hev : MvPolynomial.aeval S₀.x p = 0 := by
    simpa [hp, SemifieldSeed.coeff] using h
  have h0 : p = 0 := S₀.algebraicIndependent (hev.trans (map_zero _).symm)
  have := congrArg (MvPolynomial.eval₂Hom ((MonoidAlgebra.lift ℤ ℤ P 1).toRingHom)
    (fun _ => (1 : ℤ))) h0
  simp only [hp, map_add, map_sum, map_mul, map_prod, map_natCast, map_zero,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
    Finset.prod_const_one] at this
  rw [Finset.sum_congr rfl fun Q hQ => by rw [hm Q hQ]] at this
  simp at this
  have := hA.card_pos
  omega

variable {Fc E : Type*} {side : Fc → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- Positivity for the weights of matchings. -/
theorem sum_matchingWeight_add_ne_zero {A : Finset (Finset c.SnakeEdge)} (hA : A.Nonempty)
    (g : Finset c.SnakeEdge → P) (k : ℕ) (s : P) :
    ∑ Q ∈ A, SemifieldSeed.coeff (g Q) * c.matchingWeight S₀.x Q +
      k * (SemifieldSeed.coeff s * ∏ j, S₀.x (c.label j)) ≠ 0 := by
  have e : ∀ Q, MvPolynomial.aeval S₀.x
      (c.matchingWeight (fun i => (MvPolynomial.X i : MvPolynomial ι (MonoidAlgebra ℤ P))) Q) =
        c.matchingWeight S₀.x Q := fun Q => by
    simpa using map_matchingWeight c (MvPolynomial.aeval S₀.x).toRingHom.toMonoidHom
      (fun i => (MvPolynomial.X i : MvPolynomial ι (MonoidAlgebra ℤ P))) Q
  simp only [← e]
  refine sum_add_natCast_mul_ne_zero S₀ hA g _ (fun Q _ => ?_) k s Finset.univ c.label
  have := map_matchingWeight c (MvPolynomial.eval₂Hom ((MonoidAlgebra.lift ℤ ℤ P 1).toRingHom)
    (fun _ => (1 : ℤ))).toMonoidHom
    (fun i => (MvPolynomial.X i : MvPolynomial ι (MonoidAlgebra ℤ P))) Q
  simpa [matchingWeight_one] using this

/-- Positivity for the weights of good matchings. -/
theorem sum_goodWeight_add_ne_zero (hc : c.IsClosed) {A : Finset (Finset c.SnakeEdge)}
    (hA : A.Nonempty) (g : Finset c.SnakeEdge → P) (k : ℕ) (s : P) :
    ∑ Q ∈ A, SemifieldSeed.coeff (g Q) * c.goodWeight hc S₀.x Q +
      k * (SemifieldSeed.coeff s * ∏ j, S₀.x (c.label j)) ≠ 0 := by
  have e : ∀ Q, MvPolynomial.aeval S₀.x
      (c.goodWeight hc (fun i => (MvPolynomial.X i : MvPolynomial ι (MonoidAlgebra ℤ P))) Q) =
        c.goodWeight hc S₀.x Q := fun Q => by
    simpa using map_goodWeight c hc (MvPolynomial.aeval S₀.x).toRingHom.toMonoidHom
      (fun i => (MvPolynomial.X i : MvPolynomial ι (MonoidAlgebra ℤ P))) Q
  simp only [← e]
  refine sum_add_natCast_mul_ne_zero S₀ hA g _ (fun Q _ => ?_) k s Finset.univ c.label
  have := map_goodWeight c hc (MvPolynomial.eval₂Hom ((MonoidAlgebra.lift ℤ ℤ P 1).toRingHom)
    (fun _ => (1 : ℤ))).toMonoidHom
    (fun i => (MvPolynomial.X i : MvPolynomial ι (MonoidAlgebra ℤ P))) Q
  simpa [goodWeight_one] using this

end Positivity

end FurtherTheory

end
