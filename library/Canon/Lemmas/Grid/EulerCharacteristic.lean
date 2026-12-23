/-
The graded Euler characteristic of grid homology as a signed count of the grid states.
-/
import Canon.Lemmas.Algebra.FinrankAdditive
import Canon.Lemmas.Algebra.GradedEulerChar
import Canon.Lemmas.Grid.SignedCountOp
import Canon.Lemmas.Homology.EulerPoincare
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The graded Euler characteristic of grid homology

Let `G` be a grid diagram, `k` a Noetherian domain of coefficients and `S` signs that can serve
over `k`: those of a sign assignment, or any signs when `2 = 0` in `k`.

* With all variables set to zero the complex is free on the grid states, so by the
  Euler–Poincaré principle the graded Euler characteristic of its homology is the signed count
  of the grid states `∑ x, (-1) ^ M(x) * t ^ A(x)`
  (`Grid.Diagram.gradedEulerChar_gridHomology_univ`).
* Setting to zero one more variable of a component that already has a variable set to zero
  multiplies the graded Euler characteristic by `1 - t_c⁻¹`, where `c` is that component
  (`Grid.Diagram.gradedEulerChar_gridHomology_insert`).
* Hence, if the set `Z` of the variables set to zero contains a column of every component, the
  graded Euler characteristic of the homology, times the product of the `1 - t_c⁻¹` over the
  columns outside `Z`, is the signed count of the grid states
  (`Grid.Diagram.gradedEulerChar_gridHomology_mul_prod`).
-/

namespace Grid

namespace Diagram

open AddMonoidAlgebra Module

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] {S : EmptyRectB n → ℤˣ}

/-- **The hat homology is finitely generated** (Lemma 2.13 of Manolescu, Ozsváth, Szabó and
Thurston), for signs that can serve over `k`: if a variable of every component is set to zero,
grid homology is not zero in finitely many bidegrees only. -/
theorem finite_setOf_nontrivial_gridHomology (hS : IsSignFunction k S) (Z : Finset (Fin n))
    (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) :
    {p : ℤ × (G.Component → ℚ) | Nontrivial (G.gridHomology k S Z p.1 p.2)}.Finite := by
  refine (G.finite_setOf_nontrivial_blockedHomology_of_isSignFunction k hS Z hZ).subset
    fun p hp => ?_
  rw [Set.mem_ofPred_eq, ← G.gridHomology_eq k S Z hS]
  exact hp

/-- For signs that can serve over `k`: if a variable of every component is set to zero, a
bidegree in which grid homology is not zero is the bidegree of a grid state. -/
theorem exists_state_of_nontrivial_gridHomology (hS : IsSignFunction k S) (Z : Finset (Fin n))
    (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) (d : ℤ) (s : G.Component → ℚ)
    (h : Nontrivial (G.gridHomology k S Z d s)) :
    ∃ x : Equiv.Perm (Fin n), G.maslov x = d ∧ G.alexander x = s := by
  rw [G.gridHomology_eq k S Z hS] at h
  obtain ⟨x, hx⟩ :=
    G.exists_generatorDegree_eq_of_nontrivial_blockedHomology_of_isSignFunction k hS Z hZ d s h
  rw [G.generatorDegree_zero, Prod.mk.injEq] at hx
  exact ⟨x, hx⟩

/-- With all variables set to zero, the chains of bidegree `(d, s)` form a free module on the
grid states of Maslov grading `d` and Alexander multi-grading `s`. -/
theorem finrank_gradedPiece_univ [Nontrivial k] (d : ℤ) (s : G.Component → ℚ) :
    finrank k (G.gradedPiece k Finset.univ d s) =
      Nat.card {x : Equiv.Perm (Fin n) // (-G.maslov x, G.alexander x) = (-d, s)} := by
  classical
  let T : Set (Equiv.Perm (Fin n) × (Fin n → ℕ)) :=
    {g | (∀ i ∈ (Finset.univ : Finset (Fin n)), g.2 i = 0) ∧ G.generatorDegree g = (d, s)}
  let e : T ≃ {x : Equiv.Perm (Fin n) // (-G.maslov x, G.alexander x) = (-d, s)} :=
    { toFun := fun g => ⟨g.1.1, by
        have h0 : g.1.2 = 0 := funext fun i => g.2.1 i (Finset.mem_univ i)
        have h1 := g.2.2
        rw [show g.1 = (g.1.1, 0) from Prod.ext rfl h0, G.generatorDegree_zero] at h1
        rw [Prod.mk.injEq] at h1 ⊢
        exact ⟨by rw [h1.1], h1.2⟩⟩
      invFun := fun x => ⟨(x.1, 0), fun i _ => rfl, by
        rw [G.generatorDegree_zero]
        have h1 := x.2
        rw [Prod.mk.injEq] at h1 ⊢
        exact ⟨neg_injective h1.1, h1.2⟩⟩
      left_inv := fun g => by
        have h0 : g.1.2 = 0 := funext fun i => g.2.1 i (Finset.mem_univ i)
        exact Subtype.ext (Prod.ext rfl h0.symm)
      right_inv := fun x => rfl }
  have e₁ : G.gradedPiece k Finset.univ d s ≃ₗ[k] (T →₀ k) := Finsupp.supportedEquivFinsupp T
  rw [e₁.finrank_eq, (Finsupp.domLCongr (M := k) (R := k) e).finrank_eq,
    Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

variable [IsDomain k] [IsNoetherianRing k]

/-- **The Euler characteristic of the tilde version.** With all variables set to zero, and for
signs that can serve over `k`, the graded Euler characteristic of grid homology is the signed
count `∑ x, (-1) ^ M(x) * t ^ A(x)` of the grid states. -/
theorem gradedEulerChar_gridHomology_univ (hS : IsSignFunction k S) :
    gradedEulerChar k (fun (d : ℤ) (s : G.Component → ℚ) =>
        G.gridHomology k S Finset.univ d s) =
      ∑ x : Equiv.Perm (Fin n), single (G.alexander x) ((G.maslov x).negOnePow : ℤ) := by
  classical
  set P : ℤ → (G.Component → ℚ) →
      Submodule k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
    fun i j => G.gradedPiece k Finset.univ (-i) j with hPdef
  have hrank : ∀ p : ℤ × (G.Component → ℚ), finrank k (P p.1 p.2) =
      Nat.card {x : Equiv.Perm (Fin n) // (-G.maslov x, G.alexander x) = p} := fun p => by
    have h := G.finrank_gradedPiece_univ k (-p.1) p.2
    rwa [neg_neg] at h
  have hPfin : ∀ i j, Module.Finite k (P i j) := fun i j => by
    have hfin : {g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
        (∀ i ∈ (Finset.univ : Finset (Fin n)), g.2 i = 0) ∧
          G.generatorDegree g = (-i, j)}.Finite :=
      (G.finite_setOf_generatorDegree_eq (-i) j).subset fun g hg => hg.2
    have : Finite ↥{g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
        (∀ i ∈ (Finset.univ : Finset (Fin n)), g.2 i = 0) ∧
          G.generatorDegree g = (-i, j)} := hfin
    exact Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  have hdd : ∀ i j, ∀ x ∈ P i j,
      G.blockedBoundary k S Finset.univ (G.blockedBoundary k S Finset.univ x) = 0 :=
    fun i j x _ => LinearMap.congr_fun
      (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction k hS Finset.univ) x
  have hP : ∀ i j, ∀ x ∈ P i j, G.blockedBoundary k S Finset.univ x ∈ P (i + 1) j := by
    intro i j x hx
    refine G.blockedBoundary_mem_gradedPiece k S Finset.univ ?_
    rwa [show -(i + 1) + 1 = -i by ring]
  have hfin : (Function.support fun p : ℤ × (G.Component → ℚ) =>
      finrank k (P p.1 p.2)).Finite := by
    refine (Set.finite_range fun x : Equiv.Perm (Fin n) =>
      (-G.maslov x, G.alexander x)).subset fun p hp => ?_
    rw [Function.mem_support, hrank] at hp
    by_contra hne
    have hempty : IsEmpty {x : Equiv.Perm (Fin n) // (-G.maslov x, G.alexander x) = p} :=
      ⟨fun x => hne ⟨x.1, x.2⟩⟩
    exact hp Nat.card_of_isEmpty
  have key := EulerPoincare.finsum_negOnePow_finrank_subquotient
    (G.blockedBoundary k S Finset.univ) P hdd hP hfin
    (fun j => (single j (1 : ℤ) : AddMonoidAlgebra ℤ (G.Component → ℚ)))
  have hP' : ∀ p : ℤ × (G.Component → ℚ),
      P (p.1 - 1) p.2 = G.gradedPiece k Finset.univ (-p.1 + 1) p.2 := by
    intro p
    change G.gradedPiece k Finset.univ (-(p.1 - 1)) p.2 = _
    rw [neg_sub, sub_eq_neg_add]
  have key' : ∑ᶠ p : ℤ × (G.Component → ℚ), ((p.1.negOnePow : ℤ) *
      (finrank k (G.gridHomology k S Finset.univ (-p.1) p.2) : ℤ)) •
        (single p.2 (1 : ℤ) : AddMonoidAlgebra ℤ (G.Component → ℚ)) =
      ∑ᶠ p : ℤ × (G.Component → ℚ), ((p.1.negOnePow : ℤ) * (finrank k (P p.1 p.2) : ℤ)) •
        (single p.2 (1 : ℤ) : AddMonoidAlgebra ℤ (G.Component → ℚ)) := by
    rw [← key]
    refine finsum_congr fun p => ?_
    rw [G.gridHomology_eq k S Finset.univ hS, hP' p]
    rfl
  let sh : ℤ × (G.Component → ℚ) ≃ ℤ × (G.Component → ℚ) :=
    { toFun := fun p => (-p.1, p.2)
      invFun := fun p => (-p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  unfold gradedEulerChar
  rw [← finsum_comp_equiv sh]
  have hL : ∀ p : ℤ × (G.Component → ℚ),
      (single (sh p).2 (((sh p).1.negOnePow : ℤ) *
        (finrank k (G.gridHomology k S Finset.univ (sh p).1 (sh p).2) : ℤ)) :
          AddMonoidAlgebra ℤ (G.Component → ℚ)) =
        ((p.1.negOnePow : ℤ) *
          (finrank k (G.gridHomology k S Finset.univ (-p.1) p.2) : ℤ)) • single p.2 (1 : ℤ) := by
    intro p
    change single p.2 (((-p.1).negOnePow : ℤ) *
      (finrank k (G.gridHomology k S Finset.univ (-p.1) p.2) : ℤ)) = _
    rw [Int.negOnePow_neg, smul_single, smul_eq_mul, mul_one]
  rw [finsum_congr hL, key']
  have h2 := EulerPoincare.finsum_card_fiber_smul
    (fun x : Equiv.Perm (Fin n) => (-G.maslov x, G.alexander x))
    (fun p : ℤ × (G.Component → ℚ) => (p.1.negOnePow : ℤ) •
      (single p.2 (1 : ℤ) : AddMonoidAlgebra ℤ (G.Component → ℚ)))
  refine Eq.trans (finsum_congr fun p => ?_) (h2.trans (Finset.sum_congr rfl fun x _ => ?_))
  · rw [hrank, mul_smul, Nat.cast_smul_eq_nsmul, smul_comm]
  · rw [Int.negOnePow_neg, smul_single, smul_eq_mul, mul_one]

/-- **Setting one more variable to zero multiplies the Euler characteristic by `1 - t_c⁻¹`.**
For signs that can serve over `k`: if the set `Z` of the variables set to zero contains a column
of every component and `j` is a column outside `Z`, on the component `c`, then the graded Euler
characteristic of grid homology with the variable of `j` set to zero as well is the one for `Z`
times `1 - t_c⁻¹`. -/
theorem gradedEulerChar_gridHomology_insert (hS : IsSignFunction k S) (Z : Finset (Fin n))
    (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) (j : Fin n) (hj : j ∉ Z) :
    gradedEulerChar k (fun (d : ℤ) (s : G.Component → ℚ) =>
        G.gridHomology k S (insert j Z) d s) =
      gradedEulerChar k (fun (d : ℤ) (s : G.Component → ℚ) => G.gridHomology k S Z d s) *
        (1 - single (-(Pi.single (G.comp j) 1 : G.Component → ℚ)) (1 : ℤ)) := by
  obtain ⟨z, hz, hcomp⟩ := hZ (G.comp j)
  refine gradedEulerChar_eq_mul_one_sub_single _ _ (Pi.single (G.comp j) 1) ?_ fun d s => ?_
  · refine (G.finite_setOf_nontrivial_gridHomology k hS Z hZ).subset fun p hp => ?_
    by_contra hnt
    rw [Set.mem_ofPred_eq, not_nontrivial_iff_subsingleton] at hnt
    exact hp Module.finrank_zero_of_subsingleton
  · obtain ⟨e⟩ :=
      G.nonempty_blockedHomology_prod_equiv_insert_of_isSignFunction k hS Z j z hj hz hcomp d s
    have h1 := G.finite_gridHomology k S Z d s
    have h2 := G.finite_gridHomology k S Z (d + 1) (s + Pi.single (G.comp j) 1)
    rw [G.gridHomology_eq k S _ hS] at h1 h2
    rw [G.gridHomology_eq k S _ hS, G.gridHomology_eq k S _ hS, G.gridHomology_eq k S _ hS,
      ← e.finrank_eq]
    exact Module.finrank_prod_of_finite _ _

/-- **The Euler characteristic of grid homology.** For signs that can serve over `k`: if the set
`Z` of the variables set to zero contains a column of every component of the link, then the
graded Euler characteristic of grid homology, multiplied by `1 - t_c⁻¹` for every column outside
`Z`, with `c` the component of that column, is the signed count
`∑ x, (-1) ^ M(x) * t ^ A(x)` of the grid states. -/
theorem gradedEulerChar_gridHomology_mul_prod (hS : IsSignFunction k S) (Z : Finset (Fin n))
    (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) :
    gradedEulerChar k (fun (d : ℤ) (s : G.Component → ℚ) => G.gridHomology k S Z d s) *
        ∏ j ∈ Zᶜ, (1 - single (-(Pi.single (G.comp j) 1 : G.Component → ℚ)) (1 : ℤ)) =
      ∑ x : Equiv.Perm (Fin n), single (G.alexander x) ((G.maslov x).negOnePow : ℤ) := by
  classical
  rw [← G.gradedEulerChar_gridHomology_univ k hS]
  induction hm : Zᶜ.card generalizing Z with
  | zero =>
    rw [Finset.card_eq_zero] at hm
    rw [hm, Finset.prod_empty, mul_one, (Finset.compl_eq_empty_iff Z).1 hm]
  | succ m ih =>
    obtain ⟨j, hj⟩ : Zᶜ.Nonempty := Finset.card_pos.1 (by omega)
    have hj' : j ∉ Z := Finset.mem_compl.1 hj
    have h := ih (insert j Z) (fun c => by
      obtain ⟨z', hz', h'⟩ := hZ c
      exact ⟨z', Finset.mem_insert_of_mem hz', h'⟩) (by
      rw [Finset.compl_insert, Finset.card_erase_of_mem hj, hm]
      rfl)
    rw [← h, G.gradedEulerChar_gridHomology_insert k hS Z hZ j hj', mul_assoc,
      Finset.compl_insert, Finset.mul_prod_erase Zᶜ (fun j =>
        (1 - single (-(Pi.single (G.comp j) 1 : G.Component → ℚ)) (1 : ℤ))) hj]

end Diagram

end Grid
