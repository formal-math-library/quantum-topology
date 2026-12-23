/-
Subdivision of tuples in a semilattice by flags.
-/
import Canon.Lemmas.Triangulation.UniversalChains.Alternating
import Mathlib.Order.Interval.Finset.Fin

/-!
# Subdivision of tuples by flags

In a semilattice the supremum of the entries is a centre for tuples. The subdivision of a tuple is
then the signed sum over the orderings of its entries of the suprema of the final segments. The
homotopy between subdivision and the identity respects alternating functions, for all centres that
do not see the order of the entries.

## Main definitions and results

* `FurtherNotions.UnorderedGluing.supCentre`, `FurtherNotions.UnorderedGluing.flag`: the supremum of a tuple
  and of its final segments.
* `FurtherNotions.UnorderedGluing.isAlternating_comp_hty`: the homotopy keeps functions alternating.
* `FurtherNotions.UnorderedGluing.sd_supCentre_single`: the subdivision is the signed sum of the flags.
-/

namespace FurtherNotions.UnorderedGluing

open Finsupp Equiv TupleComplex

variable {V W A : Type*} [AddCommGroup A]

/-- Cones carry alternating functions to alternating functions. -/
theorem isAlternating_comp_cone {k : ℕ} {φ : Chain V (k + 1) →ₗ[ℤ] A} (hφ : IsAlternating φ)
    (b : V) : IsAlternating (φ ∘ₗ cone b k) := fun w σ => by
  have h : (Fin.cons b (w ∘ σ) : Fin (k + 1) → V) =
      Fin.cons b w ∘ Perm.decomposeFin.symm (0, σ) := funext fun j => by
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  simp only [LinearMap.comp_apply, cone_single]
  rw [h, hφ, Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]

/-- The homotopy between subdivision and the identity carries alternating functions to alternating
functions if the centres do not see the order of the entries. -/
theorem isAlternating_comp_hty {ctr : ∀ k : ℕ, (Fin (k + 1) → V) → V}
    (hctr : ∀ k w (σ : Perm (Fin (k + 1))), ctr k (w ∘ σ) = ctr k w) :
    ∀ {k : ℕ} {φ : Chain V (k + 1) →ₗ[ℤ] A}, IsAlternating φ → IsAlternating (φ ∘ₗ hty ctr k)
  | 0, φ, _ => fun w σ => by simp [hty_zero]
  | k + 1, φ, hφ => fun w σ => by
    have h := isAlternating_comp_cone hφ (ctr k w)
    simp only [LinearMap.comp_apply, hty_single, hctr, map_sub, smul_sub]
    exact congrArg₂ (· - ·) (h w σ) ((isAlternating_comp_hty hctr h).comp_bdry w σ)

variable [SemilatticeSup V] [SemilatticeSup W]

/-- The supremum of the entries of a tuple. -/
def supCentre (k : ℕ) (w : Fin (k + 1) → V) : V :=
  Finset.univ.sup' Finset.univ_nonempty w

/-- It does not see the order of the entries. -/
theorem supCentre_comp_perm (k : ℕ) (w : Fin (k + 1) → V) (σ : Perm (Fin (k + 1))) :
    supCentre k (w ∘ σ) = supCentre k w :=
  le_antisymm (Finset.sup'_le _ _ fun j _ => Finset.le_sup' w (Finset.mem_univ (σ j)))
    (Finset.sup'_le _ _ fun j _ => by
      have := Finset.le_sup' (w ∘ σ) (Finset.mem_univ (σ.symm j))
      rwa [Function.comp_apply, σ.apply_symm_apply] at this)

/-- Maps that preserve suprema respect it. -/
theorem apply_supCentre (φ : V → W) (hφ : ∀ a b, φ (a ⊔ b) = φ a ⊔ φ b) (k : ℕ)
    (w : Fin (k + 1) → V) : φ (supCentre k w) = supCentre k (φ ∘ w) :=
  Finset.apply_sup'_eq_sup'_comp _ φ hφ

/-- The suprema of the final segments of a tuple. -/
def flag {k : ℕ} (w : Fin k → V) (j : Fin k) : V :=
  (Finset.Ici j).sup' Finset.nonempty_Ici w

/-- The flag of a tuple begins with its supremum and goes on with the flag of its tail. -/
theorem flag_eq_cons {k : ℕ} (w : Fin (k + 1) → V) :
    flag w = Fin.cons (supCentre k w) (flag (w ∘ Fin.succ)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact Finset.sup'_congr _ (by ext; simp) fun _ _ => rfl
  · refine (Finset.sup'_congr _ (Fin.map_succEmb_Ici j).symm fun _ _ => rfl).trans ?_
    rw [Finset.sup'_map]
    rfl

/-- **The subdivision of a tuple is the signed sum of its flags.** -/
theorem sd_supCentre_single {k : ℕ} (v : Fin k → V) :
    sd supCentre k (single v 1) =
      ∑ π : Perm (Fin k), (Perm.sign π : ℤ) • single (flag (v ∘ π)) 1 := by
  induction k with
  | zero =>
    rw [sd_zero, Fintype.sum_unique]
    simp
  | succ k ih =>
    choose τ hτ hsign using fun π : Perm (Fin (k + 1)) => exists_perm_succAbove π 0
    have hbij : Function.Bijective fun π : Perm (Fin (k + 1)) => (π 0, τ π) :=
      (Fintype.bijective_iff_injective_and_card _).2 ⟨fun π π' h => Equiv.ext fun j => by
        obtain ⟨h0, h1⟩ := Prod.ext_iff.1 h
        refine Fin.cases h0 (fun j => ?_) j
        rw [← Fin.succAbove_zero_apply, hτ, hτ]
        simp only at h0 h1
        rw [h0, h1], by simp [Fintype.card_perm, Nat.factorial_succ]⟩
    simp only [sd_single, bdry_single, map_sum, map_smul, ih, Finset.smul_sum, cone_single]
    rw [← Fintype.sum_prod_type', ← hbij.sum_comp]
    refine Finset.sum_congr rfl fun π _ => ?_
    have h : v ∘ (π 0).succAbove ∘ τ π = (v ∘ π) ∘ Fin.succ := funext fun j => by
      rw [Function.comp_apply, Function.comp_apply, ← hτ]
      rfl
    have hs : (-1 : ℤ) ^ ((π 0 : Fin (k + 1)) : ℕ) * Perm.sign (τ π) = Perm.sign π := by
      have h1 := hsign π
      rw [Fin.val_zero, pow_zero, one_mul] at h1
      rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [flag_eq_cons, supCentre_comp_perm, smul_smul, hs, ← h]
    rfl

end FurtherNotions.UnorderedGluing
