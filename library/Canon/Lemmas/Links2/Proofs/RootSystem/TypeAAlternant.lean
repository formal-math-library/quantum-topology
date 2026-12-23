import Canon.Lemmas.RootSystem.TypeASchur
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Weyl alternants of type `A` as sums over permutations

For every vector `f` of `n + 1` coordinates the alternating sum over its permutations,
`QuantumGroup.CartanDatum.typeAAlternant f`, is the Weyl alternant of the weight of `f` for the
Cartan datum of type `A_n`.  Every weight is the weight of some `f`, so in type `A` the two notions
agree everywhere.

## Main results

* `weylAlternant_typeAWeight`: the two alternants agree for every vector.
* `typeAWeight_surjective`: every weight is the weight of a vector.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace Published2.Links.TypeAAlternant

variable {n : ℕ}

/-- Every weight of type `A_n` is the weight of a vector of coordinates. -/
theorem typeAWeight_surjective (n : ℕ) : Function.Surjective (typeAWeight n) := by
  induction n with
  | zero => exact fun x => ⟨0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro x
    obtain ⟨f, hf⟩ := ih (Fin.tail x)
    refine ⟨Fin.cons (x 0 + f 0) f, funext fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · have h := congrFun hf i
      simpa [Fin.tail] using h

/-- The alternating sum over permutations changes by the sign when the coordinates are permuted. -/
theorem typeAAlternant_comp_perm (f : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin (n + 1))) :
    typeAAlternant (f ∘ σ) = ((σ.sign : ℤˣ) : ℤ) • typeAAlternant f := by
  rw [typeAAlternant, typeAAlternant, Finset.smul_sum]
  refine (Finset.sum_congr rfl fun τ _ => ?_).trans (Equiv.sum_comp (Equiv.mulLeft σ) _)
  rw [Equiv.coe_mulLeft, map_mul, AddMonoidAlgebra.smul_single, Equiv.Perm.coe_mul,
    Function.comp_assoc, Units.val_mul, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_mul]

/-- The alternating sum over permutations vanishes when two neighbouring coordinates agree. -/
theorem typeAAlternant_eq_zero {f : Fin (n + 1) → ℤ} {i : Fin n} (h : f i.castSucc = f i.succ) :
    typeAAlternant f = 0 := by
  have h' := typeAAlternant_comp_perm f (Equiv.swap i.castSucc i.succ)
  rw [Equiv.comp_swap_eq_update, h, Function.update_eq_self, ← h, Function.update_eq_self,
    Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne, Units.val_neg, Units.val_one, neg_smul,
    one_smul] at h'
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun x => ?_)
  have hx := congrArg (fun a : AddMonoidAlgebra ℤ (Fin n → ℤ) => a.coeff x) h'
  exact self_eq_neg.1 hx

/-- The Weyl alternant changes by the sign when the coordinates are permuted. -/
theorem weylAlternant_typeAWeight_comp_perm (f : Fin (n + 1) → ℤ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    (typeA n).weylAlternant (typeAWeight n (f ∘ σ)) =
      ((σ.sign : ℤˣ) : ℤ) • (typeA n).weylAlternant (typeAWeight n f) := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction_right generalizing f with
  | one => simp
  | mul_right τ _ s hs ih =>
    obtain ⟨i, rfl⟩ := hs
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← simpleReflection_typeAWeight,
      weylAlternant_simpleReflection_apply, ih, map_mul,
      Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne]
    simp

/-- **The two alternants of type `A` agree**, for every vector of coordinates. -/
theorem weylAlternant_typeAWeight (f : Fin (n + 1) → ℤ) :
    (typeA n).weylAlternant (typeAWeight n f) = typeAAlternant f := by
  have h : ∀ g : Fin (n + 1) → ℤ, Monotone g →
      (typeA n).weylAlternant (typeAWeight n (g ∘ Fin.revPerm)) =
        typeAAlternant (g ∘ Fin.revPerm) := by
    intro g hg
    have hanti : Antitone (g ∘ Fin.revPerm) := hg.comp_antitone Fin.rev_anti
    by_cases hs : StrictAnti (g ∘ Fin.revPerm)
    · exact CartanDatum.weylAlternant_typeAWeight hs
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (g ∘ Fin.revPerm) i.castSucc = (g ∘ Fin.revPerm) i.succ := by
        by_contra! hne
        exact hs (Fin.strictAnti_iff_succ_lt.2 fun i =>
          (hanti Fin.castSucc_lt_succ.le).lt_of_ne (hne i).symm)
      rw [typeAAlternant_eq_zero hi, weylAlternant_eq_zero_of_apply_eq_zero (i := i)]
      rw [typeAWeight_apply, hi, sub_self]
  have h' := h _ (Tuple.monotone_sort f)
  rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, weylAlternant_typeAWeight_comp_perm,
    typeAAlternant_comp_perm] at h'
  rcases Int.units_eq_one_or (Tuple.sort f * Fin.revPerm).sign with hs | hs <;>
    simpa [hs] using h'

end Published2.Links.TypeAAlternant
