/-
Products of families of linear forms on the vacuum modules.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Tensor
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Products of several forms on a vacuum module

The product of a finite family of linear forms on the vacuum module of one level is a linear form
on the vacuum module of a multiple of the level.  Its value at the vector of a word is the product
of the values, and the loops of matrices act on it as derivations.

## Main result

* `LaszloVacuum.exists_formProduct`
-/

noncomputable section

open scoped TensorProduct
open Function CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
  QuantumRep.SUn LaszloLoops

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

variable {N : ℕ} (hN : 2 ≤ N) (m : ℕ)

/-- **Products of several forms**, one after the other. -/
theorem exists_formProduct_fin (n : ℕ) : ∀ K, K = m * (n + 1) →
    ∃ P : MultilinearMap ℂ (fun _ : Fin (n + 1) => Module.Dual ℂ (vacuumModule hN m))
        (Module.Dual ℂ (vacuumModule hN K)),
      (∀ ψ w, P ψ (loopOrbitVector hN K w) = ∏ i, ψ i (loopOrbitVector hN m w)) ∧
        ∀ ψ c x, P ψ ∘ₗ op (vacuumRep hN K) c x =
          ∑ i, P (update ψ i (ψ i ∘ₗ op (vacuumRep hN m) c x)) := by
  induction n with
  | zero =>
    rintro K hK
    obtain rfl : K = m := by simpa using hK
    refine ⟨MultilinearMap.ofSubsingleton ℂ _ _ (0 : Fin 1) LinearMap.id, fun ψ w => ?_,
      fun ψ c x => ?_⟩
    · simp
    · simp
  | succ n ih =>
    rintro K hK
    obtain ⟨P, hP, hP'⟩ := ih _ rfl
    obtain rfl : K = m * (n + 1) + m := hK
    refine ⟨((formProduct hN (m * (n + 1)) m).compMultilinearMap P).uncurryRight, fun ψ w => ?_,
      fun ψ c x => ?_⟩
    · rw [MultilinearMap.uncurryRight_apply, LinearMap.compMultilinearMap_apply,
        formProduct_loopOrbitVector, hP]
      exact (Fin.prod_univ_castSucc fun i => ψ i (loopOrbitVector hN m w)).symm
    · rw [MultilinearMap.uncurryRight_apply, LinearMap.compMultilinearMap_apply,
        formProduct_comp_op, hP', map_sum, LinearMap.sum_apply]
      refine Eq.trans ?_ (Fin.sum_univ_castSucc _).symm
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
      · rw [MultilinearMap.uncurryRight_apply, LinearMap.compMultilinearMap_apply,
          Fin.init_update_castSucc, update_of_ne (Fin.castSucc_lt_last i).ne']
        rfl
      · rw [MultilinearMap.uncurryRight_apply, LinearMap.compMultilinearMap_apply,
          Fin.init_update_last, update_self]

/-- **Products of a family of forms.** -/
theorem exists_formProduct {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : ℕ}
    (hK : K = m * Fintype.card ι) :
    ∃ P : MultilinearMap ℂ (fun _ : ι => Module.Dual ℂ (vacuumModule hN m))
        (Module.Dual ℂ (vacuumModule hN K)),
      (∀ ψ w, P ψ (loopOrbitVector hN K w) = ∏ i, ψ i (loopOrbitVector hN m w)) ∧
        ∀ ψ c x, P ψ ∘ₗ op (vacuumRep hN K) c x =
          ∑ i, P (update ψ i (ψ i ∘ₗ op (vacuumRep hN m) c x)) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 :=
    ⟨Fintype.card ι - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let e : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  obtain ⟨P, hP, hP'⟩ := exists_formProduct_fin hN m n K (by rw [hK, hn])
  refine ⟨P.domDomCongr e, fun ψ w => ?_, fun ψ c x => ?_⟩
  · rw [MultilinearMap.domDomCongr_apply, hP]
    exact e.prod_comp fun i => ψ i (loopOrbitVector hN m w)
  · rw [MultilinearMap.domDomCongr_apply, hP', ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MultilinearMap.domDomCongr_apply]
    refine congrArg P (funext fun l => ?_)
    rcases eq_or_ne l i with rfl | hl
    · rw [update_self, update_self]
    · rw [update_of_ne hl, update_of_ne (e.injective.ne hl)]

end LaszloVacuum
