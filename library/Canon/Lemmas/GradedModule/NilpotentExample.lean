import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.GradedModule.IdemModule
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A two-dimensional graded module over the polynomial algebra

The polynomial algebra `k[ℕ]` in one variable of degree `1` acts on `k × k` with the variable
sending `(a, b)` to `(0, a)`: this is `k[x] / x²`, with a basis in the degrees `0` and `1`.

## Main definitions

* `GradedModuleCatB.nilpotentPair`: this graded module.
-/

open CategoryTheory

namespace GradedModuleCatB

variable (k : Type) [Field k]

/-- The polynomial algebra in one variable of degree `1`, as a grading of `k[ℕ]`. -/
abbrev polyGrading : ℤ → Submodule k (AddMonoidAlgebra k ℕ) :=
  AddMonoidAlgebra.gradeBy k (Nat.castAddMonoidHom ℤ)

/-- The pairs `(a, b)`, on which the variable acts by `(a, b) ↦ (0, a)`. -/
abbrev PairCarrier : Type := k × k

/-- The endomorphism `(a, b) ↦ (0, a)`. -/
def shiftPair : Module.End k (PairCarrier k) :=
  (LinearMap.inr k k k).comp (LinearMap.fst k k k)

/-- The action of the polynomial algebra on pairs. -/
noncomputable def pairAction : AddMonoidAlgebra k ℕ →ₐ[k] Module.End k (PairCarrier k) :=
  AddMonoidAlgebra.lift k (Module.End k (PairCarrier k)) ℕ (powersHom _ (shiftPair k))

theorem pairAction_apply (a : AddMonoidAlgebra k ℕ) (p : PairCarrier k) :
    pairAction k a p = (a.coeff 0 * p.1, a.coeff 0 * p.2 + a.coeff 1 * p.1) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp [Prod.mk_zero_zero]
  | add a b ha hb => simp [ha, hb, add_mul, add_add_add_comm]
  | single n r =>
    match n with
    | 0 => simp [pairAction, Prod.smul_def]
    | 1 => simp [pairAction, shiftPair, Prod.smul_def]
    | n + 2 => simp [pairAction, shiftPair, pow_succ, Module.End.mul_apply, Prod.mk_zero_zero]

/-- The graded module `k[x] / x²`: the pairs, the first coordinate in degree `0` and the second
in degree `1`. -/
noncomputable def nilpotentPair : GradedModuleCatB (polyGrading k) where
  carrier := PairCarrier k
  isModule := Module.compHom _ (pairAction k).toRingHom
  deg n :=
    { carrier := {p | (n ≠ 0 → p.1 = 0) ∧ (n ≠ 1 → p.2 = 0)}
      zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
      add_mem' := fun {p q} hp hq =>
        ⟨fun h => by simp [hp.1 h, hq.1 h], fun h => by simp [hp.2 h, hq.2 h]⟩
      neg_mem' := fun {p} hp => ⟨fun h => by simp [hp.1 h], fun h => by simp [hp.2 h]⟩ }
  isInternal := by
    classical
    refine IdemModule.isInternal_of_proj _
      (fun n => ((if n = 0 then AddMonoidHom.fst k k else 0).prod
        (if n = 1 then AddMonoidHom.snd k k else 0))) (fun n p => ?_) (fun n p hp => ?_)
      (fun i j hij p hp => ?_) fun p => ?_
    · exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
    · obtain ⟨h0, h1⟩ := hp
      by_cases hn : n = 0
      · subst hn; ext <;> simp [h1 (by decide)]
      · by_cases hn' : n = 1
        · subst hn'; ext <;> simp [h0 hn]
        · ext <;> simp [hn, hn', h0 hn, h1 hn']
    · obtain ⟨h0, h1⟩ := hp
      ext
      · by_cases hj : j = 0
        · subst hj; simp [h0 hij]
        · simp [hj]
      · by_cases hj : j = 1
        · subst hj; simp [h1 hij]
        · simp [hj]
    · exact ⟨{0, 1}, by simp⟩
  smul_mem {i n a p} ha hp := by
    have hc : ∀ m : ℕ, (m : ℤ) ≠ i → a.coeff m = 0 := fun m hm => by
      by_contra h
      exact hm (((AddMonoidAlgebra.mem_gradeBy_iff _ _ _ _).1 ha) (Finsupp.mem_support_iff.2 h))
    show pairAction k a p ∈ _
    rw [pairAction_apply]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases h0 : i = 0
      · simp [hp.1 (by omega)]
      · simp [hc 0 (by simpa using Ne.symm h0)]
    · by_cases h0 : i = 0
      · subst h0
        simp [hp.2 (by omega), hc 1 (by decide)]
      · by_cases h1 : i = 1
        · subst h1
          simp [hp.1 (by omega), hc 0 (by decide)]
        · simp [hc 0 (by simpa using Ne.symm h0), hc 1 (by simpa using Ne.symm h1)]

/-- The pairs have finite dimension. -/
instance finite_nilpotentPair :
    Module.Finite k (RestrictScalars k (AddMonoidAlgebra k ℕ) (nilpotentPair k)) := by
  refine Module.Finite.of_surjective
    ({ toFun := fun p => (RestrictScalars.addEquiv k (AddMonoidAlgebra k ℕ) (nilpotentPair k)).symm p
       map_add' := fun _ _ => rfl
       map_smul' := fun r p => ?_ } :
      PairCarrier k →ₗ[k] RestrictScalars k (AddMonoidAlgebra k ℕ) (nilpotentPair k))
    (RestrictScalars.addEquiv k (AddMonoidAlgebra k ℕ) (nilpotentPair k)).symm.surjective
  show r • p = pairAction k (algebraMap k _ r) p
  rw [AlgHom.commutes]
  rfl

end GradedModuleCatB
