/-
The powers of the first row of the matrix of a loop are not central.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.RankOne
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionAlgebra
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The `ℓ`-th power of a corner of a loop on a plane

Let `q` be a primitive root of unity of odd order `ℓ > 1`.  In `D_q(Mat(Q, d))` for a loop on a
plane the element `a₁₁ ^ ℓ` is not central.

* `FurtherTheorems.QuiverCentre.isReflection_two`: the reflection equation of a matrix of size two.
* `FurtherTheorems.QuiverCentre.pow_notMem_center`: the power is not central.
-/

noncomputable section

open Matrix

namespace FurtherTheorems.QuiverCentre

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

variable {q : ℂˣ} {ℓ : ℕ}

/-- The relations of the entries of a matrix of size two give the reflection equation. -/
theorem isReflection_two {B : Type} [Ring B] [Algebra ℂ B] {a b c d : B}
    (hba : b * a = ((q : ℂ) ^ 2)⁻¹ • (a * b)) (hca : c * a = (q : ℂ) ^ 2 • (a * c))
    (hda : d * a = a * d)
    (hdb : d * b = b * d - (((q : ℂ) ^ 2)⁻¹ * (1 - ((q : ℂ) ^ 2)⁻¹)) • (a * b))
    (hdc : d * c = c * d + (1 - ((q : ℂ) ^ 2)⁻¹) • (a * c))
    (hbc : b * c = c * b + (1 - ((q : ℂ) ^ 2)⁻¹) • (a * a - a * d)) :
    IsReflection q !![d, b; c, a] := by
  ext ⟨i, j⟩ ⟨r, s⟩
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, glRMatrix, legOne, legTwo,
      Matrix.one_apply]
  all_goals
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      add_mul, sub_mul, mul_sub, hba, hca, hda, hdb, hdc, hbc]
  all_goals
    match_scalars <;> field_simp <;> ring

/-- A matrix with the reflection equation, in which the power of the first corner is not central. -/
theorem exists_isReflection_not_commute (hq : IsPrimitiveRoot (q : ℂ) ℓ) (hℓ : Odd ℓ)
    (hℓ1 : 1 < ℓ) : ∃ A : Matrix (Fin 2) (Fin 2) (Module.End ℂ (ZMod ℓ → ℂ)),
      IsReflection q A ∧ ¬ Commute (A 0 0 ^ ℓ) (A 1 0) := by
  have : NeZero ℓ := ⟨by omega⟩
  have hω : IsPrimitiveRoot ((q : ℂ) ^ 2) ℓ := hq.pow_of_coprime 2 hℓ.coprime_two_left
  let ε := AddChar.zmodChar ℓ hω.pow_eq_one
  have hε1 : ε 1 = (q : ℂ) ^ 2 := by
    simpa using AddChar.zmodChar_apply' hω.pow_eq_one 1
  have hε : ∀ n, ε (n - 1) = ((q : ℂ) ^ 2)⁻¹ * ε n := fun n => by
    rw [← hε1, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul, neg_add_eq_sub]
  have hε' : ∀ n, ε (n + 1) = (q : ℂ) ^ 2 * ε n := fun n => by
    rw [AddChar.map_add_eq_mul, hε1, mul_comm]
  let a := weightedShift (fun n => ε n) 0
  let b := weightedShift (fun n => ε (n - 1) - ε (n - 1) ^ 2) (-1)
  let c := weightedShift (fun _ : ZMod ℓ => (1 : ℂ)) 1
  let d := weightedShift (fun n => 1 - ε (n - 1)) 0
  have key : ∀ {φ ψ : Module.End ℂ (ZMod ℓ → ℂ)}, (∀ f n, φ f n = ψ f n) → φ = ψ := fun h =>
    LinearMap.ext fun f => funext fun n => h f n
  refine ⟨!![d, b; c, a], isReflection_two ?_ ?_ ?_ ?_ ?_ ?_, fun h => ?_⟩
  iterate 6
    refine key fun f n => ?_
    simp [a, b, c, d, weightedShift, hε, hε', ← sub_eq_add_neg]
    ring
  have hd : d ^ ℓ = weightedShift (fun n => (1 - ε (n - 1)) ^ ℓ) 0 := by
    simp [d, weightedShift_pow]
  have h' : d ^ ℓ * c = c * d ^ ℓ := h
  rw [hd] at h'
  have := congrFun (LinearMap.congr_fun h' fun _ => 1) 1
  simp only [c, weightedShift, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, sub_self,
    AddChar.map_zero_eq_one, add_zero, mul_one, one_mul, add_sub_cancel_right, hε1,
    zero_pow hℓ.pos.ne'] at this
  exact hω.ne_one hℓ1 (sub_eq_zero.1 (pow_eq_zero_iff hℓ.pos.ne' |>.1 this.symm)).symm

/-- The matrix of a loop and zero for the reversed loop satisfy the relations of the quiver. -/
theorem isQuiverFamily_loop {B : Type} [Ring B] [Algebra ℂ B] {N : ℕ} {A : Matrix (Fin N) (Fin N) B}
    (h : IsReflection q A) :
    IsQuiverFamily q (Q := oneLoop) (d := fun _ => N) fun x => Sum.elim (fun _ => A) 0 x := by
  exact ⟨fun e he => ⟨h, by simp, by simp⟩, fun e he => absurd rfl he, fun x y hxy => absurd hxy
    (by rw [Subsingleton.elim (Sum.elim id id x) (Sum.elim id id y)]; exact lt_irrefl _)⟩

/-- **The `ℓ`-th power of the first corner is not central.** -/
theorem pow_notMem_center (hq : IsPrimitiveRoot (q : ℂ) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) :
    QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) (0 : Fin 2) (0 : Fin 2) ^ ℓ ∉
      Subalgebra.center ℂ (QuantumQuiverAlgebra q oneLoop fun _ => 2) := fun hc => by
  obtain ⟨A, hA, hcomm⟩ := exists_isReflection_not_commute hq hℓ hℓ1
  have hg : ∀ i j : Fin 2, quiverLift _ (isQuiverFamily_loop hA)
      (QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) i j) = A i j :=
    quiverLift_gen (Q := oneLoop) (d := fun _ => 2) _ (isQuiverFamily_loop hA) (.inl 0)
  have h := congrArg (quiverLift _ (isQuiverFamily_loop hA)) (Subalgebra.mem_center_iff.1 hc
    (QuantumQuiverAlgebra.gen q oneLoop (fun _ => 2) (.inl 0) (1 : Fin 2) (0 : Fin 2)))
  rw [map_mul, map_mul, map_pow, hg, hg] at h
  exact hcomm h.symm

end FurtherTheorems.QuiverCentre

end
