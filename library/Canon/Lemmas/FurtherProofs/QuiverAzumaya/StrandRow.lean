/-
Rows of several braided strands.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.StrandRing

/-!
# Rows of several strands

The operators on several strands act on rows from the right. A row of `n + 1` strands is built from
a row of the last `n` strands and one of the first strand.

* `FurtherProofs.QuiverAzumaya.consRow`: one more strand in front of the others.
* `FurtherProofs.QuiverAzumaya.consRow_vecMul_succ`: the braidings behind the first strand.
* `FurtherProofs.QuiverAzumaya.consRow_consRow_vecMul_zero`: the braiding of the first two.
* `FurtherProofs.QuiverAzumaya.consRow_vecMul_single`: an operator on the first strand.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius

section SiteRows

variable {ι I B : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [Ring B]

/-- A row times an operator at one site. -/
theorem vecMul_single_apply (i : ι) (X : Matrix I I B) (r : (ι → I) → B) (J : ι → I) :
    (r ᵥ* SiteMatrix.single i X) J = ∑ y, r (Function.update J i y) * X y (J i) := by
  have h := SiteMatrix.sum_agree_eq_sum_update i J fun K => r K * X (K i) (J i)
  simp only [Function.update_self] at h
  rw [← h, Matrix.vecMul_apply_eq_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [SiteMatrix.single_apply, mul_ite, mul_zero]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl

/-- A row times an operator at two sites. -/
theorem vecMul_pair_apply {i j : ι} (hij : i ≠ j) (M : Matrix (I × I) (I × I) B)
    (r : (ι → I) → B) (J : ι → I) : (r ᵥ* SiteMatrix.pair i j M) J =
      ∑ p : I × I, r (Function.update (Function.update J i p.1) j p.2) * M p (J i, J j) := by
  have h := SiteMatrix.sum_agree_two hij J fun K => r K * M (K i, K j) (J i, J j)
  simp only [Function.update_self, Function.update_of_ne hij] at h
  rw [← h, Matrix.vecMul_apply_eq_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [SiteMatrix.pair_apply, mul_ite, mul_zero]
  exact if_congr (forall₃_congr fun _ _ _ => eq_comm) rfl rfl

end SiteRows

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {V : Type*}
  [Fintype V] [DecidableEq V] {d : V → ℕ}

omit [Fintype V] in
/-- The entries of the braiding are central. -/
theorem commute_braiding (s : Bool) (p r : Pairs d) (b : B) :
    Commute (braiding q B d s p r) b := by
  rw [braiding_apply]
  refine Commute.add_left ?_ ?_ <;> split_ifs
  exacts [.zero_left b, .one_left b, .zero_left b, Algebra.commutes _ b, .zero_left b]

variable (k) in
/-- One more strand in front of the others, in the row `r`. -/
def consRow (r : (Σ v, Fin (d v)) → B) {n : ℕ} :
    ((Fin n → Σ v, Fin (d v)) → B) →ₗ[k] (Fin (n + 1) → Σ v, Fin (d v)) → B where
  toFun ρ J := ρ (Fin.tail J) * r (J 0)
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => smul_mul_assoc _ _ _

omit [Fintype V] [DecidableEq V] in
/-- The values of the row. -/
theorem consRow_apply (r : (Σ v, Fin (d v)) → B) {n : ℕ} (ρ : (Fin n → Σ v, Fin (d v)) → B)
    (J : Fin (n + 1) → Σ v, Fin (d v)) : consRow k r ρ J = ρ (Fin.tail J) * r (J 0) := rfl

/-- The braiding of two strands behind the first. -/
theorem consRow_vecMul_succ (r : (Σ v, Fin (d v)) → B) {n : ℕ}
    (ρ : (Fin n → Σ v, Fin (d v)) → B) (s : Bool) (i : ℕ) :
    consRow k r ρ ᵥ* strandBraid q B d (n + 1) s (i + 1) =
      consRow k r (ρ ᵥ* strandBraid q B d n s i) := by
  by_cases hi : i + 1 < n
  · rw [strandBraid, strandBraid, dif_pos hi, dif_pos (Nat.succ_lt_succ hi)]
    ext J
    rw [vecMul_pair_apply (by simp), consRow_apply, vecMul_pair_apply (by simp), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : Fin.tail (Function.update (Function.update J (Fin.succ ⟨i, by omega⟩) p.1)
          (Fin.succ ⟨i + 1, hi⟩) p.2) =
        Function.update (Function.update (Fin.tail J) ⟨i, by omega⟩ p.1) ⟨i + 1, hi⟩ p.2 := by
      rw [Fin.tail_update_succ, Fin.tail_update_succ]
    rw [consRow_apply, mul_assoc, mul_assoc, (commute_braiding s p _ _).eq]
    refine congrArg₂ _ (congrArg ρ e) (congrArg₂ _ (congrArg _ ?_) rfl)
    simp [Function.update_of_ne, Fin.ext_iff]
  · rw [strandBraid, strandBraid, dif_neg hi, dif_neg fun h => hi (Nat.lt_of_succ_lt_succ h),
      Matrix.vecMul_one, Matrix.vecMul_one]

/-- The braiding of the first two strands. -/
theorem consRow_consRow_vecMul_zero (r r' : (Σ v, Fin (d v)) → B) {n : ℕ}
    (ρ : (Fin n → Σ v, Fin (d v)) → B) (s : Bool) (J : Fin (n + 1 + 1) → Σ v, Fin (d v)) :
    (consRow k r (consRow k r' ρ) ᵥ* strandBraid q B d (n + 1 + 1) s 0) J =
      ρ (Fin.tail (Fin.tail J)) *
        ((fun p : Pairs d => r' p.2 * r p.1) ᵥ* braiding q B d s) (J 0, J 1) := by
  rw [strandBraid, dif_pos (by omega), vecMul_pair_apply (by simp), Matrix.vecMul_apply_eq_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e₁ : Fin.tail (Fin.tail (Function.update (Function.update J 0 p.1) 1 p.2)) =
      Fin.tail (Fin.tail J) := by
    rw [← Fin.succ_zero_eq_one, Fin.tail_update_succ, Fin.tail_update_zero, Fin.tail_update_zero]
  have e₂ : Function.update (Function.update J 0 p.1) 1 p.2 0 = p.1 := by simp
  have e₃ : Function.update (Function.update J 0 p.1) 1 p.2 1 = p.2 := by simp
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg ρ e₁) (congrArg r' e₃)) (congrArg r e₂)) rfl

/-- An operator on the first strand. -/
theorem consRow_vecMul_single (r : (Σ v, Fin (d v)) → B) {n : ℕ}
    (ρ : (Fin n → Σ v, Fin (d v)) → B) (P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) :
    consRow k r ρ ᵥ* SiteMatrix.single 0 P = consRow k (r ᵥ* P) ρ := by
  ext J
  rw [vecMul_single_apply]
  simp only [consRow_apply, Fin.tail_update_zero, Function.update_self,
    Matrix.vecMul_apply_eq_sum, Finset.mul_sum, mul_assoc]

end FurtherProofs.QuiverAzumaya

end
