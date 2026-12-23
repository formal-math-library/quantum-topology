/-
The standard vectors of a tensor product of integrable modules, formed with the bar-conjugate
coproduct.
-/
import Canon.Lemmas.FurtherNotions.TensorBar.Generators
import Canon.Lemmas.FurtherNotions.TensorBar.ShapovalovForm
import Canon.Lemmas.QuantumGroup.StandardVector
import Canon.Lemmas.QuantumGroup.TensorPure

/-!
# Standard vectors for the bar-conjugate coproduct

The standard vectors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` formed with the coproduct `F_i ⊗ K_i + 1 ⊗ F_i`,
`E_i ⊗ 1 + K_i⁻¹ ⊗ E_i` are the images of those formed with `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`,
`E_i ⊗ 1 + K_i ⊗ E_i` under the tensor product of the bar involutions.  This gives their recursion
on the rightmost strand, their values on two factors and their integrality.
-/

open scoped TensorProduct

namespace FurtherNotions.TensorBar

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

section RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- If the rightmost strand is red, the standard vector is that of the triple without this strand,
tensored with the highest weight vector of the last factor. -/
theorem carrier_standardVector_bar_of_last_red (lam : Fin (l + 1) → I → ℕ) {ν : Multiset I}
    (s : KLR.StendhalTriple lam ν) (s' : KLR.StendhalTriple (fun m => lam m.castSucc) ν)
    (up : Fin (Multiset.card ν) → Bool) (hseq : s'.seq = s.seq)
    (hκ : ∀ m, s'.kappa m = s.kappa m.castSucc)
    (hlast : (s.kappa (Fin.last l)).val = Multiset.card ν) :
    Carrier.standardVector C lam s up true =
      PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (Carrier.standardVector C (fun m => lam m.castSucc) s' up true)
        (vector C (lam (Fin.last l))) := by
  rw [← piTensorBar_standardVector,
    standardVector_of_last_red_oriented C lam s s' up hseq hκ hlast, piTensorBar_snocTensor,
    piTensorBar_standardVector, bar_vector]

/-- If the rightmost strand is black with label `j`, the standard vector is `F_j`, or `E_j` if the
strand is oriented upwards, of that of the triple without this strand, through the bar-conjugate
coproduct. -/
theorem carrier_standardVector_bar_of_last_black {ν ν' : Multiset I}
    (s : KLR.StendhalTriple lam ν) (t : KLR.StendhalTriple lam ν') (j : I)
    (up : Fin (Multiset.card ν) → Bool) (up' : Fin (Multiset.card ν') → Bool)
    (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val)
    (hup : ∀ a : Fin (Multiset.card ν), up' (Fin.cast hcard.symm a.castSucc) = up a) :
    Carrier.standardVector C lam t up' true =
      (if up' (Fin.cast hcard.symm (Fin.last _)) then piTensorEBar C lam j
        else piTensorFBar C lam j) (Carrier.standardVector C lam s up true) := by
  rw [← piTensorBar_standardVector,
    standardVector_of_last_black_oriented C lam s t j up up' hcard hseq hlast hκ hup,
    ← piTensorBar_standardVector]
  split_ifs
  · exact piTensorBar_piTensorE C lam j _
  · exact piTensorBar_piTensorF C lam j _

/-- Two red strands and one black strand with label `j` on their right: the standard vector is
`q_j ^ (λ₂(j)) • F_j v ⊗ v' + v ⊗ F_j v'`. -/
theorem carrier_standardVector_bar_singleton_right (lam : Fin 2 → I → ℕ) (j : I)
    (s : KLR.StendhalTriple lam ({j} : Multiset I)) (h0 : (s.kappa 0).val = 0)
    (h1 : (s.kappa 1).val = 0) :
    Carrier.standardVector C lam s (bar := true) =
      (RatFunc.X : RatFunc ℚ) ^ (C.d j * lam 1 j) •
          PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
            (opF C (lam 0) j (vector C (lam 0)))) +
        PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 1
          (opF C (lam 1) j (vector C (lam 1)))) := by
  rw [← piTensorBar_standardVector, standardVector_singleton_right C lam j s h0 h1,
    piTensorBar_piTensorF, piTensorBar_tprod_vector, piTensorFBar_tprod_vector_two]

/-- Two red strands and one black strand with label `j` between them: the standard vector is
`F_j v ⊗ v'`. -/
theorem carrier_standardVector_bar_singleton_between (lam : Fin 2 → I → ℕ) (j : I)
    (s : KLR.StendhalTriple lam ({j} : Multiset I)) (h0 : (s.kappa 0).val = 0)
    (h1 : (s.kappa 1).val = 1) :
    Carrier.standardVector C lam s (bar := true) =
      PiTensorProduct.tprod (RatFunc ℚ) (Function.update (fun m => vector C (lam m)) 0
        (opF C (lam 0) j (vector C (lam 0)))) := by
  rw [← piTensorBar_standardVector, standardVector_singleton_between C lam j s h0 h1,
    piTensorBar_tprod_update_opF]

/-- Two red strands and one black strand with label `j` on their right: the two coproducts give
different vectors, when `F_j` kills neither highest weight vector. -/
theorem carrier_standardVector_bar_ne (lam : Fin 2 → I → ℕ) (j : I)
    (s : KLR.StendhalTriple lam ({j} : Multiset I)) (h0 : (s.kappa 0).val = 0)
    (h1 : (s.kappa 1).val = 0) (hl0 : 1 ≤ lam 0 j) (hl1 : 1 ≤ lam 1 j) :
    Carrier.standardVector C lam s (bar := true) ≠ Carrier.standardVector C lam s := by
  intro h
  rw [carrier_standardVector_bar_singleton_right C lam j s h0 h1,
    standardVector_singleton_right C lam j s h0 h1, piTensorF_tprod_vector_two,
    add_left_inj] at h
  obtain ⟨φ, hφ, -, -⟩ := exists_dual_tprod_update_opF C lam j 0 hl0
  have h2 := congrArg φ h
  rw [map_smul, map_smul, hφ, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
  have h3 : (RatFunc.X : RatFunc ℚ) ^ (C.d j * lam 1 j * 2) = 1 := by
    rw [pow_mul, sq]
    nth_rewrite 1 [h2]
    exact inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero)
  have hd := C.d_pos j
  exact LusztigFree.X_pow_ne_one
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) two_ne_zero) h3

end RootForm

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- Without black strands the standard vector is the tensor product of the highest weight
vectors. -/
theorem standardVector_bar_of_no_black
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) (0 : Multiset I)) :
    standardVector W lam hlam s (bar := true) =
      ⨂ₜ[RatFunc ℚ] m, IntegrableModule.vector W (lam m) (hlam m) := by
  rw [← tensorBar_standardVector]
  exact (congrArg _ (standardVector_of_no_black C (fun m => labels W (lam m)) s)).trans
    (piTensorBar_tprod_vector C fun m => labels W (lam m))

/-- If the rightmost strand is red, the standard vector is that of the triple without this strand,
tensored with the highest weight vector of the last factor. -/
theorem standardVector_bar_of_last_red (lam : Fin (l + 1) → P) (hlam : ∀ m, W.IsDominant (lam m))
    {ν : Multiset I} (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (s' : KLR.StendhalTriple (fun (m : Fin l) i => (W.coroot i (lam m.castSucc)).toNat) ν)
    (up : Fin (Multiset.card ν) → Bool) (hseq : s'.seq = s.seq)
    (hκ : ∀ m, s'.kappa m = s.kappa m.castSucc)
    (hlast : (s.kappa (Fin.last l)).val = Multiset.card ν) :
    standardVector W lam hlam s up true =
      PiTensorProduct.snocTensor (fun m => IntegrableModule W (lam m) (hlam m))
        (standardVector W (fun m => lam m.castSucc) (fun m => hlam m.castSucc) s' up true)
        (IntegrableModule.vector W (lam (Fin.last l)) (hlam (Fin.last l))) :=
  carrier_standardVector_bar_of_last_red C (fun m => labels W (lam m)) s s' up hseq hκ hlast

/-- If the rightmost strand is black with label `j` and oriented downwards, the standard vector is
`F_j` of that of the triple without this strand, through the coproduct `F_j ⊗ K_j + 1 ⊗ F_j`. -/
theorem standardVector_bar_of_last_black {ν ν' : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (t : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν') (j : I)
    (up : Fin (Multiset.card ν) → Bool) (up' : Fin (Multiset.card ν') → Bool)
    (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val)
    (hup : ∀ a : Fin (Multiset.card ν), up' (Fin.cast hcard.symm a.castSucc) = up a)
    (hdown : up' (Fin.cast hcard.symm (Fin.last _)) = false) :
    standardVector W lam hlam t up' true =
      actF W lam hlam j (standardVector W lam hlam s up true) := by
  rw [actF_eq]
  have h := carrier_standardVector_bar_of_last_black C (fun m => labels W (lam m)) s t j up up'
    hcard hseq hlast hκ hup
  rw [hdown] at h
  exact h

/-- If the rightmost strand is black with label `j` and oriented upwards, the standard vector is
`E_j` of that of the triple without this strand, through the coproduct `E_j ⊗ 1 + K_j⁻¹ ⊗ E_j`. -/
theorem standardVector_bar_of_last_black_up {ν ν' : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν)
    (t : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν') (j : I)
    (up : Fin (Multiset.card ν) → Bool) (up' : Fin (Multiset.card ν') → Bool)
    (hcard : Multiset.card ν' = Multiset.card ν + 1)
    (hseq : ∀ a : Fin (Multiset.card ν), t.seq (Fin.cast hcard.symm a.castSucc) = s.seq a)
    (hlast : t.seq (Fin.cast hcard.symm (Fin.last _)) = j)
    (hκ : ∀ m, (t.kappa m).val = (s.kappa m).val)
    (hup : ∀ a : Fin (Multiset.card ν), up' (Fin.cast hcard.symm a.castSucc) = up a)
    (hlastup : up' (Fin.cast hcard.symm (Fin.last _)) = true) :
    standardVector W lam hlam t up' true =
      actE W lam hlam j (standardVector W lam hlam s up true) := by
  rw [actE_eq]
  have h := carrier_standardVector_bar_of_last_black C (fun m => labels W (lam m)) s t j up up'
    hcard hseq hlast hκ hup
  rw [hlastup] at h
  exact h

/-- The standard vectors lie in the integral form of the tensor product. -/
theorem standardVector_bar_mem_piTensorIntegralForm {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν) :
    standardVector W lam hlam s (bar := true) ∈ piTensorIntegralForm W lam hlam := by
  rw [← tensorBar_standardVector]
  exact tensorBar_mem_piTensorIntegralForm W lam hlam
    (standardVector_mem_piTensorIntegralForm C (fun m => labels W (lam m)) s)

/-- Two red strands and one black strand with label `j` on their right: the standard vector is
`q_j ^ ⟨h_j, λ₂⟩ • F_j v ⊗ v' + v ⊗ F_j v'`. -/
theorem standardVector_bar_singleton_right (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (j : I) (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ({j} : Multiset I))
    (h0 : (s.kappa 0).val = 0) (h1 : (s.kappa 1).val = 0) :
    standardVector W lam hlam s (bar := true) =
      (RatFunc.X : RatFunc ℚ) ^ (C.d j * (W.coroot j (lam 1)).toNat) •
          (⨂ₜ[RatFunc ℚ] m,
            Function.update (fun m => IntegrableModule.vector W (lam m) (hlam m)) 0
              (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
                W.torusDatum j • IntegrableModule.vector W (lam 0) (hlam 0)) m) +
        ⨂ₜ[RatFunc ℚ] m,
          Function.update (fun m => IntegrableModule.vector W (lam m) (hlam m)) 1
            (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              W.torusDatum j • IntegrableModule.vector W (lam 1) (hlam 1)) m := by
  rw [uq_F_smul_eq_opF, uq_F_smul_eq_opF]
  exact carrier_standardVector_bar_singleton_right C (fun m => labels W (lam m)) j s h0 h1

/-- Two red strands and one black strand with label `j` between them: the standard vector is
`F_j v ⊗ v'`. -/
theorem standardVector_bar_singleton_between (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m))
    (j : I) (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ({j} : Multiset I))
    (h0 : (s.kappa 0).val = 0) (h1 : (s.kappa 1).val = 1) :
    standardVector W lam hlam s (bar := true) =
      ⨂ₜ[RatFunc ℚ] m, Function.update (fun m => IntegrableModule.vector W (lam m) (hlam m)) 0
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum j •
          IntegrableModule.vector W (lam 0) (hlam 0)) m := by
  rw [uq_F_smul_eq_opF]
  exact carrier_standardVector_bar_singleton_between C (fun m => labels W (lam m)) j s h0 h1

/-- Two red strands and one black strand with label `j` on their right: the two coproducts give
different vectors, when `F_j` kills neither highest weight vector. -/
theorem standardVector_bar_ne (lam : Fin 2 → P) (hlam : ∀ m, W.IsDominant (lam m)) (j : I)
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ({j} : Multiset I))
    (h0 : (s.kappa 0).val = 0) (h1 : (s.kappa 1).val = 0) (hl0 : 1 ≤ W.coroot j (lam 0))
    (hl1 : 1 ≤ W.coroot j (lam 1)) :
    standardVector W lam hlam s (bar := true) ≠ standardVector W lam hlam s :=
  carrier_standardVector_bar_ne C (fun m => labels W (lam m)) j s h0 h1 (Int.lt_toNat.mpr hl0)
    (Int.lt_toNat.mpr hl1)

end FurtherNotions.TensorBar
