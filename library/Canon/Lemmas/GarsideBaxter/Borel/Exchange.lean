/-
The exchange and commutation relations of the positive modes on modules over the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Borel.Action
import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumAffine.OfModule

/-!
# Relations of the positive modes

The relations of the loop algebra between the modes `x^+_{i,m}` (`m ≥ 0`), `x^-_{i,r}` (`r ≥ 1`)
and `φ^+_{i,n}`, as relations of operators on a module over the Borel algebra, given that these
modes lie in the Borel algebra.

## Main statements

* `GarsideBaxter.Borel.toLoop_phi_exchange`: the exchange relation in the loop algebra.
* `GarsideBaxter.Borel.xPlus_mul_xMinus`: the commutator of the two currents.
* `GarsideBaxter.Borel.phiPlus_exchange`: the exchange with the raising current.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Borel

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- **The exchange of `φ^+_i` with a current in the loop algebra.** -/
theorem toLoop_phi_exchange (s : ℤˣ) (i j : I) (n : ℕ) (l : ℤ) :
    toLoop C q (phi C q 1 i (n + 1 : ℕ)) * toLoop C q (x C q s j l) -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (toLoop C q (phi C q 1 i n) * toLoop C q (x C q s j (l + 1))) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (toLoop C q (x C q s j l) * toLoop C q (phi C q 1 i (n + 1 : ℕ))) -
        toLoop C q (x C q s j (l + 1)) * toLoop C q (phi C q 1 i n) := by
  let _ : Module (QuantumAffine C q) (QuantumLoop C q) :=
    Module.compHom _ (toLoop C q).toRingHom
  have hact : ∀ (u : QuantumAffine C q) (a : QuantumLoop C q), u • a = toLoop C q u * a :=
    fun _ _ => rfl
  have : IsScalarTower ℂ (QuantumAffine C q) (QuantumLoop C q) :=
    ⟨fun c u a => by rw [hact, hact, map_smul, smul_mul_assoc]⟩
  have hc : ∀ a : QuantumLoop C q, cHalf C q 1 • a = a := fun a => by
    rw [hact, show toLoop C q (cHalf C q 1) = 1 from
      (RingQuot.mkAlgHom_rel ℂ (show LoopRel C q _ _ from ⟨rfl, rfl⟩)).trans (map_one (toLoop C q)),
      one_mul]
  have h := LinearMap.congr_fun
    ((exchangeRelations_x (V := QuantumLoop C q) hc s j).plus i n l) 1
  have ht : (q ^ ((s : ℤ) * ((C.d i : ℤ) * C.cartan i j)) : ℂˣ) =
      qPow C q i ^ ((s : ℤ) * C.cartan i j) := by
    rw [qPow, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  simpa only [ht, Sum.elim_inl, phiMode, Units.val_one, one_mul, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.mul_apply, Algebra.lsmul_apply, hact, mul_one] using h

variable [Fintype I] [DecidableEq I]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- **The commutator of `x^+_{i,s}` and `x^-_{j,r}`**, `r ≥ 1`, `s ≥ 0`: only `φ^+` occurs. -/
theorem xPlus_mul_xMinus (hxp : ∀ i (m : ℕ), toLoop C q (x C q 1 i m) ∈ borel C q)
    (hxm : ∀ j (r : ℕ), toLoop C q (x C q (-1) j (r + 1 : ℕ)) ∈ borel C q)
    (hφ : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q) (i j : I) (s r : ℕ) :
    xPlus C q V i s * xMinus C q V j (r + 1 : ℕ) = xMinus C q V j (r + 1 : ℕ) * xPlus C q V i s +
      if i = j then ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
        phiPlus C q V i (s + (r + 1)) else 0 := by
  have hrel : toLoop C q (x C q 1 i s) * toLoop C q (x C q (-1) j (r + 1 : ℕ)) =
      toLoop C q (x C q (-1) j (r + 1 : ℕ)) * toLoop C q (x C q 1 i s) +
        if i = j then ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
          toLoop C q (phi C q 1 i ((s + (r + 1) : ℕ) : ℤ)) else 0 := by
    rcases eq_or_ne i j with rfl | hij
    · have h := map_x_commutator (π := toLoop C q)
        ((RingQuot.mkAlgHom_rel ℂ (show LoopRel C q _ _ from ⟨rfl, rfl⟩)).trans
          (map_one (toLoop C q))) i s (r + 1 : ℕ)
      rw [phi_eq_zero i (s := -1) (n := (s : ℤ) + (r + 1 : ℕ))
        (by rw [Units.val_neg, Units.val_one]; omega), map_zero, sub_zero] at h
      rw [if_pos rfl, ← sub_eq_iff_eq_add', h, Nat.cast_add s]
    · rw [if_neg hij, add_zero, ← map_mul, x_mul_x_of_ne hij, map_mul]
  rw [xPlus, xMinus, ← act_mul (hxp i s) (hxm j r), ← act_mul (hxm j r) (hxp i s), hrel]
  split_ifs
  · rw [act_add (mul_mem (hxm j r) (hxp i s)) (Subalgebra.smul_mem _ (hφ i _) _),
      act_smul _ (hφ i _)]
    rfl
  · simp

/-- **The exchange of `φ^+_j` with a raising current.** -/
theorem phiPlus_exchange (hxp : ∀ i (m : ℕ), toLoop C q (x C q 1 i m) ∈ borel C q)
    (hφ : ∀ i (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q) (i j : I) (n l : ℕ) :
    phiPlus C q V j (n + 1) * xPlus C q V i l -
        ((qPow C q j ^ C.cartan j i : ℂˣ) : ℂ) •
          (phiPlus C q V j n * xPlus C q V i (l + 1 : ℕ)) =
      ((qPow C q j ^ C.cartan j i : ℂˣ) : ℂ) • (xPlus C q V i l * phiPlus C q V j (n + 1)) -
        xPlus C q V i (l + 1 : ℕ) * phiPlus C q V j n := by
  have h := congrArg (act C q V) (toLoop_phi_exchange (C := C) (q := q) 1 j i n (l : ℤ))
  simp only [Units.val_one, one_mul, show (l : ℤ) + 1 = ((l + 1 : ℕ) : ℤ) by push_cast; rfl] at h
  rw [act_sub (mul_mem (hφ _ _) (hxp _ _))
      (Subalgebra.smul_mem _ (mul_mem (hφ _ _) (hxp _ _)) _),
    act_smul _ (mul_mem (hφ _ _) (hxp _ _)), act_mul (hφ _ _) (hxp _ _),
    act_mul (hφ _ _) (hxp _ _),
    act_sub (Subalgebra.smul_mem _ (mul_mem (hxp _ _) (hφ _ _)) _) (mul_mem (hxp _ _) (hφ _ _)),
    act_smul _ (mul_mem (hxp _ _) (hφ _ _)), act_mul (hxp _ _) (hφ _ _),
    act_mul (hxp _ _) (hφ _ _)] at h
  exact h

end GarsideBaxter.Borel
