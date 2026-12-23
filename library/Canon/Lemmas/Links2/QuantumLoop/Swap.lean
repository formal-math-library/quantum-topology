/-
The exchange of raising and lowering currents, for inverse parameters.
-/
import Canon.Lemmas.QuantumAffine.Transfer.LoopGenerators

/-!
# The exchange of raising and lowering currents

In the quantum loop algebra with the parameter `q` the elements `x^∓_{i,r}` and `φ^±_{i,n}` satisfy
the relations of `x^±_{i,r}` and `φ^±_{i,n}` with the parameter `p = q⁻¹`.

* `Published2.QuantumLoop.swapHom`: the algebra map.
* `Published2.QuantumLoop.swapHom_comp`: its composite with that in the other direction.
-/

namespace Published2.QuantumLoop

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop

variable {I : Type} (C : CartanDatum I) {p q : ℂˣ}

/-- The inverse parameter of a node. -/
theorem qPow_eq_inv (h : p * q = 1) (i : I) : qPow C p i = (qPow C q i)⁻¹ := by
  rw [qPow, qPow, ← inv_pow, eq_inv_of_mul_eq_one_left h]

/-- The Cartan series do not change. -/
theorem realPhi_swap (hpq : p * q = 1) (s : ℤˣ) (i : I) (n : ℤ) :
    realPhi C p (kgen C q) (fun i r => -hgen C q i r) s i n = phiGen C q s i n := by
  rw [← realPhi_gen, realPhi, realPhi, qPow_eq_inv C hpq]
  congr 3
  funext m
  rw [smul_neg, ← neg_smul, ← mul_neg, neg_sub, inv_inv]

/-- The exchanged currents satisfy the relations for the inverse parameter. -/
noncomputable def swapRealisation (hpq : p * q = 1) : Realisation C p (QuantumLoop C q) where
  x s := xgen C q (-s)
  h i r := -hgen C q i r
  k := kgen C q
  k_comm := kgen_comm
  k_h i j r _ := (kgen_comm_hgen i j r).neg_right
  h_h i j r t _ _ := (hgen_comm i j r t).neg_left.neg_right
  k_x s i j r := by rw [kgen_mul_xgen, qPow_eq_inv C hpq]; simp
  h_x s i j r l _ := by
    rw [neg_mul, mul_neg, ← neg_sub', hgen_commutator_xgen, hCoeff, hCoeff, qPow_eq_inv C hpq,
      qInt_inv, ← neg_smul]
    simp
  exchange s i j r l := by
    have h := xgen_exchange (C := C) (q := q) (-s) i j r l
    rw [qPow_eq_inv C hpq]
    simpa using h
  commutator i r l := by
    have h := xgen_commutator (C := C) (q := q) i l r
    rw [realPhi_swap C hpq, realPhi_swap C hpq, neg_neg, ← neg_sub, h, add_comm r l,
      qPow_eq_inv C hpq, inv_inv, ← neg_smul, ← inv_neg, neg_sub]
  commute_of_ne i j r l hij := by
    rw [neg_neg]
    exact (xgen_commute_of_ne (Ne.symm hij) l r).symm
  serre s i j r l hij := by
    have h := serreExpr_xgen (C := C) (q := q) (-s) hij r l
    simpa only [serreExpr, qPow_eq_inv C hpq, qBinomial_inv] using h

/-- The algebra map that exchanges the raising and the lowering currents. -/
noncomputable def swapHom (hpq : p * q = 1) : QuantumLoop C p →ₐ[ℂ] QuantumLoop C q :=
  (swapRealisation C hpq).hom

/-- The value on the currents. -/
theorem swapHom_xgen (hpq : p * q = 1) (s : ℤˣ) (i : I) (r : ℤ) :
    swapHom C hpq (xgen C p s i r) = xgen C q (-s) i r :=
  Realisation.hom_xgen _ _ _ _

/-- The value on the Cartan modes. -/
theorem swapHom_hgen (hpq : p * q = 1) (i : I) (r : ℤ) :
    swapHom C hpq (hgen C p i r) = -hgen C q i r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · exact Realisation.hom_hgen _ _ hr

/-- The value on the Cartan series. -/
theorem swapHom_phiGen (hpq : p * q = 1) (s : ℤˣ) (i : I) (n : ℤ) :
    swapHom C hpq (phiGen C p s i n) = phiGen C q s i n :=
  (Realisation.hom_phiGen _ _ _ _).trans (realPhi_swap C hpq s i n)

/-- The value on the units `k_i`. -/
theorem swapHom_kgen (hpq : p * q = 1) (i : I) :
    swapHom C hpq (kgen C p i : QuantumLoop C p) = (kgen C q i : QuantumLoop C q) :=
  Realisation.hom_kgen _ _

/-- The exchange in the other direction is inverse. -/
theorem swapHom_comp (hpq : p * q = 1) (hqp : q * p = 1) :
    (swapHom C hpq).comp (swapHom C hqp) = AlgHom.id ℂ (QuantumLoop C q) :=
  algHom_ext (fun s i r => by simp [swapHom_xgen]) (fun i r => by simp [swapHom_hgen])
    fun i => by simp [swapHom_kgen]

end Published2.QuantumLoop
