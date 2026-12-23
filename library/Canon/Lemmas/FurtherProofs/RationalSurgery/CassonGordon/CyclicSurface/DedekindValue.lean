/-
The invariant signature of the square of the Fermat surface as a Dedekind sum.
-/
import Canon.Lemmas.NumberTheory.DedekindReciprocity
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.CyclicSurface.FixedSignature

/-!
# The square of the Fermat surface and the Dedekind sum

For the weights `(1, q)` the classes fixed by the whole group of order `N` carry the signature
`-4 ε N² s(q, N)`, and all classes carry the signature zero, with one sign `ε` for all `q`.  So
the signature defect of this action determines `s(q, N)`.

## Main results

* `Knot.CassonGordon.SquareSurface.fixedPart_signature_of_weighted`,
  `Knot.CassonGordon.SquareSurface.exists_sign_forall_fixedPart`
-/

open Set Function AlgebraicTopology FurtherProofs.RationalSurgery.AlgebraicTopology Finset

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface

open _root_.Knot.CassonGordon _root_.Knot.CassonGordon.SquareSurface
open CyclicSurface

variable {N : ℕ} [NeZero N]

/-- The eigen-signature is `-2N` times the sawtooth at the quotient by `N`. -/
theorem eigenSignature_intCast (x : ℤ) :
    ((eigenSignature (x : ZMod N) : ℤ) : ℚ) = -(2 * N * Int.sawtooth ((x : ℚ) / N)) := by
  have hv : (((x : ZMod N).val : ℕ) : ℤ) = x % N := ZMod.val_intCast x
  have h0 : (x : ZMod N) = 0 ↔ x % N = 0 := by
    rw [← ZMod.val_eq_zero, ← hv]
    omega
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hf : Int.fract ((x : ℚ) / N) = ((x % N : ℤ) : ℚ) / N := by
    rw [Int.fract_div_intCast_eq_div_intCast_mod]
  rw [eigenSignature, Int.sawtooth, hf]
  simp only [h0]
  by_cases h : x % N = 0
  · simp [h]
  · rw [if_neg h, if_neg (div_ne_zero (Int.cast_ne_zero.2 h) hN)]
    push_cast
    rw [show (((x : ZMod N).val : ℕ) : ℚ) = ((x % N : ℤ) : ℚ) from by exact_mod_cast hv]
    field_simp
    ring

/-- The eigen-signature is odd. -/
theorem eigenSignature_neg (i : ZMod N) : eigenSignature (-i) = -eigenSignature i := by
  by_cases h : i = 0
  · simp [eigenSignature, h]
  · have : NeZero i := ⟨h⟩
    rw [eigenSignature, eigenSignature, if_neg h, if_neg (neg_ne_zero.2 h), ZMod.val_neg_of_ne_zero,
      Nat.cast_sub (ZMod.val_lt i).le]
    ring

/-- The eigen-signatures add up to zero. -/
theorem sum_eigenSignature : ∑ i : ZMod N, eigenSignature i = 0 := by
  have h : ∑ i : ZMod N, eigenSignature i = -∑ i : ZMod N, eigenSignature i := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
    simp [eigenSignature_neg]
  linarith

/-- The convolution of the eigen-signatures along `q` is `4 N²` times the Dedekind sum. -/
theorem sum_eigenSignature_mul_eq (q : ℤ) :
    ((∑ i : ZMod N, eigenSignature ((q : ZMod N) * i) * eigenSignature i : ℤ) : ℚ) =
      4 * (N : ℚ) ^ 2 * dedekindSum q N := by
  rw [dedekindSum, Finset.mul_sum, Int.cast_sum]
  have hz : eigenSignature (0 : ZMod N) = 0 := if_pos rfl
  rw [← Finset.sum_erase _ (a := (0 : ZMod N)) (f := fun i : ZMod N =>
    ((eigenSignature ((q : ZMod N) * i) * eigenSignature i : ℤ) : ℚ)) (by simp [hz])]
  refine Finset.sum_nbij' (fun i => i.val) (fun l => (l : ZMod N)) (fun i hi => ?_)
    (fun l hl => ?_) (fun i _ => by simp) (fun l hl => ?_) fun i _ => ?_
  · rw [Finset.mem_Ico]
    have := (ZMod.val_ne_zero i).2 (Finset.ne_of_mem_erase hi)
    exact ⟨by omega, ZMod.val_lt i⟩
  · rw [Finset.mem_Ico] at hl
    refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩
    have := ZMod.val_natCast_of_lt hl.2
    rw [e, ZMod.val_zero] at this
    omega
  · rw [Finset.mem_Ico] at hl
    exact ZMod.val_natCast_of_lt hl.2
  · have e1 : ((i.val : ℤ) : ZMod N) = i := by simp
    have e2 : ((q * (i.val : ℤ) : ℤ) : ZMod N) = (q : ZMod N) * i := by simp
    rw [Int.cast_mul, ← e2, eigenSignature_intCast]
    rw [show eigenSignature i = eigenSignature (((i.val : ℤ)) : ZMod N) by rw [e1],
      eigenSignature_intCast]
    push_cast
    ring

/-- The signatures on the invariant classes and on all classes, from the weighted signatures. -/
theorem fixedPart_signature_of_weighted [Fact (1 < N)] {ε : ℤ} (q : ℤ)
    (hw : ∀ w : MonoidAlgebra ℚ (Multiplicative (ZMod N)), w.mapDomain (·⁻¹) = w →
      ((Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := (q : ZMod N)))
          (rfl : 2 + 2 = 4)).weighted
        (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N (q : ZMod N)) 2)
          w).signatureOn ⊤ =
      ε * ∑ i, ∑ i', (SignType.sign (characterValue w (i + (q : ZMod N) * i')) : SignType) *
        (eigenSignature i * eigenSignature i')) :
    (((Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := (q : ZMod N)))
        (rfl : 2 + 2 = 4)).signatureOn
      (LinearMap.BilinForm.fixedPart (⊤ : Subgroup (Multiplicative (ZMod N)))
        (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N (q : ZMod N)) 2)) : ℤ) : ℚ) =
      -(4 * ε * (N : ℚ) ^ 2 * dedekindSum q N) ∧
    (Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := (q : ZMod N)))
        (rfl : 2 + 2 = 4)).signatureOn ⊤ = 0 := by
  classical
  set b : ZMod N := (q : ZMod N)
  set hO := isOrientation_chainOrientation (N := N) (b := b)
  have : FiniteDimensional ℚ (singularCohomologyB ℚ (SquareSurface N b) ℚ 2) :=
    Oriented.finiteDimensional_middle hO (by norm_num) (rfl : 2 + 2 = 4)
  have h1 := hw 1 (by simp [MonoidAlgebra.one_def])
  have h2 := hw _ (MonoidAlgebra.mapDomain_inv_subgroupReflection ⊤)
  rw [LinearMap.BilinForm.weighted_one] at h1
  have hzero : (Oriented.selfPairing hO (rfl : 2 + 2 = 4)).signatureOn ⊤ = 0 := by
    rw [h1]
    simp only [characterValue_one, sign_one, SignType.coe_one, one_mul, ← Finset.mul_sum,
      sum_eigenSignature, mul_zero, Finset.sum_const_zero]
  refine ⟨?_, hzero⟩
  rw [LinearMap.BilinForm.signatureOn_weighted_reflection ⊤
    (Oriented.selfPairing_isSymm hO (rfl : 2 + 2 = 4) (by decide))
    fun g x y => Oriented.selfPairing_cohomologyRep hO smul_mapsOrientation rfl g x y, hzero] at h2
  have htop : ∀ t : ZMod N,
      (∀ h ∈ (⊤ : Subgroup (Multiplicative (ZMod N))), t * h.toAdd = 0) ↔ t = 0 := fun t =>
    ⟨fun h => by simpa using h (Multiplicative.ofAdd 1) trivial,
      fun h _ _ => by rw [h, zero_mul]⟩
  simp only [characterValue_subgroupReflection, htop, apply_ite SignType.sign,
    sign_one, Left.sign_neg, SignType.coe_one, apply_ite (fun s : SignType => (s : ℤ)),
    SignType.coe_neg, ite_mul, neg_one_mul, one_mul] at h2
  have hsplit : ∀ i i' : ZMod N, (if i + b * i' = 0 then
      -(eigenSignature i * eigenSignature i') else eigenSignature i * eigenSignature i') =
      eigenSignature i * eigenSignature i' -
        2 * if i + b * i' = 0 then eigenSignature i * eigenSignature i' else 0 := fun i i' => by
    split_ifs <;> ring
  simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  rw [← Finset.sum_mul, sum_eigenSignature, zero_mul, zero_sub, Finset.sum_comm] at h2
  simp only [add_eq_zero_iff_eq_neg, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    eigenSignature_neg, neg_mul, Finset.sum_neg_distrib] at h2
  have hkey := congrArg (Int.cast (R := ℚ)) h2
  have hsum := sum_eigenSignature_mul_eq (N := N) q
  simp only [b] at hkey ⊢
  push_cast at hkey hsum ⊢
  linear_combination (-1 / 2 : ℚ) * hkey - (ε : ℚ) * hsum

/-- **The signatures on the invariant classes and on all classes.** -/
theorem exists_sign_forall_fixedPart [Fact (1 < N)] :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ q : ℤ,
      (((Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := (q : ZMod N)))
          (rfl : 2 + 2 = 4)).signatureOn
        (LinearMap.BilinForm.fixedPart (⊤ : Subgroup (Multiplicative (ZMod N)))
          (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N (q : ZMod N)) 2)) : ℤ) : ℚ) =
        -(4 * ε * (N : ℚ) ^ 2 * dedekindSum q N) ∧
      (Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := (q : ZMod N)))
          (rfl : 2 + 2 = 4)).signatureOn ⊤ = 0 := by
  obtain ⟨ε, hε, hw⟩ := exists_sign_forall_signatureOn_weighted (N := N)
  exact ⟨ε, hε, fun q => fixedPart_signature_of_weighted q (hw _)⟩

end FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface
