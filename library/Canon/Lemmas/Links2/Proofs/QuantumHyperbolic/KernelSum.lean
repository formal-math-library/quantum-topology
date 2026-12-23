import Canon.Lemmas.Links2.Proofs.QuantumHyperbolic.Dilogarithm
import Canon.Lemmas.Links2.Proofs.SpineCalculus.ListedComplex
import Canon.Published2.ChargedStateSum
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.ChargeInvariance

/-!
# The sum of the kernels and the state sum of a charged triangulation

An entry of the symmetrised quantum dilogarithm is a scalar times a kernel that depends on the
charges modulo `N` only.  The proofs sum the products of the kernels of the tetrahedra over all
states.  This sum, times the scalars of the tetrahedra, is the official state sum
`Published2.ChargedStateSum.stateSum` of the triangulation by charged tetrahedra.

The proofs allow any complex numbers in the place of the roots.  They are the roots of charged
tetrahedra exactly when none is zero and the `N`-th powers of the three at each tetrahedron have sum
zero and are equal only for equal roots; all charges modulo `N` occur.

## Main statements

* `Published2.Links.QuantumHyperbolic.stateSum_eq_kernelSum`: the state sum of charged tetrahedra.
* `Published2.Links.QuantumHyperbolic.exists_kernelSum_eq_iff`: the sums of the proofs.
-/

open SpineCalculus QuantumHyperbolic

namespace Published2.Links.QuantumHyperbolic

variable {K : TetComplex} {ℓ : K.Tet → Equiv.Perm (Fin 4)} {N : ℕ} [NeZero N]

/-- **The state sum of a charged triangulation is the sum of the kernels times the scalars.** The
triangulation is that of a complex `K` of the proofs with the listing `ℓ` of the vertices: the
branching of every charged tetrahedron is the order of the listing, and its orientation is the sign
of the listing. -/
theorem stateSum_eq_kernelSum (I : Prop) (D : K.Tet → ChargedTetrahedron)
    (r : ∀ t, (D t).Roots N) (hrank : ∀ t, (D t).rank = 1)
    (hsign : ∀ t, (D t).orientation = Equiv.Perm.sign (ℓ t)) :
    ChargedStateSum.stateSum (ListedComplex.glued K ℓ I) N D r =
      (∏ t, Dilogarithm.chargeScalar N (r t).root ((D t).edgeCharge 0) ((D t).edgeCharge 1)) *
        K.kernelSum ℓ N (fun t => (r t).root) fun t i => (D t).edgeCharge i := by
  rw [ChargedStateSum.stateSum, TetComplex.kernelSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hindex : (D t).index = Equiv.Perm.sign (ℓ t) := by
    rw [ChargedTetrahedron.index, hrank, hsign, Equiv.Perm.sign_one, mul_one]
  rw [← dilogEntry_eq_symDilog, Dilogarithm.dilogEntry, hrank]
  simp only [hindex]
  rfl

/-- **The sums of the kernels are official state sums up to the scalars**, which are not zero. The
numbers `q` at the tetrahedra of a complex `K` of the proofs and any charges `c` modulo `N` are the
roots and the charges of charged tetrahedra, with the order of the listing `ℓ` as branching, exactly
when no number is zero and the `N`-th powers of the three at each tetrahedron have sum zero and are
equal only for equal numbers. -/
theorem exists_kernelSum_eq_iff (q : K.Tet → Fin 3 → ℂ) (c : K.Tet → Fin 3 → ZMod N) :
    (∃ (D : K.Tet → ChargedTetrahedron) (r : ∀ t, (D t).Roots N),
      (∀ t, (D t).rank = 1 ∧ (D t).orientation = Equiv.Perm.sign (ℓ t) ∧ (r t).root = q t ∧
        ((D t).edgeCharge 0 : ZMod N) = c t 0 ∧ ((D t).edgeCharge 1 : ZMod N) = c t 1) ∧
      K.kernelSum ℓ N q c =
        (∏ t, Dilogarithm.chargeScalar N (q t) ((D t).edgeCharge 0) ((D t).edgeCharge 1))⁻¹ *
          ChargedStateSum.stateSum (ListedComplex.glued K ℓ False) N D r) ↔
      ∀ t, (∀ i, q t i ≠ 0) ∧ q t 0 ^ N + q t 1 ^ N + q t 2 ^ N = 0 ∧
        ∀ i j, q t i ^ N = q t j ^ N → q t i = q t j := by
  refine ⟨fun ⟨D, r, h, _⟩ t => ?_, fun h => ?_⟩
  · rw [← (h t).2.2.1]
    have hp (i : Fin 3) : (r t).root i ^ N = (r t).numerator i := (r t).determination_pow _
    simp only [hp]
    exact ⟨fun i => one_mul ((r t).root i) ▸ (r t).turn_ne_zero 1 i, (r t).numerator_sum,
      fun i j => congrArg (r t).determination⟩
  choose lift hlift using ZMod.intCast_surjective (n := N)
  let D (t : K.Tet) : ChargedTetrahedron := tetrahedronOf (Equiv.Perm.sign (ℓ t)) (q t) (h t).1
    (h t).2.1 (lift (c t 0)) (lift (c t 1))
  choose f hf hr using fun t => Supplements.exists_determination (q t) (h t).2.2
  let r (t : K.Tet) : (D t).Roots N := ⟨fun i => q t i ^ N, (h t).2.1, fun _ => rfl, f t, hf t⟩
  have hr (t : K.Tet) : (r t).root = q t := funext (hr t)
  have h0 (t : K.Tet) : ((D t).edgeCharge 0 : ZMod N) = c t 0 := by
    rw [← hlift (c t 0)]
    refine congrArg Int.cast ?_
    change chargeOf (lift (c t 0)) (lift (c t 1)) ⟨{0, 1}, by simp⟩ = _
    rw [chargeOf, if_pos (by decide)]
  have h1 (t : K.Tet) : ((D t).edgeCharge 1 : ZMod N) = c t 1 := by
    rw [← hlift (c t 1)]
    refine congrArg Int.cast ?_
    change chargeOf (lift (c t 0)) (lift (c t 1)) ⟨{1, 2}, by simp⟩ = _
    rw [chargeOf, if_neg (by decide), if_pos (by decide)]
  refine ⟨D, r, fun t => ⟨rfl, rfl, hr t, h0 t, h1 t⟩, ?_⟩
  rw [stateSum_eq_kernelSum False D r (fun _ => rfl) fun _ => rfl]
  simp only [hr]
  rw [inv_mul_cancel_left₀]
  · simp only [TetComplex.kernelSum, h0, h1]
  · refine Finset.prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ (mul_ne_zero ?_ ?_) <;>
      exact zpow_ne_zero _ (div_ne_zero (neg_ne_zero.2 ((h t).1 _)) ((h t).1 _))

end Published2.Links.QuantumHyperbolic
