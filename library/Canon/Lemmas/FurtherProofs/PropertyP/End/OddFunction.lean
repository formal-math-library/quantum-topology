/-
Odd trigonometric polynomials as functions on the unit quaternions, and commutators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.UnitaryMatrix
import Canon.Lemmas.Gauge.TorusSU2
import Canon.Lemmas.SU2Rep.Invariant

/-!
# Odd functions on the unit quaternions

The odd trigonometric polynomial `g = Σ c_k sin (k α)` gives the function `h ↦ Σ c_k im (h ^ k)`
on the unit quaternions, the gradient of a function of the conjugacy class: on `e^{iα}` its value
is `g α i`.  If the commutator of two elements that commute with `m` is minus the exponential of
its value at `m` times `l`, then `m` is `1` or `-1` or `(m, l)` lies on the graph of `π - g` in the
pillowcase.

## Main definitions and results

* `FurtherProofs.PropertyP.oddValue`: the function.
* `FurtherProofs.PropertyP.exists_conj_eq_of_commutator`: commutators.
-/

open Matrix Gauge
open scoped Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed.Casson

/-- The value at a quaternion of the odd function with the coefficients `c`. -/
def oddValue (c : ℕ →₀ ℝ) (h : ℍ[ℝ]) : ℍ[ℝ] :=
  c.sum fun k a => a • (h ^ k).im

variable {c : ℕ →₀ ℝ}

/-- The values are imaginary. -/
theorem re_oddValue (h : ℍ[ℝ]) : (oddValue c h).re = 0 := by
  have e : ∀ s : Finset ℕ, ∀ f : ℕ → ℍ[ℝ], (∀ k, (f k).re = 0) → (∑ k ∈ s, f k).re = 0 :=
    fun s f hf => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Quaternion.re_add, hf, ih, add_zero]
  exact e _ _ fun k => by simp

/-- The values at `1` and `-1` are zero. -/
theorem oddValue_eq_zero {z : ℍ[ℝ]} (hz : z = 1 ∨ z = -1) : oddValue c z = 0 := by
  have h : ∀ k : ℕ, ((-1 : ℍ[ℝ]) ^ k).im = 0 := fun k => by
    rcases neg_one_pow_eq_or ℍ[ℝ] k with h | h <;> simp [h]
  rcases hz with rfl | rfl <;> simp [oddValue, h]

/-- The function is equivariant under conjugation. -/
theorem oddValue_conj (u : unitary ℍ[ℝ]) (h : ℍ[ℝ]) :
    oddValue c (u * h * star (u : ℍ[ℝ])) = u * oddValue c h * star (u : ℍ[ℝ]) := by
  have him : ∀ x : ℍ[ℝ], x.im = InstantonFloer.Closed.imPart x := fun x => by
    ext <;> simp [InstantonFloer.Closed.imPart] <;> ring
  have hpow : ∀ k : ℕ, (u * h * star (u : ℍ[ℝ])) ^ k = u * h ^ k * star (u : ℍ[ℝ]) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, mul_assoc _ (star _) _, mul_assoc (u : ℍ[ℝ]) h,
        ← mul_assoc (star _) (u : ℍ[ℝ]), (Unitary.mem_iff.1 u.2).1, one_mul]
      simp only [mul_assoc]
  simp only [oddValue, Finsupp.sum, hpow, him, InstantonFloer.Closed.imPart_conj, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- The value on the circle. -/
theorem oddValue_coeComplex (α : ℝ) :
    oddValue c ((Complex.exp (α * Complex.I) : ℂ) : ℍ[ℝ]) =
      (((c.sum fun k a => a * Real.sin (k * α) : ℝ) * Complex.I : ℂ) : ℍ[ℝ]) := by
  have hpow : ∀ k : ℕ, ((Complex.exp (α * Complex.I) : ℂ) : ℍ[ℝ]) ^ k =
      ((Complex.exp ((k * α : ℝ) * Complex.I) : ℂ) : ℍ[ℝ]) := fun k => by
    rw [← Quaternion.coe_ofComplex, ← map_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have him : ∀ β : ℝ, ((Complex.exp (β * Complex.I) : ℂ) : ℍ[ℝ]).im =
      Real.sin β • ((Complex.I : ℂ) : ℍ[ℝ]) := fun β => by
    ext <;> simp [Complex.exp_ofReal_mul_I_im]
  have hsmul : ∀ r : ℝ, r • ((Complex.I : ℂ) : ℍ[ℝ]) = ((r * Complex.I : ℂ) : ℍ[ℝ]) := fun r => by
    ext <;> simp
  simp only [oddValue, Finsupp.sum, hpow, him, smul_smul, ← Finset.sum_smul]
  exact hsmul _

/-- **Commutators.**  Let `a` and `b` commute with the unit quaternion `m`, and let their
commutator be `-exp (-W m) l` for the odd function `W`.  Then `m` is `1` or `-1`, or `(m, l)` is
conjugate to a point of the graph of `π + g`. -/
theorem exists_conj_eq_of_commutator {m a b l : unitary ℍ[ℝ]} (ha : Commute m a)
    (hb : Commute m b)
    (h : ((a * b * a⁻¹ * b⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      -(NormedSpace.exp (-oddValue c m) * (l : ℍ[ℝ]))) :
    (m : ℍ[ℝ]) = 1 ∨ (m : ℍ[ℝ]) = -1 ∨ ∃ (u : specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
      u * unitaryMatrix m * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * unitaryMatrix l * u⁻¹ =
          torusSU2 (Circle.exp (Real.pi + c.sum fun k a => a * Real.sin (k * α))) := by
  by_cases h1 : (m : ℍ[ℝ]) = 1
  · exact Or.inl h1
  by_cases h2 : (m : ℍ[ℝ]) = -1
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  have hab : a * b = b * a := unitaryMatrix_injective (by
    rw [map_mul, map_mul]
    refine SU2Rep.su2_commute_of_commute_noncentral (g := unitaryMatrix m) (fun h => h1 ?_)
      (fun h => h2 ?_) (by rw [← map_mul, ha.eq, map_mul]) (by rw [← map_mul, hb.eq, map_mul])
    · exact Quaternion.toMatrix_injective (by rw [map_one]; exact h)
    · exact Quaternion.toMatrix_injective (by rw [map_neg, map_one]; exact h))
  let +nondep : NormedAlgebra ℚ ℍ[ℝ] := .restrictScalars ℚ ℝ ℍ[ℝ]
  have hexp : NormedSpace.exp (oddValue c m) * NormedSpace.exp (-oddValue c m) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hl : (l : ℍ[ℝ]) = -NormedSpace.exp (oddValue c m) := by
    rw [hab, mul_assoc b a, mul_inv_cancel, mul_one, mul_inv_cancel, OneMemClass.coe_one] at h
    calc (l : ℍ[ℝ]) = NormedSpace.exp (oddValue c m) * (NormedSpace.exp (-oddValue c m) * l) := by
          rw [← mul_assoc, hexp, one_mul]
      _ = _ := by rw [← neg_eq_iff_eq_neg.2 h]; simp
  have hcirc : ∀ z : Circle, ((torusSU2 z : specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toMatrix ((z : ℂ) : ℍ[ℝ]) := fun z => by
    rw [coe_torusSU2, Quaternion.toMatrix_apply, Circle.coe_inv_eq_conj]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  obtain ⟨k, hk⟩ := SU2Rep.exists_conj_eq_su2Diag (unitaryMatrix m)
  obtain ⟨v, rfl⟩ := unitaryMatrix_surjective k
  set z := SU2Rep.upperEigenvalue (unitaryMatrix m)
  have hz : ((Circle.exp (Complex.arg z) : Circle) : ℂ) = z := by
    have h3 := Complex.norm_mul_exp_arg_mul_I z
    rwa [Complex.norm_def, SU2Rep.normSq_upperEigenvalue, Real.sqrt_one, Complex.ofReal_one,
      one_mul] at h3
  have hkα : unitaryMatrix v * unitaryMatrix m * (unitaryMatrix v)⁻¹ =
      torusSU2 (Circle.exp (Complex.arg z)) := hk.trans (Subtype.ext (by
    rw [coe_torusSU2, Circle.coe_inv_eq_conj, hz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Diag, SU2Rep.su2Mk, z]))
  have hconj : ∀ x : unitary ℍ[ℝ], unitaryMatrix v * unitaryMatrix x * (unitaryMatrix v)⁻¹ =
      unitaryMatrix (v * x * v⁻¹) := fun x => by rw [map_mul, map_mul, map_inv]
  have hvm : (v * m * star (v : ℍ[ℝ]) : ℍ[ℝ]) =
      ((Complex.exp (Complex.arg z * Complex.I) : ℂ) : ℍ[ℝ]) := by
    refine Quaternion.toMatrix_injective ?_
    rw [← Circle.coe_exp, ← hcirc, ← hkα, hconj]
    rfl
  have hv : (star (v : ℍ[ℝ])) = (v : ℍ[ℝ])⁻¹ := eq_inv_of_mul_eq_one_left (Unitary.mem_iff.1 v.2).1
  refine ⟨unitaryMatrix v, Complex.arg z, hkα, Subtype.ext ?_⟩
  rw [hcirc, hconj, coe_unitaryMatrix]
  refine congrArg _ ?_
  show (v : ℍ[ℝ]) * l * star (v : ℍ[ℝ]) = _
  have hv0 : (v : ℍ[ℝ]) ≠ 0 := fun h0 => by
    have := (Unitary.mem_iff.1 v.2).1
    simp [h0] at this
  rw [hl, mul_neg, neg_mul, hv, ← NormedSpace.exp_conj _ _ hv0, ← hv, ← oddValue_conj, hvm,
    oddValue_coeComplex, ← Quaternion.coe_ofComplex, ← NormedSpace.map_exp Quaternion.ofComplex
      (LinearMap.continuous_of_finiteDimensional Quaternion.ofComplex.toLinearMap), ← map_neg,
    Circle.coe_exp]
  refine congrArg _ ?_
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul, Complex.exp_eq_exp_ℂ]

end FurtherProofs.PropertyP

end
