/-
The state integral of an ideal triangulation satisfies the q-difference equations of its gluing
equations.
-/
import Canon.Lemmas.FurtherTheorems.NeumannZagierIntegral.Symmetry
import Canon.Lemmas.FurtherTheorems.StateIntegral.Recurrence

/-!
# The q-difference equations of the state integral of any ideal triangulation

The q-difference equations of a state integral are given in two ways: by an explicit formula for
each integral combination of the gluing equations, and as all the linear equations that the integral
satisfies.  For every Neumann–Zagier datum the state integral satisfies the explicit equations, in
both of its integer parameters.  So they are among all its equations.

## Main results

* `FurtherTheorems.NeumannZagierIntegral.exists_solvesAt`: the equations in the parameters `l`.
* `FurtherTheorems.NeumannZagierIntegral.exists_solvesAt_inv`: the equations in the parameters `-m`.
* `FurtherTheorems.NeumannZagierIntegral.solutions_le`: the explicit equations are among all equations.
-/

noncomputable section

open Complex Function.Periodic FurtherTheorems.StateIntegral

open scoped Matrix Real

namespace FurtherTheorems.NeumannZagierIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι}

/-- **The state integral satisfies the q-difference equations of the gluing equations** in its
parameters `l` at `exp (2 π i b²)`, wherever it converges for all parameters near those in the
equation. -/
theorem exists_solvesAt (hB : D.B.det ≠ 0) (u : ι → ℤ) : ∃ N : ℕ,
    ∀ {b : ℂ} {l m : ι → ℤ} {y : (ι → ℤ) → ℂ},
      (∀ s : ι → ℤ, (∀ j, |s j| ≤ N) → HasStateIntegral D b (l + s) m (y (l + s))) →
        SolvesAt D (exp (2 * π * I * b ^ 2)) u l y := by
  refine (StateIntegral.exists_solvesAt hB u).imp fun N hN b l m y h => ?_
  have hb : b ≠ 0 := fun h0 => by simpa [h0] using (h 0 fun j => by simp).1
  refine (solvesAt_smul_iff (inv_ne_zero (prefactor_ne_zero hb hB))).1 (hN (m := m) fun s hs => ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact hasStateIntegral_iff.1 (h s hs)

/-- **The equations in the other parameters**: as a function of `-m` the state integral satisfies
the same equations at `exp (2 π i / b²)`. -/
theorem exists_solvesAt_inv (hB : D.B.det ≠ 0) (u : ι → ℤ) : ∃ N : ℕ,
    ∀ {b : ℂ} {l m : ι → ℤ} {y : (ι → ℤ) → ℂ},
      (∀ s : ι → ℤ, (∀ j, |s j| ≤ N) → HasStateIntegral D b l (-(m + s)) (y (m + s))) →
        SolvesAt D (exp (2 * π * I / b ^ 2)) u m y := by
  refine (exists_solvesAt hB u).imp fun N hN b l m y h => ?_
  have hb : b ≠ 0 := fun h0 => by simpa [h0] using (h 0 fun j => by simp).1
  have h1 := hN (b := b⁻¹) (l := m) (m := -l) (y := b ^ 6 • y) fun s hs => by
    have := (h s hs).inv
    rwa [neg_neg] at this
  rwa [inv_pow, ← div_eq_mul_inv, solvesAt_smul_iff (pow_ne_zero 6 hb)] at h1

variable {K : Type*} [Field K] [Algebra ℂ K] {q : K}

/-- The solutions satisfy each linear equation that the state integral satisfies. -/
theorem sum_eq_zero_of_mem_solutions {y : (ι → ℤ) → K} (hy : y ∈ solutions D q) {ρ : Type*}
    (R : Finset ρ) {c : ρ → ℂ} {k : ρ → ℤ} {e s : ρ → ι → ℤ}
    (h : ∀ (b : ℂ) (l m : ι → ℤ) (z : (ι → ℤ) → ℂ),
      (∀ i ∈ R, HasStateIntegral D b (l + s i) m (z (l + s i))) →
        ∑ i ∈ R, c i * exp (2 * π * I * b ^ 2) ^ (k i + e i ⬝ᵥ l) * z (l + s i) = 0) (l : ι → ℤ) :
    ∑ i ∈ R, algebraMap ℂ K (c i) * q ^ (k i + e i ⬝ᵥ l) * y (l + s i) = 0 := by
  classical
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp R.equivFin.symm]
  refine hy R.card (fun i => c (R.equivFin.symm i)) (fun i => k (R.equivFin.symm i))
    (fun i => e (R.equivFin.symm i)) (fun i => s (R.equivFin.symm i)) (fun τ b l m v hb hv => ?_) l
  -- the values as a function of the parameters
  let z : (ι → ℤ) → ℂ := fun l => if h : ∃ v, HasStateIntegral D b l m v then h.choose else 0
  have hz {l : ι → ℤ} {v : ℂ} (hv : HasStateIntegral D b l m v) : z l = v := by
    have h : ∃ v, HasStateIntegral D b l m v := ⟨v, hv⟩
    obtain ⟨θ, hθ⟩ := hv.2.2.1
    simp only [z, dif_pos h]
    exact (h.choose_spec.2.2.2 θ hθ).symm.trans (hv.2.2.2 θ hθ)
  have h1 := h b l m z fun i hi => by
    have := hv (R.equivFin ⟨i, hi⟩)
    rw [Equiv.symm_apply_apply] at this
    rwa [hz this]
  rw [← Finset.sum_coe_sort, ← Equiv.sum_comp R.equivFin.symm] at h1
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
  rw [hz (hv i), qParam, ← hb, pow_two]
  simp

/-- An equation of the gluing equations as one sum, with further terms that are zero. -/
private theorem sum_disjSum_eq {K : Type*} [Field K] [Algebra ℂ K] {q : K} (hq : q ≠ 0)
    (y : (ι → ℤ) → K) (l α β : ι → ℤ) (n ε : ℤ) (S : Finset (ι → ℤ)) :
    let ρ := Finset (Σ _ : ι, ℕ) ⊕ Finset (Σ _ : ι, ℕ) ⊕ (ι → ℤ)
    let c : ρ → ℂ := Sum.elim (fun T => (-1) ^ T.card)
      (Sum.elim (fun T => -((-1) ^ n * (-1) ^ T.card)) 0)
    let k : ρ → ℤ := Sum.elim (fun T => -(∑ t ∈ T, t.2 : ℕ))
      (Sum.elim (fun T => ε - (∑ t ∈ T, t.2 : ℕ)) 0)
    let e : ρ → ι → ℤ := Sum.elim 0 (Sum.elim (fun _ => β) 0)
    let s : ρ → ι → ℤ := Sum.elim totalShift (Sum.elim (fun T => α + totalShift T) id)
    ∑ i ∈ (factorSet β).powerset.disjSum ((factorSet (-β)).powerset.disjSum S),
      algebraMap ℂ K (c i) * q ^ (k i + e i ⬝ᵥ l) * y (l + s i) =
        shiftOperator (shiftFactors q β) y l -
          (-1) ^ n * q ^ (ε + l ⬝ᵥ β) * shiftOperator (shiftFactors q (-β)) y (l + α) := by
  intro ρ c k e s
  rw [Finset.sum_disjSum, Finset.sum_disjSum, shiftOperator_shiftFactors,
    shiftOperator_shiftFactors, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    Finset.sum_eq_zero (s := S) fun i _ => by simp [c], add_zero]
  refine congrArg₂ _ (Finset.sum_congr rfl fun T _ => ?_) (Finset.sum_congr rfl fun T _ => ?_)
  · simp only [c, k, e, s, Sum.elim_inl, map_pow, map_neg, map_one, Pi.zero_apply, zero_dotProduct,
      add_zero, zpow_neg, zpow_natCast]
  · simp only [c, k, e, s, Sum.elim_inr, Sum.elim_inl, map_neg, map_mul, map_zpow₀, map_pow,
      map_one, ← add_assoc]
    rw [sub_add_eq_add_sub, zpow_sub₀ hq, zpow_natCast, dotProduct_comm]
    ring

/-- **The explicit q-difference equations are among all linear equations of the state integral**:
whatever satisfies all of these satisfies the equations of the gluing equations. -/
theorem solutions_le (hq : q ≠ 0) : solutions D q ≤ StateIntegral.solutions D q := by
  intro y hy
  rcases eq_or_ne D.B.det 0 with hB | hB
  · suffices h : y = 0 from h ▸ zero_mem _
    funext l
    simpa using sum_eq_zero_of_mem_solutions hy (Finset.univ : Finset Unit) (c := 1) (k := 0)
      (e := 0) (s := 0) (fun b l m z h => ((h () (Finset.mem_univ _)).2.1 hB).elim) l
  refine mem_solutions_iff_solvesAt.2 fun u l => ?_
  obtain ⟨N, hN⟩ := exists_solvesAt hB u
  refine sub_eq_zero.1 ((sum_disjSum_eq hq y l _ _ _ _
    (Fintype.piFinset fun _ : ι => Finset.Icc (-N : ℤ) N)).symm.trans
      (sum_eq_zero_of_mem_solutions hy _ (fun b l m z h => ?_) l))
  refine (sum_disjSum_eq (exp_ne_zero _) z l _ _ _ _ _).trans (sub_eq_zero.2 ?_)
  exact hN (m := m) fun s hs => h (.inr (.inr s)) (by simpa [abs_le] using hs)

end FurtherTheorems.NeumannZagierIntegral

end
