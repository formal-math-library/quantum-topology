/-
Products of the crossings along permutations, and Casimir sums over parabolic subgroups.
-/
import Canon.Lemmas.LMOV.Congruence.Basic

/-!
# Crossings along permutations

* `LMOV.Congruence.permCross_mul`: the crossings multiply when the inversions add.
* `LMOV.Congruence.sum_permCross_commute`: a Casimir sum over the permutations that preserve a
  colouring moves a crossing between two points of one colour from the outside to the inside.
* `LMOV.Congruence.permCross_mul_colourStab`: a permutation that preserves a colouring with
  intervals as fibres and a shortest representative of its coset have a reduced product.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep Garside.Perm Finset

variable {R : Type*} [CommRing R] (s : Rˣ) {m : ℕ}

/-- The crossings along permutations multiply when the numbers of inversions add. -/
theorem permCross_mul {u v : Equiv.Perm (Fin (m + 1))}
    (h : invCount (u * v) = invCount u + invCount v) :
    permCross s (u * v) = permCross s u * permCross s v := by
  rw [permCross, permCross, permCross, smul_mul_smul_comm, h, pow_add, Units.val_mul]
  congr 1
  exact permBraid_mul (braidRel_genT _) h

@[simp] theorem permCross_one : permCross s (1 : Equiv.Perm (Fin (m + 1))) = 1 := by
  rw [permCross, invCount_one, pow_zero, Units.val_one, one_smul, permT,
    permBraid_one (braidRel_genT _)]

/-- A crossing is the crossing along its transposition. -/
theorem crossUnit_val (i : Fin m) :
    ((crossUnit s (m + 1) i : (Hk s (m + 1))ˣ) : Hk s (m + 1)) = permCross s (adjSwap i) := by
  rw [permCross, invCount_adjSwap, pow_one, permT, permBraid_adjSwap (braidRel_genT _)]
  rfl

/-- The skein relation of a crossing. -/
theorem permCross_adjSwap_mul_self (i : Fin m) :
    permCross s (adjSwap i) * permCross s (adjSwap i) =
      1 + skeinZ s • permCross s (adjSwap i) := by
  rw [permCross, invCount_adjSwap, pow_one, permT, permBraid_adjSwap (braidRel_genT _),
    smul_mul_smul_comm, genT_mul_self, smul_add, smul_smul, smul_smul, smul_smul, skeinZ]
  have e : ((s⁻¹ : Rˣ) : R) * ((s⁻¹ : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_one]
    exact congrArg Units.val (by group)
  have e' : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := Units.mul_inv s
  rw [mul_sub, e, one_smul]
  refine (add_comm _ _).trans ?_
  congr 2
  linear_combination (-1 : R) * e'

theorem permCross_adjSwap_mul_of_lt {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v⁻¹ i.castSucc < v⁻¹ i.succ) :
    permCross s (adjSwap i) * permCross s v = permCross s (adjSwap i * v) :=
  (permCross_mul s (by rw [invCount_adjSwap_mul_of_lt h, invCount_adjSwap, add_comm])).symm

theorem permCross_adjSwap_mul_of_gt {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v⁻¹ i.succ < v⁻¹ i.castSucc) :
    permCross s (adjSwap i) * permCross s v =
      permCross s (adjSwap i * v) + skeinZ s • permCross s v := by
  have h' : (adjSwap i * v)⁻¹ i.castSucc < (adjSwap i * v)⁻¹ i.succ := by
    simpa [mul_inv_rev] using h
  have e := permCross_adjSwap_mul_of_lt s h'
  rw [adjSwap_mul_cancel_left] at e
  rw [← e, ← mul_assoc, permCross_adjSwap_mul_self, add_mul, one_mul, smul_mul_assoc]

theorem permCross_mul_adjSwap_of_lt {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v i.castSucc < v i.succ) :
    permCross s v * permCross s (adjSwap i) = permCross s (v * adjSwap i) :=
  (permCross_mul s (by rw [invCount_mul_adjSwap_of_lt h, invCount_adjSwap])).symm

theorem permCross_mul_adjSwap_of_gt {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v i.succ < v i.castSucc) :
    permCross s v * permCross s (adjSwap i) =
      permCross s (v * adjSwap i) + skeinZ s • permCross s v := by
  have h' : (v * adjSwap i) i.castSucc < (v * adjSwap i) i.succ := by simpa using h
  have e := permCross_mul_adjSwap_of_lt s h'
  rw [mul_assoc, adjSwap_mul_self, mul_one] at e
  rw [← e, mul_assoc, permCross_adjSwap_mul_self, mul_add, mul_one, mul_smul_comm]

/-- **Casimir sums.**  Over the permutations that preserve a colouring, a crossing between two
points of one colour moves from the outside to the inside. -/
theorem sum_permCross_commute {ι M : Type*} [DecidableEq ι] [AddCommGroup M] [Module R M]
    (F : Hk s (m + 1) →ₗ[R] Hk s (m + 1) →ₗ[R] M) (f : Fin (m + 1) → ι) {i : Fin m}
    (hi : f i.castSucc = f i.succ) :
    ∑ x ∈ colourStab f, F (permCross s (adjSwap i) * permCross s x) (permCross s x⁻¹) =
      ∑ x ∈ colourStab f, F (permCross s x) (permCross s x⁻¹ * permCross s (adjSwap i)) := by
  classical
  rw [← sub_eq_zero, ← sum_sub_distrib]
  refine sum_involution (fun x _ => adjSwap i * x) (fun x _ => ?_) (fun x _ _ hfix => ?_)
    (fun x hx => mul_mem_colourStab (adjSwap_mem_colourStab hi) hx)
    fun x _ => adjSwap_mul_cancel_left i x
  · have key : ∀ y : Equiv.Perm (Fin (m + 1)), y⁻¹ i.castSucc < y⁻¹ i.succ →
        F (permCross s (adjSwap i) * permCross s y) (permCross s y⁻¹) -
            F (permCross s y) (permCross s y⁻¹ * permCross s (adjSwap i)) +
          (F (permCross s (adjSwap i) * permCross s (adjSwap i * y))
              (permCross s (adjSwap i * y)⁻¹) -
            F (permCross s (adjSwap i * y))
              (permCross s (adjSwap i * y)⁻¹ * permCross s (adjSwap i))) = 0 := by
      intro y h
      have h₁ : (adjSwap i * y)⁻¹ i.succ < (adjSwap i * y)⁻¹ i.castSucc := by
        simpa [mul_inv_rev] using h
      rw [permCross_adjSwap_mul_of_lt s h, permCross_adjSwap_mul_of_gt s h₁,
        adjSwap_mul_cancel_left, permCross_mul_adjSwap_of_lt s h,
        permCross_mul_adjSwap_of_gt s (v := (adjSwap i * y)⁻¹) h₁, mul_inv_rev, adjSwap_inv,
        mul_assoc, adjSwap_mul_self, mul_one]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
      abel
    rcases lt_trichotomy (x⁻¹ i.castSucc) (x⁻¹ i.succ) with h | h | h
    · exact key x h
    · simp [Fin.ext_iff] at h
    · have h' : (adjSwap i * x)⁻¹ i.castSucc < (adjSwap i * x)⁻¹ i.succ := by
        simpa [mul_inv_rev] using h
      have e := key _ h'
      rw [adjSwap_mul_cancel_left] at e
      rw [add_comm]
      exact e
  · have e : adjSwap i = 1 := mul_eq_right.1 hfix
    have := congrArg invCount e
    simp [invCount_adjSwap] at this

/-- A colouring has intervals as fibres. -/
def HasIntervalFibres {ι : Type*} (f : Fin (m + 1) → ι) : Prop :=
  ∀ ⦃a b c : Fin (m + 1)⦄, a ≤ b → b ≤ c → f a = f c → f b = f a

/-- A permutation other than `1` that preserves a colouring with intervals as fibres has a
descent inside a fibre. -/
theorem exists_descent_colourStab {ι : Type*} [DecidableEq ι] {f : Fin (m + 1) → ι}
    (hf : HasIntervalFibres f) {x : Equiv.Perm (Fin (m + 1))} (hx : x ∈ colourStab f)
    (h1 : x ≠ 1) : ∃ i : Fin m, x i.succ < x i.castSucc ∧ f i.castSucc = f i.succ := by
  obtain ⟨i, hi⟩ := exists_descent_of_ne_one h1
  refine ⟨i, hi, ?_⟩
  have ea := mem_colourStab.1 hx i.castSucc
  have eb := mem_colourStab.1 hx i.succ
  rcases le_or_gt (x i.succ) i.castSucc with h | h
  · exact (hf h Fin.castSucc_lt_succ.le eb).trans eb
  · have hb : i.succ ≤ x i.castSucc := (Fin.castSucc_lt_iff_succ_le.1 (h.trans hi))
    exact ((hf Fin.castSucc_lt_succ.le hb ea.symm)).symm

/-- A permutation `x` that preserves a colouring with intervals as fibres times a permutation
whose inverse increases on every fibre: the crossings multiply. -/
theorem permCross_mul_colourStab {ι : Type*} [DecidableEq ι] {f : Fin (m + 1) → ι}
    (hf : HasIntervalFibres f) {v : Equiv.Perm (Fin (m + 1))}
    (hv : ∀ a b, f a = f b → a < b → v⁻¹ a < v⁻¹ b) {x : Equiv.Perm (Fin (m + 1))}
    (hx : x ∈ colourStab f) : permCross s x * permCross s v = permCross s (x * v) := by
  induction hn : invCount x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases h1 : x = 1
    · rw [h1, permCross_one, one_mul, one_mul]
    have h1' : x⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.1 h)
    obtain ⟨i, hi, hfi⟩ := exists_descent_colourStab hf (inv_mem_colourStab hx) h1'
    have hy : adjSwap i * x ∈ colourStab f :=
      mul_mem_colourStab (adjSwap_mem_colourStab hfi) hx
    have hlt := invCount_adjSwap_mul_of_gt hi
    have hy' : (adjSwap i * x)⁻¹ i.castSucc < (adjSwap i * x)⁻¹ i.succ := by
      simpa [mul_inv_rev] using hi
    have hyv : (adjSwap i * x * v)⁻¹ i.castSucc < (adjSwap i * x * v)⁻¹ i.succ := by
      have hc : ∀ a, f ((adjSwap i * x)⁻¹ a) = f a :=
        mem_colourStab.1 (inv_mem_colourStab hy)
      simp only [mul_inv_rev (adjSwap i * x) v, Equiv.Perm.mul_apply]
      exact hv _ _ (by rw [hc, hc, hfi]) hy'
    have e₁ := permCross_adjSwap_mul_of_lt s hy'
    rw [adjSwap_mul_cancel_left] at e₁
    rw [← e₁, mul_assoc, ih _ (by omega) hy rfl, permCross_adjSwap_mul_of_lt s hyv,
      mul_assoc, adjSwap_mul_cancel_left]

end LMOV.Congruence

end
