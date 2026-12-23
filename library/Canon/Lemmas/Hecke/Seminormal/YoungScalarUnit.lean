/-
The scalar of a Young quasi-idempotent is a unit.
-/
import Canon.Lemmas.Hecke.OcneanuTrace
import Canon.Lemmas.Hecke.Seminormal.YoungIdempotent

/-!
# The scalar of a quasi-idempotent is a unit

The Ocneanu trace with Markov parameter `0` takes the value `1` at `1` and `0` at the lifts of the
other permutations.  The products `T_a T_β T_b` for `a` in the rows and `b` in the columns are
lifts, as the lengths add, so this trace takes the value `1` at the quasi-idempotent
`e = A T_β B T_β⁻¹`.  As its value at `e` is a multiple of `α`, the scalar `α` with `e * e = α e`
is invertible in any ring of coefficients where the seminormal matrices exist.

## Main results

* `Garside.Perm.invCount_mul_of_mem_colourStab`: lengths add on the stabiliser of a colouring by
  intervals.
* `HeckeAlgebraB.ContentRep.trGen_zero_permT`: the trace at a lift.
* `HeckeAlgebraB.ContentRep.isUnit_youngScalar`: `α` is a unit.
-/

open Equiv Finset

namespace Garside.Perm

variable {m : ℕ} {ι : Type*} [DecidableEq ι]

/-- If the classes of a colouring are intervals and `v` increases on each of them, the numbers of
inversions of `v` and of an element of the stabiliser add up. -/
theorem invCount_mul_of_mem_colourStab {g : Fin (m + 1) → ι}
    (hg : ∀ i j k, i < j → j < k → g i = g k → g j = g i) {v : Equiv.Perm (Fin (m + 1))}
    (hv : ∀ i j, i < j → g i = g j → v i < v j) {b : Equiv.Perm (Fin (m + 1))}
    (hb : b ∈ colourStab g) : invCount (v * b) = invCount v + invCount b := by
  induction hk : invCount b using Nat.strongRecOn generalizing b with
  | ind k ih =>
    subst hk
    rcases eq_or_ne b 1 with rfl | hb1
    · simp
    obtain ⟨i, hi⟩ := exists_descent_of_ne_one hb1
    have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have hstab := mem_colourStab.1 hb
    have hsame : g i.castSucc = g i.succ := by
      by_contra hne
      rcases lt_trichotomy (b i.succ) i.castSucc with h | h | h
      · exact hne ((hg _ _ _ h hlt (hstab i.succ)).trans (hstab i.succ))
      · exact hne (by rw [← h]; exact hstab i.succ)
      · exact hne (((hg _ _ _ h hi (hstab i.castSucc).symm).symm).trans (hstab i.succ))
    have hdesc := invCount_mul_adjSwap_of_gt hi
    have hb' : b * adjSwap i ∈ colourStab g :=
      mul_mem_colourStab hb (adjSwap_mem_colourStab hsame)
    have h1 := ih _ (by omega) hb' rfl
    have h2 : (v * b) i.succ < (v * b) i.castSucc :=
      hv _ _ hi (by rw [hstab, hstab, hsame])
    have h3 := invCount_mul_adjSwap_of_gt h2
    rw [mul_assoc] at h3
    omega

end Garside.Perm

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram TensorRep Induced Garside.Perm

variable {R : Type*} [CommRing R] {t : Rˣ} {m : ℕ}

/-- The lift of a longer product with an adjacent transposition on the right. -/
theorem permT_mul_adjSwap (t : Rˣ) {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v i.castSucc < v i.succ) : permT t (v * adjSwap i) = permT t v * genT t i := by
  rw [permT, permBraid_mul (braidRel_genT t) (by rw [invCount_mul_adjSwap_of_lt h, invCount_adjSwap]),
    permBraid_adjSwap (braidRel_genT t)]
  rfl

/-- The lift of a permutation through a descent on the right. -/
theorem permT_eq_mul_genT (t : Rˣ) {v : Equiv.Perm (Fin (m + 1))} {i : Fin m}
    (h : v i.succ < v i.castSucc) : permT t v = permT t (v * adjSwap i) * genT t i := by
  have h' : (v * adjSwap i) i.castSucc < (v * adjSwap i) i.succ := by simpa using h
  rw [← permT_mul_adjSwap t h', mul_assoc, adjSwap_mul_self, mul_one]

/-- The tower map sends a generator to the generator of the same index. -/
theorem up_genT (t : Rˣ) (i : Fin m) :
    up m (genT t i) = (genT t i.castSucc : HeckeAlgebraB R ((t : R) - 1) t (m + 1 + 1)) := by
  have h := up_gen (R := R) (a := (t : R) - 1) (b := (t : R)) i.2
  rw [gen_of_lt i.2, gen_of_lt (Nat.lt_succ_of_lt i.2)] at h
  exact h

/-- A permutation fixing the last point is lifted to the image of the lift of its restriction. -/
theorem permT_eq_up (t : Rˣ) (π' : Equiv.Perm (Fin (m + 1))) :
    ∀ π : Equiv.Perm (Fin (m + 1 + 1)), (∀ a, π a.castSucc = (π' a).castSucc) →
      π (Fin.last (m + 1)) = Fin.last (m + 1) → permT t π = up m (permT t π') := by
  induction hk : invCount π' using Nat.strongRecOn generalizing π' with
  | ind k ih =>
    subst hk
    intro π hres hlast
    rcases eq_or_ne π' 1 with rfl | h1
    · obtain rfl : π = 1 := Equiv.ext fun a => by
        induction a using Fin.lastCases with
        | last => simpa using hlast
        | cast a => simpa using hres a
      rw [permT, permT, permBraid_one (braidRel_genT t), permBraid_one (braidRel_genT t), map_one]
    obtain ⟨i, hi⟩ := exists_descent_of_ne_one h1
    have hdesc := invCount_mul_adjSwap_of_gt hi
    have hi' : π i.castSucc.succ < π i.castSucc.castSucc := by
      rw [Fin.succ_castSucc, hres, hres]
      exact Fin.castSucc_lt_castSucc_iff.2 hi
    have hswap : ∀ a : Fin (m + 1),
        adjSwap i.castSucc a.castSucc = (adjSwap i a).castSucc := fun a =>
      Fin.ext (by simp only [Fin.val_castSucc, adjSwap_val])
    rw [permT_eq_mul_genT t hi, permT_eq_mul_genT t hi', map_mul, up_genT]
    congr 1
    refine ih _ (by omega) _ rfl _ (fun a => ?_) ?_
    · rw [Perm.mul_apply, Perm.mul_apply, hswap, hres]
    · rw [Perm.mul_apply, adjSwap, swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne'
        (by rw [Fin.succ_castSucc]; exact (Fin.castSucc_lt_last _).ne'), hlast]

/-- If `π` sends the last point to `j`, its lift starts with the generator of index `j`. -/
theorem permT_eq_genT_mul (t : Rˣ) {π : Equiv.Perm (Fin (m + 1 + 1))} {j : Fin (m + 1)}
    (hj : π (Fin.last (m + 1)) = j.castSucc) :
    permT t π = genT t j * permT t (adjSwap j * π) := by
  have hpre : π⁻¹ j.castSucc = Fin.last (m + 1) := by rw [Perm.inv_eq_iff_eq, hj]
  have hgt : π⁻¹ j.succ < π⁻¹ j.castSucc := by
    rw [hpre]
    refine lt_of_le_of_ne (Fin.le_last _) fun e => ?_
    exact (Fin.castSucc_lt_succ (i := j)).ne' (π⁻¹.injective (e.trans hpre.symm))
  have h1 : invCount (adjSwap j * (adjSwap j * π)) =
      invCount (adjSwap j) + invCount (adjSwap j * π) := by
    have := invCount_adjSwap_mul_of_gt hgt
    rw [← mul_assoc, adjSwap_mul_self, one_mul, invCount_adjSwap]
    omega
  have h2 := permBraid_mul (braidRel_genT (m := m + 1) t) h1
  rw [← mul_assoc, adjSwap_mul_self, one_mul, permBraid_adjSwap (braidRel_genT t)] at h2
  exact h2

/-- A permutation moving the last point is lifted to a product through the top generator. -/
theorem exists_permT_eq_mid (t : Rˣ) :
    ∀ (k : ℕ) (π : Equiv.Perm (Fin (m + 1 + 1))) (j : Fin (m + 1)),
      π (Fin.last (m + 1)) = j.castSucc → (j : ℕ) + k = m →
      ∃ x y : HeckeAlgebraB R ((t : R) - 1) t (m + 1),
        permT t π = up m x * Induced.gen (m + 1) m * up m y := by
  intro k
  induction k with
  | zero =>
    intro π j hj hk
    obtain rfl : j = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
    have hfix : (adjSwap (Fin.last m) * π) (Fin.last (m + 1)) = Fin.last (m + 1) := by
      rw [Perm.mul_apply, hj, adjSwap_castSucc, Fin.succ_last]
    have hne : ∀ a : Fin (m + 1),
        (adjSwap (Fin.last m) * π) a.castSucc ≠ Fin.last (m + 1) := fun a e =>
      (Fin.castSucc_lt_last a).ne
        ((adjSwap (Fin.last m) * π).injective (e.trans hfix.symm))
    have hf : Function.Injective fun a : Fin (m + 1) =>
        ((adjSwap (Fin.last m) * π) a.castSucc).castPred (hne a) := fun a a' e =>
      Fin.castSucc_injective _
        ((adjSwap (Fin.last m) * π).injective (Fin.castPred_inj.1 e))
    refine ⟨1, permT t (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hf)), ?_⟩
    rw [permT_eq_genT_mul t hj, map_one, one_mul,
      ← permT_eq_up t (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hf)) _
        (fun a => (Fin.castSucc_castPred _ (hne a)).symm) hfix, gen_of_lt (Nat.lt_succ_self m)]
    rfl
  | succ k ih =>
    intro π j hj hk
    have hjm : (j : ℕ) + 1 < m + 1 := by omega
    obtain ⟨x, y, hxy⟩ := ih (adjSwap j * π) ⟨j + 1, hjm⟩
      (by rw [Perm.mul_apply, hj, adjSwap_castSucc]; rfl)
      (by rw [Fin.val_mk]; omega)
    refine ⟨genT t ⟨j, by omega⟩ * x, y, ?_⟩
    rw [permT_eq_genT_mul t hj, hxy, map_mul, up_genT]
    simp only [mul_assoc]
    rfl

/-- **The trace with Markov parameter `0`** is `1` at the lift of the identity and `0` at the
other lifts. -/
theorem trGen_zero_permT (t : Rˣ) (π : Equiv.Perm (Fin (m + 1))) :
    trGen (0 : R) m (permT t π) = if π = 1 then 1 else 0 := by
  induction m with
  | zero =>
    obtain rfl : π = 1 := Equiv.ext fun _ => Fin.ext (by omega)
    rw [if_pos rfl, permT, permBraid_one (braidRel_genT t), trGen_one]
  | succ m ih =>
    by_cases hlast : π (Fin.last (m + 1)) = Fin.last (m + 1)
    · have hne : ∀ a : Fin (m + 1), π a.castSucc ≠ Fin.last (m + 1) := fun a e =>
        (Fin.castSucc_lt_last a).ne (π.injective (e.trans hlast.symm))
      have hf : Function.Injective fun a : Fin (m + 1) => (π a.castSucc).castPred (hne a) :=
        fun a a' e => Fin.castSucc_injective _ (π.injective (Fin.castPred_inj.1 e))
      set π' := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hf) with hπ'
      have hres : ∀ a, π a.castSucc = (π' a).castSucc := fun a =>
        (Fin.castSucc_castPred _ (hne a)).symm
      rw [permT_eq_up t π' π hres hlast, trGen_up, ih]
      refine if_congr ⟨fun h => ?_, fun h => Equiv.ext fun a => ?_⟩ rfl rfl
      · refine Equiv.ext fun a => ?_
        induction a using Fin.lastCases with
        | last => simpa using hlast
        | cast a => rw [hres, h]; rfl
      · apply Fin.castSucc_injective
        rw [← hres, h]
        rfl
    · rw [if_neg fun h => hlast (by rw [h]; rfl)]
      have hlt : (π (Fin.last (m + 1)) : ℕ) < m + 1 := Fin.val_lt_last hlast
      obtain ⟨x, y, hxy⟩ := exists_permT_eq_mid t (m - π (Fin.last (m + 1))) π
        ⟨π (Fin.last (m + 1)), hlt⟩ (Fin.ext rfl) (by rw [Fin.val_mk]; omega)
      rw [hxy, trGen_mid, zero_mul]

/-- The trace with Markov parameter `0` at the product of a lift and the inverse of a lift no
longer than it. -/
theorem trGen_zero_permT_mul (t : Rˣ) :
    ∀ (β : Equiv.Perm (Fin (m + 1))) (Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)),
      permT t β * Y = 1 → ∀ x : Equiv.Perm (Fin (m + 1)), invCount β ≤ invCount x →
        trGen (0 : R) m (permT t x * Y) = if x = β then 1 else 0 := by
  intro β
  induction hk : invCount β using Nat.strongRecOn generalizing β with
  | ind k ih =>
    subst hk
    intro Y hY x hx
    rcases eq_or_ne β 1 with rfl | h1
    · rw [permT, permBraid_one (braidRel_genT t), one_mul] at hY
      rw [hY, mul_one, trGen_zero_permT]
    obtain ⟨i, hi⟩ := exists_descent_of_ne_one h1
    have hdesc := invCount_mul_adjSwap_of_gt hi
    have hY' : permT t (β * adjSwap i) * (genT t i * Y) = 1 := by
      rw [← mul_assoc, ← permT_eq_mul_genT t hi, hY]
    have key : ∀ u, invCount (β * adjSwap i) ≤ invCount u →
        trGen (0 : R) m (permT t u * (genT t i * Y)) = if u = β * adjSwap i then 1 else 0 :=
      fun u hu => ih _ (by omega) (β * adjSwap i) rfl _ hY' u hu
    rcases lt_trichotomy (x i.succ) (x i.castSucc) with hd | he | ha
    · have hx' := invCount_mul_adjSwap_of_gt hd
      rw [permT_eq_mul_genT t hd, mul_assoc, key _ (by omega)]
      exact if_congr (mul_left_inj (adjSwap i)) rfl rfl
    · exact absurd (x.injective he) (Fin.castSucc_lt_succ).ne'
    · have hx' := invCount_mul_adjSwap_of_lt ha
      rw [if_neg fun e : x = β => lt_asymm hi (e ▸ ha)]
      apply t.isUnit.mul_left_cancel
      have hq : (t : R) • (1 : HeckeAlgebraB R ((t : R) - 1) t (m + 1)) =
          genT t i * genT t i - ((t : R) - 1) • genT t i := by
        rw [genT_mul_self, add_sub_cancel_left]
      rw [mul_zero, ← smul_eq_mul, ← map_smul,
        show (t : R) • (permT t x * Y) = permT t x * ((t : R) • 1) * Y by
          rw [mul_smul_comm, mul_one, smul_mul_assoc], hq,
        mul_sub, sub_mul, ← mul_assoc, ← permT_mul_adjSwap t ha, mul_smul_comm, smul_mul_assoc,
        mul_assoc _ (genT t i) Y, mul_assoc _ (genT t i) Y, map_sub, map_smul,
        key _ (by omega), key _ (by omega), if_neg, if_neg, smul_zero, sub_zero]
      · intro e
        have := congrArg invCount e
        omega
      · intro e
        have := congrArg invCount e
        omega

variable (ht : Admissible t) {P Q : Std (m + 1)}
  (hP : ∀ i j : Fin (m + 1), i < j →
    (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2))
  (hQ : ∀ i j : Fin (m + 1), i < j →
    (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1))
  (hPQ : P.shape = Q.shape) {β : Equiv.Perm (Fin (m + 1))} (hβ : ∀ a, P.box (β a) = Q.box a)
  {Y : HeckeAlgebraB R ((t : R) - 1) t (m + 1)} (hY : permT t β * Y = 1)

include hP hQ hβ hY in
/-- The trace with Markov parameter `0` is `1` at the quasi-idempotent. -/
theorem trGen_zero_youngElt : trGen (0 : R) m (youngElt t P Q β Y) = 1 := by
  classical
  have hrow : ∀ i j k, i < j → j < k → (P.box i).1 = (P.box k).1 → (P.box j).1 = (P.box i).1 := by
    intro i j k hij hjk e
    rcases hP i j hij with h | h <;> rcases hP j k hjk with h' | h' <;> omega
  have hcol : ∀ i j k, i < j → j < k → (Q.box i).2 = (Q.box k).2 → (Q.box j).2 = (Q.box i).2 := by
    intro i j k hij hjk e
    rcases hQ i j hij with h | h <;> rcases hQ j k hjk with h' | h' <;> omega
  have hlen : ∀ a ∈ colourStab (fun p => (P.box p).1), ∀ b ∈ colourStab (fun p => (Q.box p).2),
      invCount (β * b) = invCount β + invCount b ∧
        invCount (a * (β * b)) = invCount a + invCount (β * b) := by
    intro a ha b hb
    refine ⟨invCount_mul_of_mem_colourStab hcol (fun i j hij e => ?_) hb, ?_⟩
    · rcases lt_trichotomy (β i) (β j) with h | h | h
      · exact h
      · exact absurd (β.injective h) hij.ne
      · have h1 := hP _ _ h
        rw [hβ, hβ] at h1
        rcases hQ i j hij with h2 | h2 <;> omega
    · rw [← invCount_inv (a * (β * b)), mul_inv_rev, ← invCount_inv a, ← invCount_inv (β * b),
        add_comm (invCount a⁻¹)]
      refine invCount_mul_of_mem_colourStab hrow (fun i j hij e => ?_) (inv_mem_colourStab ha)
      have hc : ∀ p, (Q.box ((β * b)⁻¹ p)).2 = (P.box p).2 := fun p => by
        have := mem_colourStab.1 hb ((β * b)⁻¹ p)
        rw [← hβ, ← Perm.mul_apply, Perm.coe_inv, Equiv.apply_symm_apply] at this
        exact this.symm
      rcases lt_trichotomy ((β * b)⁻¹ i) ((β * b)⁻¹ j) with h | h | h
      · exact h
      · exact absurd ((β * b)⁻¹.injective h) hij.ne
      · have h1 := hQ _ _ h
        rw [hc, hc] at h1
        rcases hP i j hij with h2 | h2 <;> omega
  have hterm : ∀ a ∈ colourStab (fun p => (P.box p).1), ∀ b ∈ colourStab (fun p => (Q.box p).2),
      trGen (0 : R) m (permT t a * permT t β * permT t b * Y) =
        if a = 1 ∧ b = 1 then 1 else 0 := by
    intro a ha b hb
    obtain ⟨h1, h2⟩ := hlen a ha b hb
    rw [mul_assoc (permT t a), permT, permT, permT,
      ← permBraid_mul (braidRel_genT t) h1, ← permBraid_mul (braidRel_genT t) h2]
    refine (trGen_zero_permT_mul t β Y hY _ (by omega)).trans (if_congr ⟨fun e => ?_, ?_⟩ rfl rfl)
    · have ha1 : a = 1 := Equiv.ext fun p => P.isStdSeq.1 (Prod.ext (mem_colourStab.1 ha p) (by
        have hp : a p = β (b⁻¹ (β⁻¹ p)) := by
          have := eq_mul_inv_of_mul_eq e
          rw [mul_inv_rev] at this
          rw [this]
          rfl
        have hb' := mem_colourStab.1 (inv_mem_colourStab hb) (β⁻¹ p)
        rw [hp, hβ, hb', ← hβ, Perm.coe_inv, Equiv.apply_symm_apply]
        rfl))
      subst ha1
      exact ⟨rfl, by simpa using e⟩
    · rintro ⟨rfl, rfl⟩
      simp
  simp only [youngElt, youngRow, youngCol, stabSum, Finset.sum_mul, Finset.mul_sum, map_sum,
    one_pow, one_smul, mul_smul_comm, smul_mul_assoc, map_smul]
  rw [Finset.sum_eq_single_of_mem 1 (one_mem_colourStab _) fun b hb hb1 => ?_,
    Finset.sum_eq_single_of_mem 1 (one_mem_colourStab _) fun a ha ha1 => ?_]
  · have h := (hterm 1 (one_mem_colourStab _) 1 (one_mem_colourStab _)).trans (if_pos ⟨rfl, rfl⟩)
    rw [invCount_one, pow_zero, one_smul]
    exact h
  · exact (hterm a ha 1 (one_mem_colourStab _)).trans (if_neg fun h => ha1 h.1)
  · rw [Finset.sum_eq_zero fun a ha => ?_, smul_zero]
    exact (hterm a ha b hb).trans (if_neg fun h => hb1 h.2)

include hP hQ hPQ hβ hY in
/-- **The scalar is a unit.** -/
theorem isUnit_youngScalar : IsUnit (youngScalar ht P Q β Y) := by
  refine .of_mul_eq_one (trGen (0 : R) m (matUnit ht P P)) ?_
  rw [← smul_eq_mul, ← map_youngElt ht hP hQ hPQ β Y (trGen (0 : R) m) (trGen_comm 0 m),
    trGen_zero_youngElt hP hQ hβ hY]

end ContentRep

end HeckeAlgebraB
