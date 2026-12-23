/-
Lemmas only: signed counts split along a variable when both tips are exact.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Nakayama
import Canon.Lemmas.FloerTheory.TwistedInfinity.Laurent
import Mathlib.Tactic.NoncommRing

/-!
# Counts that split along a variable

Let the signed counts between finitely many generators carry an exponent for each variable, the
`i`-th one being zero or one, and one only from the generators with a property to the others.  If at
two tips, where the exponent `i` is read off the multiplicities, the counts of multiplicity zero are
exact for all signs of the variables, then the matrix over the Laurent polynomials splits along the
`i`-th variable (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10).

## Main results

* `FloerTheory.TwistedInfinity.isExact_of_tip`: exact at a tip, exact at `U = 1`.
* `FloerTheory.TwistedInfinity.isSplitAlong_of_counts`: the splitting.
-/

open Function Matrix FloerTheory.TorsionNonvanishing

noncomputable section

namespace FloerTheory.TwistedInfinity

section Units

variable {s : ℕ} (i : Fin (s + 1))

/-- The other variables are variables. -/
theorem map_laurentUnit (j : Fin s) :
    Units.map (laurentFace i : Laurent s →* Laurent (s + 1)) (laurentUnit j) =
      laurentUnit (i.succAbove j) := by
  refine Units.ext (AddMonoidAlgebra.mapDomain_single.trans ?_)
  refine congrArg (fun g => AddMonoidAlgebra.single g (1 : ℤ)) (funext fun k => ?_)
  refine Fin.succAboveCases i ?_ (fun k => ?_) k
  · simp [insertZero, (Fin.succAbove_ne i j).symm]
  · simp [insertZero, Pi.single_apply]

/-- A monomial is a power of the `i`-th variable times one in the others. -/
theorem prod_laurentUnit (n : Fin (s + 1) → ℤ) :
    ((∏ j, laurentUnit j ^ n j : (Laurent (s + 1))ˣ) : Laurent (s + 1)) =
      ((laurentUnit i ^ n i : (Laurent (s + 1))ˣ) : Laurent (s + 1)) *
        laurentFace i ((∏ j, laurentUnit j ^ n (i.succAbove j) : (Laurent s)ˣ) : Laurent s) := by
  rw [Fin.prod_univ_succAbove _ i, Units.val_mul]
  refine congrArg _ ?_
  simp only [← map_laurentUnit i, ← map_zpow, ← map_prod]
  rfl

end Units

variable {G : Type*} [Fintype G]

/-- **One side squares to zero** when the sum and the difference of the sides do and the second side
leads from the generators with a property to the others. -/
theorem mul_self_of_add_sub {A B : Matrix G G ℤ} {r : G → Prop}
    (hB : ∀ y x, B y x ≠ 0 → r x ∧ ¬r y) (h : (A + B) * (A + B) = 0)
    (h' : (A - B) * (A - B) = 0) : A * A = 0 := by
  have hBB : B * B = 0 := Matrix.ext fun y x => Finset.sum_eq_zero fun w _ => by
    by_contra hne
    exact (hB w x (right_ne_zero_of_mul hne)).2 (hB y w (left_ne_zero_of_mul hne)).1
  have key : (2 : ℤ) • (A * A) = 0 := by
    have e : (2 : ℤ) • (A * A) = (A + B) * (A + B) + (A - B) * (A - B) - (2 : ℤ) • (B * B) := by
      noncomm_ring
    rw [e, h, h', hBB, smul_zero, add_zero, sub_zero]
  exact (smul_eq_zero.1 key).resolve_left two_ne_zero

variable {T : G → G → Type*} [∀ x y, Fintype (T x y)]

/-- **Exact at a tip, exact at `U = 1`**: if the multiplicity at the tip is that at the basepoint
moved by a coboundary on the chosen counts, and not zero on the others. -/
theorem isExact_of_tip {f m k : ∀ x y, T x y → ℤ} {M σ : G → ℤ} {p : ∀ x y, T x y → Prop}
    [∀ x y, DecidablePred (p x y)] (hM : ∀ x y t, M x - M y + 2 * m x y t = 1)
    (hk : ∀ x y t, 0 ≤ k x y t) (hp : ∀ x y t, p x y t → k x y t = m x y t + σ x - σ y)
    (hp' : ∀ x y t, ¬p x y t → k x y t ≠ 0)
    (hsq : (Matrix.of fun y x => ∑ t, if p x y t then f x y t else 0) *
      (Matrix.of fun y x => ∑ t, if p x y t then f x y t else 0) = 0)
    (hhat : IsExact (Matrix.of fun y x => ∑ t, if k x y t = 0 then f x y t else 0)) :
    IsExact (Matrix.of fun y x => ∑ t, if p x y t then f x y t else 0) := by
  refine isExact_of_leading (M := fun x => M x - 2 * σ x) (fun x y h => ?_) (fun x y h => ?_)
    (fun x y h => ?_) hsq hhat
  · obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := hp x y t (by_contra fun hne => ht (if_neg hne))
    have h2 := hM x y t
    have h3 := hk x y t
    omega
  · refine Finset.sum_congr rfl fun t _ => if_congr ⟨fun ht => ?_, fun ht => ?_⟩ rfl rfl
    · have h1 := hp x y t ht
      have h2 := hM x y t
      omega
    · exact by_contra fun hne => hp' x y t hne ht
  · obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h0 : k x y t = 0 := by_contra fun hne => ht (if_neg hne)
    have h1 := hp x y t (by_contra fun hne => hp' x y t hne h0)
    have h2 := hM x y t
    omega

open scoped Classical in
/-- **The splitting**, from square zero and exactness at the two tips for all signs. -/
theorem isSplitAlong_of_counts {s : ℕ} (i : Fin (s + 1)) {r : G → Prop}
    {f m kT kB : ∀ x y, T x y → ℤ} {n : ∀ x y, T x y → Fin (s + 1) → ℤ} {M σ σ' : G → ℤ}
    (hM : ∀ x y t, M x - M y + 2 * m x y t = 1)
    (hn : ∀ x y t, (r y → r x ∧ n x y t i = 0) ∧ (¬r x → n x y t i = 0) ∧
      (n x y t i = 0 ∨ n x y t i = 1))
    (hT : ∀ x y t, 0 ≤ kT x y t ∧ (n x y t i = 0 → kT x y t = m x y t + σ x - σ y) ∧
      (n x y t i ≠ 0 → kT x y t ≠ 0))
    (hB : ∀ x y t, 0 ≤ kB x y t ∧
      (¬(r x ∧ ¬r y ∧ n x y t i = 0) → kB x y t = m x y t + σ' x - σ' y) ∧
      (r x ∧ ¬r y ∧ n x y t i = 0 → kB x y t ≠ 0))
    (hsq : ∀ ε : Fin (s + 1) → ℤˣ,
      (Matrix.of fun y x => ∑ t, ((∏ j, ε j ^ n x y t j : ℤˣ) : ℤ) * f x y t) *
        (Matrix.of fun y x => ∑ t, ((∏ j, ε j ^ n x y t j : ℤˣ) : ℤ) * f x y t) = 0)
    (hhatT : ∀ ε : Fin (s + 1) → ℤˣ, IsExact (Matrix.of fun y x => ∑ t,
      if kT x y t = 0 then ((∏ j, ε j ^ n x y t j : ℤˣ) : ℤ) * f x y t else 0))
    (hhatB : ∀ ε : Fin (s + 1) → ℤˣ, IsExact (Matrix.of fun y x => ∑ t,
      if kB x y t = 0 then ((∏ j, ε j ^ n x y t j : ℤˣ) : ℤ) * f x y t else 0)) :
    IsSplitAlong i r
      (Matrix.of fun y x => ∑ t, (f x y t : Laurent (s + 1)) *
        ((∏ j, laurentUnit j ^ n x y t j : (Laurent (s + 1))ˣ) : Laurent (s + 1)))
      (Matrix.of fun y x => ∑ t, (f x y t : Laurent s) *
        ((∏ j, laurentUnit j ^ n x y t (i.succAbove j) : (Laurent s)ˣ) : Laurent s)) := by
  let W : ∀ x y, T x y → Laurent s := fun x y t =>
    ((∏ j, laurentUnit j ^ n x y t (i.succAbove j) : (Laurent s)ˣ) : Laurent s)
  refine ⟨Matrix.of fun y x => ∑ t, if n x y t i = 0 then (f x y t : Laurent s) * W x y t else 0,
    Matrix.of fun y x => ∑ t, if n x y t i = 0 then 0 else (f x y t : Laurent s) * W x y t,
    Matrix.ext fun y x => ?_, fun y x hy hx => ?_, fun y x h => ?_, fun y x hy hx => ?_,
    fun χ => ?_⟩
  · simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, map_sum,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [prod_laurentUnit i]
    obtain h | h := (hn x y t).2.2
    · simp [h, W]
    · simp [h, W, mul_left_comm]
  · exact Finset.sum_eq_zero fun t _ => absurd ((hn x y t).1 hy).1 hx
  · obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h0 : n x y t i ≠ 0 := fun h0 => ht (if_pos h0)
    exact ⟨by_contra fun hx => h0 ((hn x y t).2.1 hx), fun hy => h0 ((hn x y t).1 hy).2⟩
  · exact Finset.sum_congr rfl fun t _ => if_pos ((hn x y t).1 hy).2
  -- the other variables are signs
  let δ : Fin s → ℤˣ := fun j => Units.map (χ : Laurent s →* ℤ) (laurentUnit j)
  let F : ∀ x y, T x y → ℤ := fun x y t =>
    ((∏ j, δ j ^ n x y t (i.succAbove j) : ℤˣ) : ℤ) * f x y t
  have hχ (x y t) : χ ((f x y t : Laurent s) * W x y t) = F x y t := by
    rw [map_mul, map_intCast, mul_comm]
    refine congrArg (· * (f x y t : ℤ)) ?_
    simp only [δ, ← map_zpow, ← map_prod]
    rfl
  have hε (η : ℤˣ) (x y t) :
      ((∏ j, (i.insertNth (α := fun _ => ℤˣ) η δ) j ^ n x y t j : ℤˣ) : ℤ) * f x y t =
        ((η ^ n x y t i : ℤˣ) : ℤ) * F x y t := by
    rw [Fin.prod_univ_succAbove _ i, Units.val_mul, mul_assoc]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rfl
  have hS₁ : (Matrix.of fun y x => ∑ t, F x y t) * (Matrix.of fun y x => ∑ t, F x y t) = 0 := by
    have := hsq (i.insertNth (α := fun _ => ℤˣ) 1 δ)
    simpa only [hε, one_zpow, Units.val_one, one_mul] using this
  let S : Matrix G G ℤ := Matrix.of fun y x => ∑ t, (((-1) ^ n x y t i : ℤˣ) : ℤ) * F x y t
  have hS₂ : S * S = 0 := by
    have := hsq (i.insertNth (α := fun _ => ℤˣ) (-1) δ)
    simpa only [hε] using this
  have hside (p : ∀ x y, T x y → Prop) [∀ x y, DecidablePred (p x y)]
      (hp : ∀ x y t, ¬p x y t → r x ∧ ¬r y)
      (h : (Matrix.of fun y x => ∑ t, if p x y t then F x y t else -F x y t) *
        (Matrix.of fun y x => ∑ t, if p x y t then F x y t else -F x y t) = 0) :
      (Matrix.of fun y x => ∑ t, if p x y t then F x y t else 0) *
        (Matrix.of fun y x => ∑ t, if p x y t then F x y t else 0) = 0 := by
    refine mul_self_of_add_sub (r := r)
      (B := Matrix.of fun y x => ∑ t, if p x y t then 0 else F x y t) (fun y x hne => ?_) ?_ ?_
    · obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact hp x y t fun h => ht (if_pos h)
    · refine Eq.trans (congrArg (fun N => N * N) (Matrix.ext fun y x => ?_)) hS₁
      refine Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun t _ => ?_)
      split_ifs <;> simp
    · refine Eq.trans (congrArg (fun N => N * N) (Matrix.ext fun y x => ?_)) h
      refine Finset.sum_sub_distrib _ _ |>.symm.trans (Finset.sum_congr rfl fun t _ => ?_)
      split_ifs <;> simp
  have hone (k : ∀ x y, T x y → ℤ)
      (h : ∀ ε : Fin (s + 1) → ℤˣ, IsExact (Matrix.of fun y x => ∑ t,
        if k x y t = 0 then ((∏ j, ε j ^ n x y t j : ℤˣ) : ℤ) * f x y t else 0)) :
      IsExact (Matrix.of fun y x => ∑ t, if k x y t = 0 then F x y t else 0) := by
    have := h (i.insertNth (α := fun _ => ℤˣ) 1 δ)
    simpa only [hε, one_zpow, Units.val_one, one_mul] using this
  have hleaves (x y t) (h : n x y t i ≠ 0) : r x ∧ ¬r y :=
    ⟨by_contra fun hx => h ((hn x y t).2.1 hx), fun hy => h ((hn x y t).1 hy).2⟩
  constructor
  · refine (congrArg IsExact (Matrix.ext fun y x => ?_)).mpr
      (isExact_of_tip (p := fun x y t => n x y t i = 0) hM (fun x y t => (hT x y t).1)
        (fun x y t => (hT x y t).2.1) (fun x y t => (hT x y t).2.2) (hside _ hleaves ?_)
        (hone kT hhatT))
    · simp only [Matrix.map_apply, Matrix.of_apply, map_sum, apply_ite χ, hχ, map_zero]
    · refine Eq.trans (congrArg (fun N => N * N) (Matrix.ext fun y x =>
        Finset.sum_congr rfl fun t _ => ?_)) hS₂
      obtain h | h := (hn x y t).2.2 <;> simp [h]
  · refine (congrArg IsExact (Matrix.ext fun y x => ?_)).mpr
      (isExact_of_tip (p := fun x y t => ¬(r x ∧ ¬r y ∧ n x y t i = 0)) hM
        (fun x y t => (hB x y t).1) (fun x y t => (hB x y t).2.1)
        (fun x y t h => (hB x y t).2.2 (not_not.1 h))
        (hside _ (fun x y t h => ⟨(not_not.1 h).1, (not_not.1 h).2.1⟩) ?_) (hone kB hhatB))
    · simp only [Matrix.map_apply, Matrix.of_apply]
      split_ifs with h
      · simp only [map_sum, apply_ite χ, hχ, map_zero]
        exact Finset.sum_congr rfl fun t _ => by simp [h]
      · simp only [map_sum, apply_ite χ, hχ, map_zero]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [if_pos (by_contra fun h0 => h (hleaves x y t h0)),
          if_pos fun h' => h ⟨h'.1, h'.2.1⟩]
    · let D : Matrix G G ℤ := Matrix.diagonal fun x => if r x then 1 else -1
      have hD : D * D = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg _ (funext fun x => by split_ifs <;> simp)
      have e : (Matrix.of fun y x => ∑ t,
          if ¬(r x ∧ ¬r y ∧ n x y t i = 0) then F x y t else -F x y t) = D * S * D :=
        Matrix.ext fun y x => by
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
          simp only [S, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          obtain ⟨h₁, h₂, h₃⟩ := hn x y t
          by_cases hx : r x <;> by_cases hy : r y
          · simp [hx, hy, (h₁ hy).2]
          · obtain h | h := h₃ <;> simp [hx, hy, h]
          · exact absurd (h₁ hy).1 hx
          · simp [hx, hy, h₂ hx]
      rw [e]
      calc D * S * D * (D * S * D) = D * S * (D * D) * S * D := by noncomm_ring
        _ = 0 := by rw [hD, mul_one, mul_assoc D S S, hS₂, mul_zero, zero_mul]

end FloerTheory.TwistedInfinity

end
