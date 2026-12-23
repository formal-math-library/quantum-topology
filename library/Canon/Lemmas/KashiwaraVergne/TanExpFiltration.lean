import Canon.Lemmas.KashiwaraVergne.TupleDegree
import Canon.Lemmas.KashiwaraVergne.LowDegree

/-!
# Exponentials of tangential derivations and the degree filtration

The tangential derivation of a tuple of series whose members start in degree `d` raises degrees
by `d`. This file compares the tangential automorphisms `exp u` of two such derivations degree
by degree:

* `KV.raisesDegreeBy_tanExp_sub`: if `a - b` starts in degree `d ≥ 1`, then
  `exp a - exp b - (a - b)` raises degrees by `d + 1`;
* `KV.sub_mem_tupleDegGE_of_raisesDegreeBy`, `KV.tanExp_injOn_tder`: conversely, for tuples in
  `KV.tder K n`, if `exp a - exp b` raises degrees by `d` then `a - b` starts in degree `d`, so
  that the exponential is injective on `KV.tder K n`;
* `KV.exists_tuple_limit`, `KV.mem_tder_of_forall_sub_mem`: a sequence of tuples whose
  successive differences start in higher and higher degrees converges, and `KV.tder K n` is
  closed under such limits.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {n : ℕ}

/-- The tangential derivation of the difference of two tuples is the difference of their
tangential derivations. -/
theorem tupleDer_sub (a b : Fin n → Ass K (Fin n)) :
    tupleDer (a - b) = tupleDer a - tupleDer b := by
  refine LinearMap.ext fun f => ?_
  rw [sub_eq_add_neg, tupleDer_add, tupleDer_neg, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.sub_apply, sub_eq_add_neg]

/-- The tangential derivation of a tuple whose members start in degree `d` raises degrees by
`d`. -/
theorem raisesDegreeBy_tupleDer {a : Fin n → Ass K (Fin n)} {d : ℕ} (ha : a ∈ tupleDegGE K n d) :
    RaisesDegreeBy d (tupleDer a) := fun _ _ hf =>
  tupleDer_mem_degreeGE_add a (mem_tupleDegGE_iff.mp ha) hf

/-- A homogeneous tangential derivation of degree `d` that raises degrees by `d + 1` is zero. -/
theorem eq_zero_of_raisesDegreeBy_tupleDer {c : Fin n → Ass K (Fin n)} {d : ℕ} (hc : c ∈ tder K n)
    (hh : c ∈ tupleHom K n d) (h : RaisesDegreeBy (d + 1) (tupleDer c)) : c = 0 := by
  refine eq_zero_of_tupleDer_eq_zero hc ?_
  rw [← tupleDer_zero]
  refine tupleDer_congr fun k => ?_
  rw [Pi.zero_apply, mul_zero, zero_mul, sub_zero]
  have h1 : gen k * c k - c k * gen k ∈ homPart K (Fin n) (d + 1) := by
    refine Submodule.sub_mem _ ?_ (Ass.mul_mem_homPart (mem_tupleHom_iff.mp hh k)
      (Ass.gen_mem_homPart k))
    rw [add_comm d 1]
    exact Ass.mul_mem_homPart (Ass.gen_mem_homPart k) (mem_tupleHom_iff.mp hh k)
  have h2 := h 1 (gen k) (gen_mem_degreeGE_one k)
  rw [tupleDer_gen, show 1 + (d + 1) = d + 1 + 1 by omega] at h2
  exact Ass.eq_zero_of_mem_homPart_of_mem_degreeGE h1 h2

/-- An operator raises degrees by `d` if it differs by such an operator from one that does. -/
theorem Ass.RaisesDegreeBy.of_sub {X : Type*} {S T : Module.End K (Ass K X)} {d : ℕ}
    (h : RaisesDegreeBy d (S - T)) (hT : RaisesDegreeBy d T) : RaisesDegreeBy d S := by
  intro m f hf
  have h1 := Submodule.add_mem _ (h m f hf) (hT m f hf)
  rwa [LinearMap.sub_apply, sub_add_cancel] at h1

/-- If `S` and `S - T` raise degrees by `d`, so does `T`. -/
theorem Ass.RaisesDegreeBy.of_sub_right {X : Type*} {S T : Module.End K (Ass K X)} {d : ℕ}
    (hS : RaisesDegreeBy d S) (h : RaisesDegreeBy d (S - T)) : RaisesDegreeBy d T := by
  intro m f hf
  have h1 := Submodule.sub_mem _ (hS m f hf) (h m f hf)
  rwa [LinearMap.sub_apply, sub_sub_cancel] at h1

/-- The `j`-th power of an operator that raises degrees by one raises degrees by `j`. -/
theorem Ass.RaisesDegreeBy.pow {X : Type*} {S : Module.End K (Ass K X)}
    (hS : RaisesDegreeBy 1 S) (j : ℕ) : RaisesDegreeBy j (S ^ j) := by
  intro m f hf
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hS _ _ ih

/-- If the difference of two operators raises degrees by `d` and both raise degrees by one, the
difference of their `(k + 1)`-st powers raises degrees by `d + k`. -/
theorem Ass.RaisesDegreeBy.pow_succ_sub_pow_succ {X : Type*} {S T : Module.End K (Ass K X)}
    {d : ℕ} (hS : RaisesDegreeBy 1 S) (hT : RaisesDegreeBy 1 T) (h : RaisesDegreeBy d (S - T))
    (k : ℕ) : RaisesDegreeBy (d + k) (S ^ (k + 1) - T ^ (k + 1)) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_one]
    exact h
  | succ k ih =>
    intro m f hf
    have e : (S ^ (k + 1 + 1) - T ^ (k + 1 + 1)) f =
        (S ^ (k + 1)) ((S - T) f) + (S ^ (k + 1) - T ^ (k + 1)) (T f) := by
      rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, pow_succ S (k + 1),
        pow_succ T (k + 1), Module.End.mul_apply, Module.End.mul_apply, map_sub]
      abel
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · have h1 := hS.pow (k + 1) _ _ (h m f hf)
      rwa [show m + d + (k + 1) = m + (d + (k + 1)) by omega] at h1
    · have h1 := ih _ _ (hT m f hf)
      rwa [show m + 1 + (d + k) = m + (d + (k + 1)) by omega] at h1

/-- A tangential automorphism keeps starting degrees. -/
theorem raisesDegreeBy_zero_tanExp (a : Fin n → Ass K (Fin n)) :
    RaisesDegreeBy 0 (tanExp a) := fun _ _ hf => tanExp_mem_degreeGE a hf

/-- Perturbation of the exponential: if `a - b` starts in degree `d ≥ 1`, then
`exp a - exp b - (a - b)` raises degrees by `d + 1`. -/
theorem raisesDegreeBy_tanExp_sub [CharZero K] {a b : Fin n → Ass K (Fin n)}
    (ha : a ∈ tupleDegGE K n 1) (hb : b ∈ tupleDegGE K n 1) {d : ℕ} (hd : 1 ≤ d)
    (h : a - b ∈ tupleDegGE K n d) :
    RaisesDegreeBy (d + 1) (tanExp a - tanExp b - tupleDer (a - b)) := by
  have hab : RaisesDegreeBy d (tupleDer a - tupleDer b) := by
    rw [← tupleDer_sub]
    exact raisesDegreeBy_tupleDer h
  have hpow := (raisesDegreeBy_tupleDer ha).pow_succ_sub_pow_succ (raisesDegreeBy_tupleDer hb) hab
  intro m f hf
  obtain ⟨N, hN⟩ : ∃ N, m + (d + 1) = N + 2 := ⟨m + d - 1, by omega⟩
  rw [hN]
  have h1 := Submodule.sub_mem _ (tanExp_sub_sum_mem_degreeGE a f (N + 2))
    (tanExp_sub_sum_mem_degreeGE b f (N + 2))
  have h2 : ∑ k ∈ Finset.range N, ((k + 1 + 1).factorial : K)⁻¹ •
      ((tupleDer a ^ (k + 1 + 1)) f - (tupleDer b ^ (k + 1 + 1)) f) ∈
        degreeGE (gradedPart K (Fin n)) (N + 2) := by
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    have h3 := (hpow (k + 1)).mono (d := d + 1) (by omega) m f hf
    rw [hN] at h3
    exact h3
  convert Submodule.add_mem _ h1 h2 using 1
  simp only [Finset.sum_range_succ', LinearMap.sub_apply, tupleDer_sub, smul_sub,
    Finset.sum_sub_distrib, pow_zero, pow_one, Module.End.one_apply, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, zero_add]
  abel

/-- If the members of a tuple `a` start in degree `d ≥ 1`, then `exp a - 1` raises degrees by
`d`. -/
theorem raisesDegreeBy_tanExp_sub_one [CharZero K] {a : Fin n → Ass K (Fin n)} {d : ℕ}
    (hd : 1 ≤ d) (ha : a ∈ tupleDegGE K n d) : RaisesDegreeBy d (tanExp a - 1) := by
  have h := raisesDegreeBy_tanExp_sub (tupleDegGE_antitone n hd ha)
    (Submodule.zero_mem (tupleDegGE K n 1)) hd (by rwa [sub_zero])
  rw [sub_zero, tanExp_zero] at h
  exact (h.mono (Nat.le_succ d)).of_sub (raisesDegreeBy_tupleDer ha)

/-- The logarithm is filtered: if `exp a - exp b` raises degrees by `d`, then `a - b` starts in
degree `d`. -/
theorem sub_mem_tupleDegGE_of_raisesDegreeBy [CharZero K] {a b : Fin n → Ass K (Fin n)}
    (ha : a ∈ tder K n) (hb : b ∈ tder K n) {d : ℕ}
    (h : RaisesDegreeBy d (tanExp a - tanExp b)) : a - b ∈ tupleDegGE K n d := by
  have hab : a - b ∈ tder K n := Submodule.sub_mem _ ha hb
  have key : ∀ j, j + 1 ≤ d → a - b ∈ tupleDegGE K n (j + 1) := by
    intro j
    induction j with
    | zero => exact fun _ => tder_le_tupleDegGE_one n hab
    | succ j ih =>
      intro hj
      have hj' := ih (by omega)
      have h1 := raisesDegreeBy_tanExp_sub (tder_le_tupleDegGE_one n ha)
        (tder_le_tupleDegGE_one n hb) (Nat.succ_pos j) hj'
      have h2 : RaisesDegreeBy (j + 1 + 1) (tupleDer (a - b)) := (h.mono hj).of_sub_right h1
      have h4 : RaisesDegreeBy (j + 1 + 1) (tupleDer (homTuple (j + 1) (a - b))) := by
        refine h2.of_sub_right ?_
        rw [← tupleDer_sub]
        exact raisesDegreeBy_tupleDer (sub_homTuple_mem_tupleDegGE hj')
      have h6 := eq_zero_of_raisesDegreeBy_tupleDer (homTuple_mem_tder hab (j + 1))
        (homTuple_mem_tupleHom (j + 1) (a - b)) h4
      have h7 := sub_homTuple_mem_tupleDegGE hj'
      rwa [h6, sub_zero] at h7
  cases d with
  | zero =>
    refine mem_tupleDegGE_iff.mpr fun k => ?_
    rw [degreeGE_zero]
    exact Submodule.mem_top
  | succ d => exact key d le_rfl

/-- An operator that raises degrees by every amount is zero. -/
theorem eq_zero_of_forall_raisesDegreeBy {X : Type*} {T : Module.End K (Ass K X)}
    (h : ∀ d, RaisesDegreeBy d T) : T = 0 := by
  refine LinearMap.ext fun f => eq_of_forall_sub_mem_degreeGE fun d => ?_
  have h0 : f ∈ degreeGE (gradedPart K X) 0 := by
    rw [degreeGE_zero]
    exact Submodule.mem_top
  simpa using h d 0 f h0

/-- The exponential is injective on `tder`: two tuples in `tder` with the same tangential
automorphism are equal. -/
theorem tanExp_injOn_tder [CharZero K] {a b : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n)
    (hb : b ∈ tder K n) (h : tanExp a = tanExp b) : a = b := by
  refine sub_eq_zero.mp (eq_zero_of_forall_mem_tupleDegGE fun d => ?_)
  refine sub_mem_tupleDegGE_of_raisesDegreeBy ha hb ?_
  intro m f hf
  rw [h, LinearMap.sub_apply, sub_self]
  exact Submodule.zero_mem _

/-- A sequence of tuples whose successive differences start in higher and higher degrees
converges. -/
theorem exists_tuple_limit (s : ℕ → Fin n → Ass K (Fin n))
    (hs : ∀ j, s (j + 1) - s j ∈ tupleDegGE K n (j + 1)) :
    ∃ a : Fin n → Ass K (Fin n), ∀ j, a - s j ∈ tupleDegGE K n (j + 1) := by
  refine ⟨fun k => s 0 k + Ass.sum fun i => s (i + 1) k - s i k,
    fun j => mem_tupleDegGE_iff.mpr fun k => ?_⟩
  have h := sum_sub_partial_mem_degreeGE (s := fun i => s (i + 1) k - s i k)
    (fun i => Ass.degreeGE_antitone (Nat.le_succ i) (mem_tupleDegGE_iff.mp (hs i) k)) (j + 1)
  rw [Finset.sum_range_sub fun i => s i k] at h
  convert Submodule.add_mem _ h (mem_tupleDegGE_iff.mp (hs j) k) using 1
  simp only [Pi.sub_apply]
  abel

/-- `tder` is closed. -/
theorem mem_tder_of_forall_sub_mem {a : Fin n → Ass K (Fin n)} (s : ℕ → Fin n → Ass K (Fin n))
    (hs : ∀ j, s j ∈ tder K n) (h : ∀ j, a - s j ∈ tupleDegGE K n (j + 1)) : a ∈ tder K n := by
  rw [mem_tder_iff]
  refine fun k => ⟨mem_lie_iff.mpr fun d => ?_, ?_⟩
  · have h1 := Ass.mem_degreeGE_iff.mp (mem_tupleDegGE_iff.mp (h d) k) d (Nat.lt_succ_self d)
    rw [Pi.sub_apply, map_sub, sub_eq_zero] at h1
    rw [h1]
    exact mem_lie_iff.mp (mem_tder_iff.mp (hs d) k).1 d
  · rw [Ass.coeff_eq_of_sub_mem_degreeGE (mem_tupleDegGE_iff.mp (h 1) k) (by simp)]
    exact (mem_tder_iff.mp (hs 1) k).2

/-- The tangential automorphisms of two tuples whose tangential derivations commute commute. -/
theorem commute_tanExp_of_commute [CharZero K] {a b : Fin n → Ass K (Fin n)}
    (h : Commute (tupleDer a) (tupleDer b)) : Commute (tanExp a) (tanExp b) := by
  rw [Commute, SemiconjBy, ← tanExp_add_of_commute a b h, ← tanExp_add_of_commute b a h.symm,
    add_comm]

end KV
