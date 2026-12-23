import Canon.Lemmas.Lie.TwistedRMatrix.PrincipalGrading

/-!
# Simple weights of a torus in degree zero

An additive function on the pairs of a weight and a degree that vanishes on no nonzero weight
separates the weights of the loop algebra into positive and negative ones. A positive weight is
simple when it is nonzero and no sum of two positive weights. Subtracting a multiple of a simple
weight lowers any other nonzero positive weight, so the simple weight spaces generate the algebra.

## Main definitions

* `LieAlgebra.IsWeightOrder`: the additive functions that separate the weights.
* `LieAlgebra.IsPositiveWeight`, `LieAlgebra.IsSimpleWeight`: positive and simple weights.

## Main results

* `LieAlgebra.IsWeightOrder.induction_positive`: descent to the simple weights.
* `LieAlgebra.IsWeightOrder.eq_top_of_simple_le`: simple weight spaces generate.
* `LieAlgebra.IsWeightOrder.mem_of_orthogonal`: the simple weights are connected.
-/

noncomputable section

open Module Module.End LieModule

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {N : ℕ} {V : ℤ → Submodule K L}
  {h : LieSubalgebra K L} {s t u v e x y : L} {m n : ℤ} {f : L × ℤ →+ ℚ}

/-- An additive function with integral values on the weights, positive on the degree and zero on no
nonzero weight. -/
structure IsWeightOrder (N : ℕ) (V : ℤ → Submodule K L) (h : LieSubalgebra K L)
    (f : L × ℤ →+ ℚ) : Prop where
  torus : IsLoopTorus N V h
  exists_ne_zero : ∃ x ∈ h, x ≠ 0
  pos : 0 < f (0, 1)
  ne_zero : ∀ t n, IsLoopWeight V h t n → t ≠ 0 → f (t, n) ≠ 0
  exists_int : ∀ t n, IsLoopWeight V h t n → ∃ k : ℤ, f (t, n) = k

/-- A weight with a positive value. -/
def IsPositiveWeight (V : ℤ → Submodule K L) (h : LieSubalgebra K L) (f : L × ℤ →+ ℚ)
    (a : L × ℤ) : Prop := IsLoopWeight V h a.1 a.2 ∧ 0 < f a

/-- A nonzero positive weight that is no sum of two positive weights. -/
def IsSimpleWeight (V : ℤ → Submodule K L) (h : LieSubalgebra K L) (f : L × ℤ →+ ℚ)
    (a : L × ℤ) : Prop :=
  a.1 ≠ 0 ∧ IsPositiveWeight V h f a ∧
    ∀ b c, IsPositiveWeight V h f b → IsPositiveWeight V h f c → b + c ≠ a

omit [Field K] [LieAlgebra K L] in
theorem weightOrder_apply_degree (f : L × ℤ →+ ℚ) (n : ℤ) : f (0, n) = n * f (0, 1) := by
  rw [show ((0, n) : L × ℤ) = n • ((0, 1) : L × ℤ) by ext <;> simp, map_zsmul, zsmul_eq_mul]

omit [Field K] [LieAlgebra K L] in
theorem weightOrder_apply_add_period (f : L × ℤ →+ ℚ) (t : L) (n k : ℤ) :
    f (t, n + k * N) = f (t, n) + k * f (0, (N : ℤ)) := by
  rw [show ((t, n + k * N) : L × ℤ) = (t, n) + k • (0, (N : ℤ)) by ext <;> simp, map_add, map_zsmul,
    zsmul_eq_mul]

namespace IsWeightOrder

variable (hf : IsWeightOrder N V h f)
include hf

theorem period_pos : 0 < f (0, (N : ℤ)) := by
  have := hf.torus.grading.ne_zero
  rw [weightOrder_apply_degree]
  exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero this) hf.pos

/-- The torus is the weight zero, in the degrees divisible by the period. -/
theorem isLoopWeight_period (k : ℤ) : IsLoopWeight V h 0 (k * N) := by
  obtain ⟨x, hx, hx0⟩ := hf.exists_ne_zero
  refine isLoopWeight_of_mem (zero_mem h) (v := x) ?_ hx0
  rw [hf.torus.loopWeight_eq_of_dvd (n := 0) (by simp)]
  exact hf.torus.mem_loopWeight_zero.2 hx

/-- A weight of value zero is zero. -/
theorem eq_zero_of_apply_eq_zero {a : L × ℤ} (ha : IsLoopWeight V h a.1 a.2) (h0 : f a = 0) :
    a = 0 := by
  have h1 : a.1 = 0 := by
    by_contra h1
    exact hf.ne_zero a.1 a.2 ha h1 h0
  have h2 : f (0, a.2) = 0 := by rw [← h0, ← h1]
  rw [weightOrder_apply_degree, mul_eq_zero] at h2
  exact Prod.ext h1 (by exact_mod_cast h2.resolve_right hf.pos.ne')

/-- Nonzero weights can be shifted by the period to a value in the first period. -/
theorem exists_period (ht : IsLoopWeight V h t n) (ht0 : t ≠ 0) :
    ∃ k : ℤ, IsLoopWeight V h t (n + k * N) ∧ 0 < f (t, n + k * N) ∧
      f (t, n + k * N) < f (0, (N : ℤ)) := by
  have hp := hf.period_pos
  set k : ℤ := -⌊f (t, n) / f (0, (N : ℤ))⌋ with hk
  have hw : IsLoopWeight V h t (n + k * N) :=
    (hf.torus.isLoopWeight_iff_of_dvd ⟨k, by ring⟩).2 ht
  have h1 := Int.floor_le (f (t, n) / f (0, (N : ℤ)))
  have h2 := Int.lt_floor_add_one (f (t, n) / f (0, (N : ℤ)))
  rw [le_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp] at h2
  refine ⟨k, hw, lt_of_le_of_ne ?_ (hf.ne_zero _ _ hw ht0).symm, ?_⟩
  · rw [weightOrder_apply_add_period, hk]
    push_cast
    linarith
  · rw [weightOrder_apply_add_period, hk]
    push_cast
    linarith

/-- A nonzero weight has a positive representative. -/
theorem exists_isPositiveWeight (ht : IsLoopWeight V h t n) (ht0 : t ≠ 0) :
    ∃ m, (N : ℤ) ∣ m - n ∧ IsPositiveWeight V h f (t, m) := by
  obtain ⟨k, hk, hk0, -⟩ := hf.exists_period ht ht0
  exact ⟨_, ⟨k, by ring⟩, hk, hk0⟩

/-- Positive weights have natural values. -/
theorem exists_nat {a : L × ℤ} (ha : IsPositiveWeight V h f a) : ∃ k : ℕ, f a = k := by
  obtain ⟨k, hk⟩ := hf.exists_int a.1 a.2 ha.1
  have h0 : (0 : ℚ) < k := hk ▸ ha.2
  exact ⟨k.toNat, by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast h0.le)]
    exact hk⟩

variable [FiniteDimensional K L] [IsAlgClosed K]

section Killing

variable [IsKilling K L] [CharZero K]

omit [CharZero K] in
/-- The difference of two simple weights is not a weight. -/
theorem not_isLoopWeight_sub {a b : L × ℤ} (ha : IsSimpleWeight V h f a)
    (hb : IsSimpleWeight V h f b) (hne : a ≠ b) : ¬IsLoopWeight V h (b.1 - a.1) (b.2 - a.2) :=
  fun hw ↦ by
  rcases lt_trichotomy (f (b - a)) 0 with hd | hd | hd
  · refine ha.2.2 b (a - b) hb.2.1 ⟨?_, ?_⟩ (add_sub_cancel b a)
    · have h' := hf.torus.isLoopWeight_neg hw
      rwa [neg_sub, neg_sub] at h'
    · rw [← neg_sub, map_neg]; linarith
  · exact hne (sub_eq_zero.1 (hf.eq_zero_of_apply_eq_zero (a := b - a) hw hd)).symm
  · exact hb.2.2 a (b - a) ha.2.1 ⟨hw, hd⟩ (add_sub_cancel a b)

/-- Distinct simple weights have a nonpositive pairing. -/
theorem exists_int_nonpos {a b : L × ℤ} (ha : IsSimpleWeight V h f a)
    (hb : IsSimpleWeight V h f b) (hne : a ≠ b) :
    ∃ c : ℤ, c ≤ 0 ∧ 2 * killingForm K L b.1 a.1 = c * killingForm K L a.1 a.1 := by
  obtain ⟨c, hc⟩ := hf.torus.exists_int_killingForm ha.2.1.1 ha.1 hb.2.1.1
  refine ⟨c, ?_, hc⟩
  by_contra hpos
  have hnat : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hw := hf.torus.isLoopWeight_sub (k := 1) ha.2.1.1 ha.1 hb.2.1.1 (c := c.toNat)
    (by rw [hc, ← Int.cast_natCast, hnat]) (by omega)
  simp only [Nat.cast_one, one_smul, one_mul] at hw
  exact hf.not_isLoopWeight_sub ha hb hne hw

/-- Distinct simple weights have a nonpositive rational pairing. -/
theorem exists_rat_nonpos {a b : L × ℤ} (ha : IsSimpleWeight V h f a)
    (hb : IsSimpleWeight V h f b) (hne : a ≠ b) :
    ∃ q : ℚ, q ≤ 0 ∧ killingForm K L a.1 b.1 = q := by
  obtain ⟨c, hc0, hc⟩ := hf.exists_int_nonpos ha hb hne
  obtain ⟨q, hq0, hq⟩ := hf.torus.exists_killingForm_self ha.2.1.1 ha.1
  refine ⟨c * q / 2, ?_, by push_cast; rw [← hq, ← hc, LieModule.traceForm_comm]; ring⟩
  have : (c : ℚ) ≤ 0 := by exact_mod_cast hc0
  nlinarith

omit [FiniteDimensional K L] [IsAlgClosed K] [IsKilling K L] in
/-- What pairs nonpositively with the simple weights does so with the positive ones. -/
theorem exists_rat_nonpos_of_simple {x : L}
    (hx : ∀ b, IsSimpleWeight V h f b → ∃ q : ℚ, q ≤ 0 ∧ killingForm K L b.1 x = q) {a : L × ℤ}
    (ha : IsPositiveWeight V h f a) : ∃ q : ℚ, q ≤ 0 ∧ killingForm K L a.1 x = q := by
  obtain ⟨n, hn⟩ := hf.exists_nat ha
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases h0 : a.1 = 0
    · exact ⟨0, le_rfl, by simp [h0]⟩
    by_cases hs : IsSimpleWeight V h f a
    · exact hx a hs
    obtain ⟨b, c, hb, hc, rfl⟩ : ∃ b c, IsPositiveWeight V h f b ∧ IsPositiveWeight V h f c ∧
        b + c = a := by
      simp only [IsSimpleWeight, not_and, not_forall, not_not] at hs
      obtain ⟨b, c, hb, hc, e⟩ := hs h0 ha
      exact ⟨b, c, hb, hc, e⟩
    obtain ⟨k, hk⟩ := hf.exists_nat hb
    obtain ⟨l, hl⟩ := hf.exists_nat hc
    have hk0 : 0 < k := by exact_mod_cast hk ▸ hb.2
    have hl0 : 0 < l := by exact_mod_cast hl ▸ hc.2
    have hkl : k + l = n := by
      rw [map_add, hk, hl] at hn
      exact_mod_cast hn
    obtain ⟨q, hq0, hq⟩ := ih k (by omega) hb hk
    obtain ⟨r, hr0, hr⟩ := ih l (by omega) hc hl
    exact ⟨q + r, add_nonpos hq0 hr0, by
      rw [Prod.fst_add, map_add, LinearMap.add_apply, hq, hr, Rat.cast_add]⟩

/-- Descent: a nonzero positive weight is simple or lowers by a multiple of a simple one. -/
theorem exists_descent {a : L × ℤ} (ha : IsPositiveWeight V h f a) (h0 : a.1 ≠ 0)
    (hs : ¬IsSimpleWeight V h f a) :
    ∃ q, IsSimpleWeight V h f q ∧ ∃ n : ℕ,
      2 * killingForm K L a.1 q.1 = n * killingForm K L q.1 q.1 ∧
        IsPositiveWeight V h f (a - n • q) ∧ (a - n • q).1 ≠ 0 ∧ f (a - n • q) < f a := by
  have hT := hf.torus
  obtain ⟨r, hr, hra⟩ := hT.exists_killingForm_self ha.1 h0
  obtain ⟨q, hq, hqa⟩ : ∃ q, IsSimpleWeight V h f q ∧
      ∀ p : ℚ, killingForm K L q.1 a.1 = p → 0 < p := by
    by_contra! hcon
    obtain ⟨p, hp0, hp⟩ := hf.exists_rat_nonpos_of_simple (x := a.1) (fun b hb ↦ by
      obtain ⟨p, hp, hp0⟩ := hcon b hb
      exact ⟨p, hp0, hp⟩) ha
    have : r = p := by exact_mod_cast hra.symm.trans hp
    linarith
  obtain ⟨rq, hrq, hq2⟩ := hT.exists_killingForm_self hq.2.1.1 hq.1
  obtain ⟨c, hc⟩ := hT.exists_int_killingForm hq.2.1.1 hq.1 ha.1
  have hcpos : 0 < c := by
    have h1 := hqa (c * rq / 2) (by
      push_cast
      rw [← hq2, ← hc, LieModule.traceForm_comm]
      ring)
    have : (0 : ℚ) < c := by
      by_contra! hneg
      nlinarith
    exact_mod_cast this
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = n := ⟨c.toNat, (Int.toNat_of_nonneg hcpos.le).symm⟩
  rw [Int.cast_natCast] at hc
  have hn : 0 < n := by exact_mod_cast hcpos
  have hsub : ∀ k : ℕ, k ≤ n → IsLoopWeight V h (a - k • q).1 (a - k • q).2 := fun k hk ↦ by
    simpa using hT.isLoopWeight_sub hq.2.1.1 hq.1 ha.1 hc hk
  have hnorm : killingForm K L (a - n • q).1 (a - n • q).1 = killingForm K L a.1 a.1 := by
    simp only [Prod.fst_sub, Prod.smul_fst, map_sub, map_nsmul, LinearMap.sub_apply,
      LinearMap.smul_apply, nsmul_eq_mul, LieModule.traceForm_comm K L L q.1 a.1]
    linear_combination -(n : K) * hc
  have hne : (a - n • q).1 ≠ 0 := fun e ↦ by
    rw [e, map_zero, hra] at hnorm
    exact hr.ne' (by exact_mod_cast hnorm.symm)
  have hql := hq.2.1.2
  have hlt : f (a - n • q) < f a := by
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    have : (0 : ℚ) < n := by exact_mod_cast hn
    nlinarith
  by_cases hdeg : 0 < f (a - n • q)
  · exact ⟨q, hq, n, hc, ⟨hsub n le_rfl, hdeg⟩, hne, hlt⟩
  exfalso
  classical
  have hex : ∃ i : ℕ, f (a - i • q) ≤ 0 := ⟨n, not_lt.1 hdeg⟩
  set i := Nat.find hex with hi
  have hin : i ≤ n := Nat.find_min' hex (not_lt.1 hdeg)
  have hi0 : i ≠ 0 := fun e ↦ by
    have := Nat.find_spec hex
    rw [← hi, e, zero_smul, sub_zero] at this
    exact absurd ha.2 (not_lt.2 this)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  have hb : IsPositiveWeight V h f (a - k • q) :=
    ⟨hsub k (by omega), not_le.1 (Nat.find_min hex (show k < i by omega))⟩
  have hx := hsub i hin
  rcases (Nat.find_spec hex).lt_or_eq with hlt' | heq
  · refine hq.2.2 _ (-(a - i • q)) hb ⟨hT.isLoopWeight_neg hx, ?_⟩ ?_
    · rw [map_neg]; exact neg_pos.2 hlt'
    · rw [hk, Nat.succ_eq_add_one, add_smul, one_smul]; abel
  · have ht := sub_eq_zero.1 (hf.eq_zero_of_apply_eq_zero hx heq)
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · have h1 : i = 1 := by omega
      rw [h1, one_smul] at ht
      exact hs (ht ▸ hq)
    · refine ha.1.2 ?_
      rw [ht]
      simpa using hT.loopWeight_smul_eq_bot hq.2.1.1 hq.1 h2

/-- To prove a statement for the nonzero positive weights it suffices to prove it for the simple
ones and along descents. -/
theorem induction_positive {p : L × ℤ → Prop} (hp : ∀ q, IsSimpleWeight V h f q → p q)
    (hstep : ∀ a q, ∀ n : ℕ, IsPositiveWeight V h f a → IsSimpleWeight V h f q →
      2 * killingForm K L a.1 q.1 = n * killingForm K L q.1 q.1 →
      IsPositiveWeight V h f (a - n • q) → (a - n • q).1 ≠ 0 → p (a - n • q) → p a)
    {a : L × ℤ} (ha : IsPositiveWeight V h f a) (h0 : a.1 ≠ 0) : p a := by
  obtain ⟨n, hn⟩ := hf.exists_nat ha
  induction n using Nat.strong_induction_on generalizing a with
  | _ N ih =>
    by_cases hs : IsSimpleWeight V h f a
    · exact hp a hs
    obtain ⟨q, hq, n, hc, hpos, hne, hlt⟩ := hf.exists_descent ha h0 hs
    obtain ⟨k, hk⟩ := hf.exists_nat hpos
    rw [hk, hn] at hlt
    exact hstep a q n ha hq hc hpos hne (ih k (by exact_mod_cast hlt) hpos hne hk)

omit [CharZero K] in
/-- Some weight is nonzero. -/
theorem exists_isLoopWeight_ne_zero : ∃ t n, IsLoopWeight V h t n ∧ t ≠ 0 := by
  by_contra! hcon
  obtain ⟨x, hx, hx0⟩ := hf.exists_ne_zero
  refine hx0 (hf.torus.eq_zero_of_forall_killingForm hx fun y _ ↦ ?_)
  suffices toEnd K L L x = 0 by
    rw [LieModule.traceForm_apply_apply, this, LinearMap.zero_comp, map_zero]
  refine LinearMap.ext fun v ↦ ?_
  rw [toEnd_apply_apply, LinearMap.zero_apply]
  induction v using hf.torus.induction_loopWeight with
  | h0 => simp
  | hadd u w h1 h2 => simp [lie_add, h1, h2]
  | hp t ht n v hv =>
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    rw [(mem_loopWeight.1 hv).2 x hx, hcon t n (isLoopWeight_of_mem ht hv hv0)]
    simp

/-- There is a simple weight. -/
theorem exists_isSimpleWeight : ∃ q, IsSimpleWeight V h f q := by
  obtain ⟨t, n, ht, ht0⟩ := hf.exists_isLoopWeight_ne_zero
  obtain ⟨m, -, hm⟩ := hf.exists_isPositiveWeight ht ht0
  exact hf.induction_positive (p := fun _ ↦ ∃ q, IsSimpleWeight V h f q) (fun q hq ↦ ⟨q, hq⟩)
    (fun _ q _ _ hq _ _ _ _ ↦ ⟨q, hq⟩) hm ht0

/-- A subalgebra containing the simple weight spaces contains the spaces of the nonzero weights. -/
theorem loopWeight_le_of_simple_le {A : LieSubalgebra K L}
    (hA : ∀ q, IsSimpleWeight V h f q → loopWeight V h q.1 q.2 ≤ A.toSubmodule)
    (ht : IsLoopWeight V h t n) (ht0 : t ≠ 0) : loopWeight V h t n ≤ A.toSubmodule := by
  obtain ⟨m, hm, hpos⟩ := hf.exists_isPositiveWeight ht ht0
  rw [← hf.torus.loopWeight_eq_of_dvd hm]
  refine hf.induction_positive (a := (t, m))
    (p := fun a ↦ loopWeight V h a.1 a.2 ≤ A.toSubmodule) hA ?_ hpos ht0
  intro a q n _ hq hc _ _ ih
  obtain ⟨e, he, he0⟩ := hq.2.1.1.exists_mem
  obtain ⟨d, hd, hsl⟩ := hf.torus.exists_isSl2Triple hq.2.1.1 hq.1 he he0
  refine (hf.torus.loopWeight_le_map hq.2.1.1 hq.1 hsl he hd hc).trans ?_
  rintro _ ⟨w, hw, rfl⟩
  exact Module.End.pow_apply_mem_of_forall_mem n (fun u hu ↦ A.lie_mem (hA q hq he) hu) w
    (ih (by simpa using hw))

end Killing

variable [IsSimple K L] [CharZero K]

/-- A subalgebra containing the simple weight spaces is everything. -/
theorem eq_top_of_simple_le {A : LieSubalgebra K L}
    (hA : ∀ q, IsSimpleWeight V h f q → loopWeight V h q.1 q.2 ≤ A.toSubmodule) : A = ⊤ := by
  set G : Set L := {v | ∃ t n, IsLoopWeight V h t n ∧ t ≠ 0 ∧ v ∈ loopWeight V h t n} with hG
  set R : LieSubalgebra K L := LieSubalgebra.lieSpan K L G with hR
  have hRA : R ≤ A := LieSubalgebra.lieSpan_le.2 fun v ⟨t, n, ht, ht0, hv⟩ ↦
    hf.loopWeight_le_of_simple_le hA ht ht0 hv
  have hideal : ∀ x y : L, y ∈ R → ⁅x, y⁆ ∈ R := by
    intro x
    induction x using hf.torus.induction_loopWeight with
    | h0 => simp
    | hadd u w h1 h2 => intro y hy; rw [add_lie]; exact add_mem (h1 y hy) (h2 y hy)
    | hp s hs i u hu =>
      intro y hy
      induction hy using LieSubalgebra.lieSpan_induction with
      | mem v hv =>
        obtain ⟨t, n, ht, ht0, hv'⟩ := hv
        by_cases hs0 : s = 0
        · subst hs0
          rcases eq_or_ne ⁅u, v⁆ 0 with e | e
          · rw [e]; exact zero_mem _
          · have hm := hf.torus.lie_mem_loopWeight hu hv'
            rw [zero_add] at hm
            exact LieSubalgebra.subset_lieSpan ⟨t, i + n, isLoopWeight_of_mem ht.1 hm e, ht0, hm⟩
        · rcases eq_or_ne u 0 with rfl | hu0
          · simp
          · exact R.lie_mem (LieSubalgebra.subset_lieSpan
              ⟨s, i, isLoopWeight_of_mem hs hu hu0, hs0, hu⟩) (LieSubalgebra.subset_lieSpan
                ⟨t, n, ht, ht0, hv'⟩)
      | zero => simp
      | add v w _ _ h1 h2 => rw [lie_add]; exact add_mem h1 h2
      | smul c v _ h1 => rw [lie_smul]; exact R.smul_mem c h1
      | lie v w hv hw h1 h2 =>
        rw [leibniz_lie]
        exact add_mem (R.lie_mem h1 hw) (R.lie_mem hv h2)
  let I : LieIdeal K L := { R.toSubmodule with lie_mem := fun {x y} hy ↦ hideal x y hy }
  have hI : I = ⊤ := (IsSimple.eq_bot_or_eq_top I).resolve_left fun e ↦ by
    obtain ⟨t, n, ht, ht0⟩ := hf.exists_isLoopWeight_ne_zero
    obtain ⟨v, hv, hv0⟩ := ht.exists_mem
    have : v ∈ I := LieSubalgebra.subset_lieSpan ⟨t, n, ht, ht0, hv⟩
    exact hv0 (by simpa [e] using this)
  exact eq_top_iff.2 fun x _ ↦ hRA (show x ∈ I from hI ▸ LieSubmodule.mem_top x)

/-- The simple weights do not split into orthogonal parts. -/
theorem mem_of_orthogonal {S : Set (L × ℤ)} (hne : S.Nonempty)
    (hS : ∀ a ∈ S, IsSimpleWeight V h f a)
    (horth : ∀ a ∈ S, ∀ b, IsSimpleWeight V h f b → b ∉ S → killingForm K L a.1 b.1 = 0)
    {b : L × ℤ} (hb : IsSimpleWeight V h f b) : b ∈ S := by
  by_contra hbS
  have hT := hf.torus
  set G : Set L := {v | ∃ a ∈ S, v ∈ loopWeight V h a.1 a.2} with hG
  set A := LieSubalgebra.lieSpan K L G with hAdef
  have hzero : ∀ q, IsSimpleWeight V h f q → q ∉ S → ∀ w ∈ loopWeight V h q.1 q.2, ∀ y ∈ A,
      ⁅w, y⁆ = 0 := by
    intro q hq hqS w hw y hy
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem u hu =>
      obtain ⟨a, haS, hu'⟩ := hu
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      have ha := hS a haS
      obtain ⟨d, hd, hsl⟩ := hT.exists_isSl2Triple ha.2.1.1 ha.1 hu' hu0
      rw [← lie_skew, IsLoopTorus.lie_eq_zero_of_lie_eq_zero ha.2.1.1.1 hsl hw
        (by rw [LieModule.traceForm_comm]; exact horth a haS q hq hqS), neg_zero]
      by_contra h0
      have hm := hT.lie_mem_loopWeight hd hw
      rw [neg_add_eq_sub, neg_add_eq_sub] at hm
      exact hf.not_isLoopWeight_sub ha hq (fun e ↦ hqS (e ▸ haS))
        (isLoopWeight_of_mem (sub_mem hq.2.1.1.1 ha.2.1.1.1) hm h0)
    | zero => simp
    | add u v _ _ h1 h2 => simp [lie_add, h1, h2]
    | smul c u _ h1 => simp [lie_smul, h1]
    | lie u v _ _ h1 h2 => simp [leibniz_lie w u v, h1, h2]
  let M : LieSubalgebra K L :=
    { carrier := {x | ∀ y ∈ A, ⁅x, y⁆ ∈ A}
      add_mem' := fun hx hx' y hy ↦ by rw [add_lie]; exact add_mem (hx y hy) (hx' y hy)
      zero_mem' := fun y _ ↦ by simp
      smul_mem' := fun c x hx y hy ↦ by rw [smul_lie]; exact A.smul_mem c (hx y hy)
      lie_mem' := fun {x x'} hx hx' y hy ↦ by
        rw [lie_lie]; exact sub_mem (hx _ (hx' y hy)) (hx' _ (hx y hy)) }
  have hM : M = ⊤ := hf.eq_top_of_simple_le fun q hq w hw y hy ↦ by
    by_cases hqS : q ∈ S
    · exact A.lie_mem (LieSubalgebra.subset_lieSpan ⟨q, hqS, hw⟩) hy
    · rw [hzero q hq hqS w hw y hy]; exact zero_mem _
  let I : LieIdeal K L :=
    { A.toSubmodule with lie_mem := fun {x y} hy ↦ (hM ▸ LieSubalgebra.mem_top x : x ∈ M) y hy }
  have hI : I = ⊤ := (IsSimple.eq_bot_or_eq_top I).resolve_left fun e ↦ by
    obtain ⟨a, haS⟩ := hne
    obtain ⟨v, hv, hv0⟩ := (hS a haS).2.1.1.exists_mem
    have : v ∈ I := LieSubalgebra.subset_lieSpan ⟨a, haS, hv⟩
    exact hv0 (by simpa [e] using this)
  obtain ⟨w, hw, hw0⟩ := hb.2.1.1.exists_mem
  have hgen : LieSubalgebra.lieSpan K L (Set.univ : Set L) = ⊤ :=
    eq_top_iff.2 fun x _ ↦ LieSubalgebra.subset_lieSpan (Set.mem_univ x)
  refine hw0 (eq_zero_of_lieSpan_eq_top hgen fun y _ ↦ ?_)
  rw [← lie_skew, hzero b hb hbS w hw y (show y ∈ I from hI ▸ LieSubmodule.mem_top y), neg_zero]

end IsWeightOrder

end LieAlgebra
