/-
The spectral idempotents of the last Jucys–Murphy element on the Hecke parts.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Ideal
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Lagrange

/-!
# The Hecke part and its spectral idempotents

On the Hecke part of a vertex `a` the Jucys–Murphy element of the last strand is semisimple, with
the eigenvalues of the edges to the neighbours that do not occur two levels below.

## Main definitions

* `TubaWenzl.Tower.Branching.crossing`: the crossing between the edges from one vertex.
* `TubaWenzl.Tower.Branching.upper`: the spectral idempotent of an edge.

## Main results

* `TubaWenzl.Tower.Branching.crossing_relations`: the exchange relations on the Hecke parts.
* `TubaWenzl.Tower.Branching.aeval_mul_hecke_congr`: only the values at the eigenvalues count.
-/

open Filter Polynomial

namespace TubaWenzl

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)]

namespace Tower

variable (T : Tower P A)

/-- A polynomial in a Jucys–Murphy element commutes with the level below. -/
theorem commute_aeval_jm (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) (n : ℕ) (h : k[X])
    (x : A n) : Commute (aeval (T.jm n) h) (T.incl n x) :=
  (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton k _)
    (T.commute_jm_incl (T.genHom_surjective_of_isGenerated hgen hnd.1.surjective n) x).symm).symm

namespace Branching

variable {T} {Γ : WalkRule P} {n : ℕ} {C : T.Corners Γ n} {C' : T.Corners Γ (n + 1)}
  (B : Branching C C')

open Classical in
/-- The neighbours that do not occur at the level `n`. -/
noncomputable def upNbr (Γ : WalkRule P) (n : ℕ) (a : Γ.V) : Finset Γ.V :=
  (Γ.nbr a).filter fun b => ¬Γ.AtLevel n b

/-- The new neighbours are the neighbours that do not occur at the level `n`. -/
theorem mem_upNbr {a b : Γ.V} :
    b ∈ upNbr Γ n a ↔ b ∈ Γ.nbr a ∧ ¬Γ.AtLevel n b := by simp [upNbr]

open Classical in
/-- The two sorts of neighbours make up all of them. -/
theorem sum_lowNbr_add_sum_upNbr {M : Type*} [AddCommMonoid M] (a : Γ.V) (f : Γ.V → M) :
    ∑ b ∈ lowNbr Γ n a, f b + ∑ b ∈ upNbr Γ n a, f b = ∑ b ∈ Γ.nbr a, f b :=
  Finset.sum_filter_add_sum_filter_not _ _ _

/-- Neighbours that do not occur two levels below ascend. -/
theorem deg_of_mem_upNbr {a b : Γ.V} (ha : Γ.AtLevel (n + 1) a) (hb : b ∈ upNbr Γ n a) :
    b ∈ Γ.nbr a ∧ Γ.deg b = n + 2 ∧ Γ.deg a = n + 1 := by
  obtain ⟨h1, h2⟩ := mem_upNbr.1 hb
  obtain ⟨hle, hpar⟩ := ha
  rcases Γ.deg_nbr h1 with h | h
  · rcases Nat.lt_or_ge (Γ.deg a) (n + 1) with h3 | h3
    · exact absurd ⟨by omega, by omega⟩ h2
    · exact ⟨h1, by omega, by omega⟩
  · exact absurd ⟨by omega, by omega⟩ h2

/-- Different ascending edges have different eigenvalues. -/
theorem val_injOn_upNbr {a : Γ.V} (ha : Γ.AtLevel (n + 1) a) :
    Set.InjOn (Γ.val a) (upNbr Γ n a : Set Γ.V) := by
  intro b hb c hc h
  obtain ⟨b1, b2, b3⟩ := deg_of_mem_upNbr ha hb
  obtain ⟨c1, c2, -⟩ := deg_of_mem_upNbr ha hc
  exact Γ.val_injOn b1 c1 (by omega) (by omega) h

/-- The expectation of a range idempotent. -/
theorem cond_range {a ν : Γ.V} (hν : ν ∈ lowNbr Γ n a) :
    T.cond (n + 1) (B.range a ν) = (Γ.D ν / Γ.D a) • C'.unit a := by
  obtain ⟨h1, h2⟩ := mem_lowNbr.1 hν
  rw [B.range_eq, map_smul, T.cond_mul_right, T.cond_mul_left, T.cond_e, mul_one,
    B.v_mul_u h2 (Γ.mem_nbr_symm h1)]

/-- **The moments of the Jucys–Murphy element on the Hecke part.** -/
theorem cond_aeval_mul_hecke [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate)
    {a : Γ.V} (ha : Γ.AtLevel (n + 1) a) (h : k[X]) :
    T.cond (n + 1) (aeval (T.jm (n + 1)) h * B.hecke a) =
      ∑ b ∈ upNbr Γ n a, h.eval (Γ.val a b) • ((Γ.D b / Γ.D a) • C'.unit a) := by
  have := T.moduleFinite_of_isGenerated hgen hnd.1.surjective (n + 2)
  refine apply_aeval_eq_of_resolvent (T.jm (n + 1))
    (T.cond (n + 1) ∘ₗ LinearMap.mulRight k (B.hecke a)) (upNbr Γ n a) _ _ ?_ h
  have hne : ∀ᶠ u : k in cofinite, ∀ c ∈ Γ.nbr a, u - Γ.val a c ≠ 0 :=
    (((Γ.nbr a).finite_toSet.image (Γ.val a)).eventually_cofinite_notMem).mono fun u hu c hc h0 =>
      hu ⟨c, hc, (sub_eq_zero.1 h0).symm⟩
  filter_upwards [C'.cond_gen ha, hne] with u hgen' hne R hR hR₂
  have e1 : T.cond (n + 1) (R * T.incl (n + 1) (C'.unit a)) =
      ∑ b ∈ Γ.nbr a, (u - Γ.val a b)⁻¹ • ((Γ.D b / Γ.D a) • C'.unit a) := by
    rw [T.cond_mul_right, hgen' R hR hR₂, WalkRule.gen, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [smul_smul, ← div_div, inv_mul_eq_div]
  have e2 : ∀ ν ∈ lowNbr Γ n a, T.cond (n + 1) (R * B.range a ν) =
      (u - Γ.val a ν)⁻¹ • ((Γ.D ν / Γ.D a) • C'.unit a) := fun ν hν => by
    rw [resolvent_mul_eq hR (B.jm_mul_range hgen hnd hν).1 (hne ν (mem_lowNbr.1 hν).1), map_smul,
      B.cond_range hν]
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, hecke, mul_sub, map_sub, e1, Finset.mul_sum,
    map_sum, Finset.sum_congr rfl e2, sub_eq_iff_eq_add', sum_lowNbr_add_sum_upNbr]

/-- The crossing between the edges from `a` and `a'` to one vertex. -/
def crossing (ν a a' : Γ.V) : A (n + 2) :=
  T.incl (n + 1) (B.v ν a) * (T.g n : A (n + 2)) * T.incl (n + 1) (B.u ν a')

/-- The product of the two edges from one vertex to `a` and `a'`, on the Hecke parts. -/
theorem hecke_mul_v_mul_u {ν a a' : Γ.V} (hν : Γ.AtLevel n ν) (ha : a ∈ Γ.nbr ν)
    (ha' : a' ∈ Γ.nbr ν) [Decidable (a = a')] :
    B.hecke a * T.incl (n + 1) (B.v ν a * B.u ν a') =
      if a = a' then B.hecke a else 0 := by
  split_ifs with h
  · subst h
    rw [B.v_mul_u hν ha, (B.unit_mul_hecke (hν.succ ha)).2]
  · rw [← B.unit_mul_v hν ha, ← B.u_mul_unit hν ha', ← mul_assoc _ (B.u ν a'),
      mul_assoc (C'.unit a), C'.corner_ne (hν.succ ha) (hν.succ ha') h, map_zero, mul_zero]

/-- **The exchange relations on the Hecke parts.** -/
theorem crossing_relations (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) {ν a a' : Γ.V}
    (hν : Γ.AtLevel n ν) (ha : a ∈ Γ.nbr ν) (ha' : a' ∈ Γ.nbr ν) [Decidable (a = a')] :
    Γ.val ν a • (B.hecke a * B.crossing ν a a' * B.hecke a') =
        B.hecke a * B.crossing ν a a' * B.hecke a' * T.jm (n + 1) -
          (if a = a' then (1 + P.eta • T.jm (n + 1)) * B.hecke a else 0) ∧
      Γ.val ν a' • (B.hecke a * B.crossing ν a a' * B.hecke a') =
        T.jm (n + 1) * (B.hecke a * B.crossing ν a a' * B.hecke a') -
          (if a = a' then (1 + P.eta • T.jm (n + 1)) * B.hecke a else 0) := by
  set z := B.hecke a with hz
  set z' := B.hecke a'
  set y := T.jm (n + 1)
  set V := T.incl (n + 1) (B.v ν a) with hV
  set U := T.incl (n + 1) (B.u ν a') with hU
  set g := (T.g n : A (n + 2))
  set L := 1 + P.eta • y
  have hyi : ∀ x : A (n + 1), Commute y (T.incl (n + 1) x) := fun x =>
    T.commute_jm_incl (T.genHom_surjective_of_isGenerated hgen hnd.1.surjective (n + 1)) x
  have hyz : Commute y z := B.commute_jm_hecke hgen hnd a
  have hyz' : Commute y z' := B.commute_jm_hecke hgen hnd a'
  have hL : ∀ {x : A (n + 2)}, Commute y x → Commute L x := fun h =>
    (Commute.one_left _).add_left (h.smul_left _)
  have hδ : z * V * L * U * z' = if a = a' then L * z else 0 := by
    rw [mul_assoc (z * V), (hL (hyi _)).eq, ← mul_assoc, mul_assoc z]
    simp only [V, ← map_mul]
    rw [B.hecke_mul_v_mul_u hν ha ha']
    split_ifs with h
    · subst h
      rw [← (hL hyz).eq, mul_assoc, B.hecke_mul_self hnd (hν.succ ha)]
    · rw [zero_mul, zero_mul]
  have hz0 : ∀ x : A (n + 1), z * (T.incl (n + 1) x * T.e n) = 0 :=
    B.hecke_mul_incl_mul_e hnd (hν.succ ha)
  rw [crossing, ← hV, ← hU]
  constructor
  · calc Γ.val ν a • (z * (V * g * U) * z') = z * (T.incl (n + 1) (B.v ν a * T.jm n) * g * U) * z'
      := by
          rw [B.v_mul_jm hν ha, map_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
            smul_mul_assoc]
      _ = z * V * (T.incl (n + 1) (T.jm n) * g) * U * z' := by
          rw [map_mul]; simp only [mul_assoc, V]
      _ = z * V * g * (y * U) * z' - z * V * L * U * z' +
          z * (V * T.e n) * T.incl (n + 1) (1 + P.eta • T.conjJm n) * U * z' := by
          rw [T.jm_mul_g]
          simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, L, g, y]
      _ = _ := by
          rw [hz0, zero_mul, zero_mul, zero_mul, add_zero, hδ, (hyi _).eq]
          simp only [← mul_assoc, U, g]
          rw [mul_assoc _ y z', hyz'.eq, ← mul_assoc]
  · calc Γ.val ν a' • (z * (V * g * U) * z') = z * (V * g * T.incl (n + 1) (T.jm n * B.u ν a')) * z'
      := by
          rw [B.jm_mul_u hν ha', map_smul, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
      _ = z * V * (g * T.incl (n + 1) (T.jm n)) * U * z' := by
          rw [map_mul]; simp only [mul_assoc, U]
      _ = z * (V * y) * g * U * z' - z * V * L * U * z' +
          z * (T.incl (n + 1) (B.v ν a * (1 + P.eta • T.conjJm n)) * T.e n) * U * z' := by
          rw [T.g_mul_jm, map_mul]
          simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, L, g, y, V]
      _ = _ := by
          rw [hz0, zero_mul, zero_mul, add_zero, hδ, hV, ← (hyi _).eq, ← mul_assoc z, ← hyz.eq]
          simp only [← mul_assoc, g]

/-- On the Hecke part of one vertex the crossing is a polynomial in the Jucys–Murphy element. -/
theorem exists_crossing_eq_aeval (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) {ν a : Γ.V}
    (hν : Γ.AtLevel n ν) (ha : a ∈ Γ.nbr ν) :
    ∃ f : k[X], B.hecke a * B.crossing ν a a * B.hecke a =
      aeval (T.jm (n + 1)) f * B.hecke a := by
  classical
  have ha1 := hν.succ ha
  set z := B.hecke a
  set y := T.jm (n + 1)
  set K := z * B.crossing ν a a * z
  set t := Γ.val ν a
  have hK : Γ.val ν a • K = K * y - (1 + P.eta • y) * z := by
    have h := (B.crossing_relations hgen hnd hν ha ha).1
    rwa [if_pos rfl] at h
  have hzy : ∀ h : k[X], Commute (aeval y h) z := fun h =>
    (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton k _)
      (B.commute_jm_hecke hgen hnd a).symm).symm
  have hmul : ∀ h : k[X], K * (aeval y ((X - Polynomial.C t) * h) * z) =
      aeval y ((1 + Polynomial.C P.eta * X) * h) * z := by
    intro h
    have hKt : K * aeval y (X - Polynomial.C t) = aeval y (1 + Polynomial.C P.eta * X) * z := by
      rw [map_sub, map_add, map_one, map_mul, aeval_X, aeval_C, aeval_C, mul_sub,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        smul_one_mul, hK]
      abel
    rw [map_mul, map_mul, mul_assoc _ (aeval y h) z, ← mul_assoc K, hKt, mul_assoc (aeval y _) z,
      ← mul_assoc z,
      ← (hzy h).eq, mul_assoc (aeval y h), B.hecke_mul_self hnd ha1, ← mul_assoc]
  have hinj : ∀ h : k[X], aeval y ((X - Polynomial.C t) * h) * z = 0 → aeval y h * z = 0 := by
    intro h hh
    have e := hmul h
    rw [hh, mul_zero, map_mul, map_add, map_one, map_mul, aeval_X, aeval_C,
      ← Algebra.smul_def, ← coe_jmUnit, mul_assoc] at e
    exact (Units.mul_right_eq_zero _).1 e.symm
  have := T.moduleFinite_of_isGenerated hgen hnd.1.surjective (n + 2)
  obtain ⟨p, hp, hp0⟩ := IsIntegral.of_finite k y
  rw [← aeval_def] at hp0
  obtain ⟨p₁, hp₁, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero t
  have hzero : aeval y p₁ * z = 0 := by
    have hall : ∀ j, aeval y ((X - Polynomial.C t) ^ j * p₁) * z = 0 → aeval y p₁ * z = 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => exact fun hj => ih (hinj _ (by rwa [← mul_assoc, ← pow_succ']))
    exact hall (p.rootMultiplicity t) (by rw [← hp₁, hp0, zero_mul])
  have hne : p₁.eval t ≠ 0 := fun h0 => hdvd (dvd_iff_isRoot.2 h0)
  obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (a := t) (p := p₁)
  have hinv : aeval y ((X - Polynomial.C t) * (Polynomial.C (-(p₁.eval t)⁻¹) * g)) * z = z := by
    have e : (X - Polynomial.C t) * (Polynomial.C (-(p₁.eval t)⁻¹) * g) = 1 + Polynomial.C
      (-(p₁.eval t)⁻¹) * p₁ := by
      rw [mul_left_comm, ← hg, mul_sub, ← C_mul,
        show -(p₁.eval t)⁻¹ * p₁.eval t = -1 by field_simp]
      simp only [map_neg, map_one]
      ring
    rw [e, map_add, map_one, add_mul, one_mul, map_mul, mul_assoc, hzero, mul_zero, add_zero]
  refine ⟨(1 + Polynomial.C P.eta * X) * (Polynomial.C (-(p₁.eval t)⁻¹) * g), ?_⟩
  rw [← hmul, hinv, mul_assoc _ z z, B.hecke_mul_self hnd ha1]

/-- **Only the values at the eigenvalues count.** -/
theorem aeval_mul_hecke_eq_zero [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate)
    {a : Γ.V} (ha : Γ.AtLevel (n + 1) a) {h : k[X]}
    (hh : ∀ b ∈ upNbr Γ n a, h.eval (Γ.val a b) = 0) :
    aeval (T.jm (n + 1)) h * B.hecke a = 0 := by
  set y := T.jm (n + 1)
  set z := B.hecke a
  set X₀ := aeval y h * z with hX₀
  have hzero : ∀ f : k[X], T.cond (n + 1) (aeval y (h * f) * z) = 0 := fun f => by
    rw [B.cond_aeval_mul_hecke hgen hnd ha]
    exact Finset.sum_eq_zero fun b hb => by rw [eval_mul, hh b hb, zero_mul, zero_smul]
  have hzy : ∀ f : k[X], Commute (aeval y f) z := fun f =>
    (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton k _)
      (B.commute_jm_hecke hgen hnd a).symm).symm
  have hzz := B.hecke_mul_self hnd ha
  set I := T.incl (n + 1) (C'.unit a)
  have hXI : X₀ * I = X₀ ∧ I * X₀ = X₀ := by
    constructor
    · rw [hX₀, mul_assoc, (B.unit_mul_hecke ha).2]
    · rw [hX₀, ← mul_assoc, ← (T.commute_aeval_jm hgen hnd (n + 1) h _).eq, mul_assoc,
        (B.unit_mul_hecke ha).1]
  refine hnd.2.2 (n + 2) _ fun c => ?_
  have hc : c ∈ Submodule.span k _ := (hgen.2 n).symm ▸ Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨s, t, rfl | rfl | rfl⟩ := hc
    · show T.trace (n + 1) (T.cond (n + 1) (X₀ * _)) = 0
      rw [← map_mul, T.cond_mul_right, hX₀, ← mul_one h, hzero, zero_mul, map_zero]
    · suffices hkey : ∀ o ∈ Submodule.span k
          {x | ∃ a, Γ.AtLevel n a ∧ ∃ y z, x = y * C.unit a * z},
          T.trace (n + 2) (X₀ * (T.incl (n + 1) (C'.unit a * s * T.incl n o) *
            (T.g n : A (n + 2)) * T.incl (n + 1) (t * C'.unit a))) = 0 by
        have e := hkey 1 C.one_mem
        rw [map_one, mul_one, map_mul (T.incl (n + 1)), map_mul (T.incl (n + 1))] at e
        simp only [← mul_assoc, I, hXI.1] at e
        rw [hnd.2.1 (n + 2) _ I, ← mul_assoc, ← mul_assoc, ← mul_assoc, hXI.2] at e
        rw [← mul_assoc, ← mul_assoc]
        exact e
      intro o ho
      induction ho using Submodule.span_induction with
      | mem o ho =>
        obtain ⟨ν, hν, p, q, rfl⟩ := ho
        have e : T.incl (n + 1) (C'.unit a * s * T.incl n (p * C.unit ν * q)) *
            (T.g n : A (n + 2)) * T.incl (n + 1) (t * C'.unit a) =
            T.incl (n + 1) (C'.unit a * (s * T.incl n p) * T.incl n (C.unit ν)) *
              (T.g n : A (n + 2)) *
                T.incl (n + 1) (T.incl n (C.unit ν) * (T.incl n q * t) * C'.unit a) := by
          conv_lhs => rw [← C.mul_self hν]
          simp only [map_mul, ← mul_assoc]
          rw [mul_assoc _ _ (T.g n : A (n + 2)), ← (T.commute_g n q).eq, ← mul_assoc,
            mul_assoc _ _ (T.g n : A (n + 2)), ← (T.commute_g n (C.unit ν)).eq, ← mul_assoc]
        rw [e]
        by_cases hb : a ∈ Γ.nbr ν
        swap
        · rw [(B.exists_eq_smul_v hν ha _).2 hb]
          simp
        obtain ⟨l, hl⟩ := (B.exists_eq_smul_v hν ha (s * T.incl n p)).1 hb
        obtain ⟨l', hl'⟩ := (B.exists_eq_smul_u hν ha (T.incl n q * t)).1 hb
        obtain ⟨f, hf⟩ := B.exists_crossing_eq_aeval hgen hnd hν hb
        have e' : T.trace (n + 2) (X₀ * B.crossing ν a a) = 0 := by
          have e1 : X₀ = z * (aeval y h * z) := by
            rw [hX₀, ← mul_assoc, ← (hzy h).eq, mul_assoc, hzz]
          rw [e1, mul_assoc, hnd.2.1, mul_assoc, mul_assoc]
          have e2 : aeval y h * (z * (B.crossing ν a a * z)) = aeval y (h * f) * z := by
            rw [← mul_assoc z, hf, ← mul_assoc, map_mul]
          rw [e2]
          show T.trace (n + 1) (T.cond (n + 1) _) = 0
          rw [hzero, map_zero]
        rw [hl, hl', map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, mul_smul_comm, map_smul, map_smul, ← crossing, e', smul_zero, smul_zero]
      | zero => simp
      | add o o' _ _ ho ho' =>
        simp only [map_add, add_mul, mul_add, ho, ho', add_zero]
      | smul r o _ ho => simp only [map_smul, smul_mul_assoc, mul_smul_comm, ho, smul_zero]
    · rw [hX₀, ← mul_assoc, mul_assoc (aeval y h) z, B.hecke_mul_incl_mul_e hnd ha, mul_zero,
        zero_mul, map_zero]
  | zero => simp
  | add c d _ _ hc hd => rw [mul_add, map_add, hc, hd, add_zero]
  | smul r c _ hc => rw [mul_smul_comm, map_smul, hc, smul_zero]

/-- Polynomials with the same values at the eigenvalues agree on the Hecke part. -/
theorem aeval_mul_hecke_congr [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate)
    {a : Γ.V} (ha : Γ.AtLevel (n + 1) a) {f h : k[X]}
    (hfh : ∀ b ∈ upNbr Γ n a, f.eval (Γ.val a b) = h.eval (Γ.val a b)) :
    aeval (T.jm (n + 1)) f * B.hecke a = aeval (T.jm (n + 1)) h * B.hecke a := by
  rw [← sub_eq_zero, ← sub_mul, ← map_sub]
  exact B.aeval_mul_hecke_eq_zero hgen hnd ha fun b hb => by rw [eval_sub, hfh b hb, sub_self]

open Classical in
/-- The spectral idempotent of an edge to a neighbour that does not occur two levels below. -/
noncomputable def upper (a b : Γ.V) : A (n + 2) :=
  aeval (T.jm (n + 1)) (Lagrange.basis (upNbr Γ n a) (Γ.val a) b) * B.hecke a

open Classical in
/-- The properties of the spectral idempotents of one vertex. -/
theorem aeval_mul_upper [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate)
    {a b : Γ.V} (ha : Γ.AtLevel (n + 1) a) (hb : b ∈ upNbr Γ n a) (f : k[X]) :
    aeval (T.jm (n + 1)) f * B.upper a b = f.eval (Γ.val a b) • B.upper a b := by
  rw [upper, ← mul_assoc, ← map_mul, ← smul_mul_assoc, ← map_smul]
  refine B.aeval_mul_hecke_congr hgen hnd ha fun c hc => ?_
  rcases eq_or_ne c b with rfl | hcb
  · rw [eval_mul, eval_smul, smul_eq_mul]
  · rw [eval_mul, eval_smul, Lagrange.eval_basis_of_ne hcb.symm hc, mul_zero, smul_zero]

/-- A spectral idempotent commutes with the Jucys–Murphy element, which acts by the eigenvalue. -/
theorem jm_mul_upper [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate)
    {a b : Γ.V} (ha : Γ.AtLevel (n + 1) a) (hb : b ∈ upNbr Γ n a) :
    T.jm (n + 1) * B.upper a b = Γ.val a b • B.upper a b ∧
      B.upper a b * T.jm (n + 1) = Γ.val a b • B.upper a b := by
  classical
  have h : T.jm (n + 1) * B.upper a b = Γ.val a b • B.upper a b := by
    simpa using B.aeval_mul_upper hgen hnd ha hb X
  refine ⟨h, ?_⟩
  rw [← h]
  exact ((Algebra.commute_of_mem_adjoin_self (aeval_mem_adjoin_singleton k _)).mul_right
    (B.commute_jm_hecke hgen hnd a)).symm.eq

open Classical in
/-- The spectral idempotents lie under the Hecke part and the idempotent of their vertex. -/
theorem unit_mul_upper (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) {a : Γ.V}
    (ha : Γ.AtLevel (n + 1) a) (b : Γ.V) :
    T.incl (n + 1) (C'.unit a) * B.upper a b = B.upper a b ∧
      B.upper a b * T.incl (n + 1) (C'.unit a) = B.upper a b ∧
      B.hecke a * B.upper a b = B.upper a b ∧ B.upper a b * B.hecke a = B.upper a b := by
  set p := Lagrange.basis (upNbr Γ n a) (Γ.val a) b
  have hp := T.commute_aeval_jm hgen hnd (n + 1) p (C'.unit a)
  have hz : Commute (aeval (T.jm (n + 1)) p) (B.hecke a) :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton k _)
      (B.commute_jm_hecke hgen hnd a).symm).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [upper, ← mul_assoc, ← hp.eq, mul_assoc, (B.unit_mul_hecke ha).1]
  · rw [upper, mul_assoc, (B.unit_mul_hecke ha).2]
  · rw [upper, ← mul_assoc, ← hz.eq, mul_assoc, B.hecke_mul_self hnd ha]
  · rw [upper, mul_assoc, B.hecke_mul_self hnd ha]

open Classical in
/-- The spectral idempotents of one vertex are orthogonal and add up to the Hecke part. -/
theorem upper_mul_upper [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate)
    {a b c : Γ.V} (ha : Γ.AtLevel (n + 1) a) (hc : c ∈ upNbr Γ n a) :
    B.upper a b * B.upper a c = if b = c then B.upper a c else 0 := by
  conv_lhs => arg 1; rw [upper]
  rw [mul_assoc, (B.unit_mul_upper hgen hnd ha c).2.2.1, B.aeval_mul_upper hgen hnd ha hc]
  rcases eq_or_ne b c with rfl | hbc
  · rw [if_pos rfl, Lagrange.eval_basis_self (val_injOn_upNbr ha) hc, one_smul]
  · rw [if_neg hbc, Lagrange.eval_basis_of_ne hbc hc, zero_smul]

/-- The spectral idempotents of one vertex are idempotent. -/
theorem upper_mul_self [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate)
    {a b : Γ.V} (ha : Γ.AtLevel (n + 1) a) (hb : b ∈ upNbr Γ n a) :
    B.upper a b * B.upper a b = B.upper a b := by
  classical
  rw [B.upper_mul_upper hgen hnd ha hb, if_pos rfl]

/-- The spectral idempotents of one vertex add up to its Hecke part. -/
theorem sum_upper [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) {a : Γ.V}
    (ha : Γ.AtLevel (n + 1) a) : ∑ b ∈ upNbr Γ n a, B.upper a b = B.hecke a := by
  classical
  simp only [upper]
  rw [← Finset.sum_mul, ← map_sum]
  conv_rhs => rw [← one_mul (B.hecke a), ← map_one (aeval (R := k) (T.jm (n + 1)))]
  refine B.aeval_mul_hecke_congr hgen hnd ha fun c hc => ?_
  rw [eval_finsetSum, eval_one, Finset.sum_eq_single c]
  · exact Lagrange.eval_basis_self (val_injOn_upNbr ha) hc
  · exact fun b _ hbc => Lagrange.eval_basis_of_ne hbc hc
  · exact fun h => absurd hc h

open Classical in
/-- The expectation of a spectral idempotent. -/
theorem cond_upper [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) {a b : Γ.V}
    (ha : Γ.AtLevel (n + 1) a) (hb : b ∈ upNbr Γ n a) :
    T.cond (n + 1) (B.upper a b) = (Γ.D b / Γ.D a) • C'.unit a := by
  rw [upper, B.cond_aeval_mul_hecke hgen hnd ha, Finset.sum_eq_single b]
  · rw [Lagrange.eval_basis_self (val_injOn_upNbr ha) hb, one_smul]
  · exact fun c hc hcb => by rw [Lagrange.eval_basis_of_ne hcb.symm hc, zero_smul]
  · exact fun h => absurd hb h

/-- The trace of a spectral idempotent is the weight of the vertex. -/
theorem trace_upper [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) {a b : Γ.V}
    (ha : Γ.AtLevel (n + 1) a) (hb : b ∈ upNbr Γ n a) :
    T.trace (n + 2) (B.upper a b) = algebraMap k (A 0) (Γ.D b) := by
  show T.trace (n + 1) (T.cond (n + 1) _) = _
  rw [B.cond_upper hgen hnd ha hb, map_smul, C'.trace_unit ha, Algebra.smul_def, ← map_mul,
    div_mul_cancel₀ _ (Γ.D_ne a)]

end Branching

end Tower

end TubaWenzl
