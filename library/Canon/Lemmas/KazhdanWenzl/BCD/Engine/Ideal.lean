/-
The part of a level in the ideal of the cup over a cap.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Absorption
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Corners

/-!
# The ideal of the cup over a cap, seen from two levels

Given the idempotents of the levels `n` and `n + 1` and the branching between them, a vertex `ν`
of the level `n` has the idempotent `d⁻¹ e ν` at the level `n + 2`, and for an edge from a vertex
`a` of the level `n + 1` to `ν` the range idempotent of the edge lies under that of `a`. What is
left of the idempotent of `a` is the Hecke part of `a`; the ideal of `e` kills it.

## Main definitions

* `TubaWenzl.Tower.Branching.low`: the idempotent of `ν` at the level `n + 2`.
* `TubaWenzl.Tower.Branching.lowU`, `TubaWenzl.Tower.Branching.lowV`: the two elements of an edge.
* `TubaWenzl.Tower.Branching.hecke`: the Hecke part.

## Main results

* `TubaWenzl.Tower.Branching.mul_e_eq_zero`, `TubaWenzl.Tower.Branching.e_mul_eq_zero`: the ideal
  kills the Hecke part.
-/

namespace TubaWenzl

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)]

namespace Tower

variable (T : Tower P A)

/-- A left eigenvector of a Jucys–Murphy element is one of its conjugate. -/
theorem mul_conjJm {n : ℕ} {x : A (n + 1)} {c : k} (hc : 1 + P.eta * c ≠ 0)
    (h : x * T.jm n = c • x) : x * T.conjJm n = P.conj c • x := by
  have e0 : x * (((T.jmUnit n)⁻¹ : (A (n + 1))ˣ) : A (n + 1)) = (1 + P.eta * c)⁻¹ • x := by
    rw [eq_inv_smul_iff₀ hc, ← smul_mul_assoc, show (1 + P.eta * c) • x =
      x * (T.jmUnit n : A (n + 1)) by
        rw [coe_jmUnit, mul_add, mul_one, mul_smul_comm, h]; module, Units.mul_inv_cancel_right]
  rw [conjJm, ← mul_assoc, mul_neg, mul_add, h, mul_smul_comm, mul_one, neg_mul, add_mul,
    smul_mul_assoc, smul_mul_assoc, e0, P.conj_eq, div_eq_inv_mul]
  module

/-- A right eigenvector of a Jucys–Murphy element is one of its conjugate. -/
theorem conjJm_mul {n : ℕ} {x : A (n + 1)} {c : k} (hc : 1 + P.eta * c ≠ 0)
    (h : T.jm n * x = c • x) : T.conjJm n * x = P.conj c • x := by
  have e0 : (((T.jmUnit n)⁻¹ : (A (n + 1))ˣ) : A (n + 1)) * x = (1 + P.eta * c)⁻¹ • x := by
    rw [eq_inv_smul_iff₀ hc, ← mul_smul_comm, show (1 + P.eta * c) • x =
      (T.jmUnit n : A (n + 1)) * x by
        rw [coe_jmUnit, add_mul, one_mul, smul_mul_assoc, h]; module, Units.inv_mul_cancel_left]
  rw [conjJm, mul_assoc, e0, mul_smul_comm, neg_mul, add_mul, smul_mul_assoc, one_mul, h,
    P.conj_eq, div_eq_inv_mul]
  module

namespace Branching

variable {T} {Γ : WalkRule P} {n : ℕ} {C : T.Corners Γ n} {C' : T.Corners Γ (n + 1)}
  (B : Branching C C')

open Classical in
/-- The neighbours that occur at the level `n`. -/
noncomputable def lowNbr (Γ : WalkRule P) (n : ℕ) (a : Γ.V) : Finset Γ.V :=
  (Γ.nbr a).filter (Γ.AtLevel n)

/-- The lower neighbours are the neighbours at level `n`. -/
theorem mem_lowNbr {a b : Γ.V} :
    b ∈ lowNbr Γ n a ↔ b ∈ Γ.nbr a ∧ Γ.AtLevel n b := by simp [lowNbr]

/-- The idempotent two levels up of a vertex of the level `n`. -/
def low (C : T.Corners Γ n) (ν : Γ.V) : A (n + 2) :=
  P.d⁻¹ • (T.e n * T.incl (n + 1) (T.incl n (C.unit ν)))

/-- The element of an edge from the low vertex. -/
def lowU (a ν : Γ.V) : A (n + 2) := T.incl (n + 1) (B.v ν a) * T.e n

/-- The element of an edge to the low vertex. -/
def lowV (a ν : Γ.V) : A (n + 2) :=
  (Γ.D ν / Γ.D a * P.d⁻¹) • (T.e n * T.incl (n + 1) (B.u ν a))

/-- The range idempotent of an edge to a low vertex. -/
def range (a ν : Γ.V) : A (n + 2) := B.lowU a ν * B.lowV a ν

/-- The Hecke part of a vertex. -/
noncomputable def hecke (a : Γ.V) : A (n + 2) :=
  T.incl (n + 1) (C'.unit a) - ∑ ν ∈ lowNbr Γ n a, B.range a ν

/-- The range idempotent of an edge is the cup over the cap between the branching vectors, rescaled.
-/
theorem range_eq (a ν : Γ.V) : B.range a ν = (Γ.D ν / Γ.D a) •
    (T.incl (n + 1) (B.v ν a) * T.e n * T.incl (n + 1) (B.u ν a)) := by
  rw [range, lowU, lowV, mul_smul_comm, ← mul_assoc, mul_assoc (T.incl (n + 1) (B.v ν a)),
    T.e_mul_e, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, inv_mul_cancel₀ P.d_ne,
    mul_one]

/-- The expectation of the product of the elements of two edges below one vertex. -/
theorem cond_u_mul_v (hnd : T.IsNondegenerate) {a ν ν' : Γ.V} (hν : ν ∈ lowNbr Γ n a)
    (hν' : ν' ∈ lowNbr Γ n a) [Decidable (ν = ν')] :
    T.cond n (B.u ν a * B.v ν' a) = if ν = ν' then (Γ.D a / Γ.D ν) • C.unit ν else 0 := by
  obtain ⟨h1, h2⟩ := mem_lowNbr.1 hν
  obtain ⟨h1', h2'⟩ := mem_lowNbr.1 hν'
  have e : C.unit ν * T.cond n (B.u ν a * B.v ν' a) * C.unit ν' =
      T.cond n (B.u ν a * B.v ν' a) := by
    rw [← T.cond_mul_left, ← T.cond_mul_right, ← mul_assoc, B.incl_mul_u h2 (Γ.mem_nbr_symm h1),
      mul_assoc, B.v_mul_incl h2' (Γ.mem_nbr_symm h1')]
  split_ifs with h
  · subst h
    refine C.eq_smul_of_trace hnd h2 e ?_
    show T.trace (n + 1) (B.u ν a * B.v ν a) = _
    rw [hnd.2.1, B.v_mul_u h2 (Γ.mem_nbr_symm h1)]
    exact C'.trace_unit (h2.succ (Γ.mem_nbr_symm h1))
  · rw [← e, C.corner_ne h2 h2' h]

/-- A cup over a cap between two edges below one vertex. -/
theorem e_mul_u_mul_range (hnd : T.IsNondegenerate) {a ν ν' : Γ.V} (hν : ν ∈ lowNbr Γ n a)
    (hν' : ν' ∈ lowNbr Γ n a) [Decidable (ν = ν')] :
    T.e n * T.incl (n + 1) (B.u ν a) * B.range a ν' =
      if ν = ν' then T.e n * T.incl (n + 1) (B.u ν a) else 0 := by
  obtain ⟨h1, h2⟩ := mem_lowNbr.1 hν
  rw [B.range_eq, mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc (T.e n), ← map_mul,
    T.e_mul_mul_e, B.cond_u_mul_v hnd hν hν']
  split_ifs with h
  · subst h
    rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, smul_smul, div_mul_div_comm,
      mul_comm (Γ.D a), div_self (mul_ne_zero (Γ.D_ne _) (Γ.D_ne _)), one_smul,
      ← (T.commute_e n _).eq, mul_assoc, ← map_mul, B.incl_mul_u h2 (Γ.mem_nbr_symm h1)]
  · simp

/-- The mirror image. -/
theorem range_mul_v_mul_e (hnd : T.IsNondegenerate) {a ν ν' : Γ.V} (hν : ν ∈ lowNbr Γ n a)
    (hν' : ν' ∈ lowNbr Γ n a) [Decidable (ν = ν')] :
    B.range a ν * (T.incl (n + 1) (B.v ν' a) * T.e n) =
      if ν = ν' then T.incl (n + 1) (B.v ν' a) * T.e n else 0 := by
  obtain ⟨h1, h2⟩ := mem_lowNbr.1 hν
  rw [B.range_eq, smul_mul_assoc, mul_assoc (T.incl (n + 1) (B.v ν a) * T.e n), ← mul_assoc
    (T.incl (n + 1) (B.u ν a)), ← map_mul, mul_assoc (T.incl (n + 1) (B.v ν a)),
    ← mul_assoc (T.e n), T.e_mul_mul_e, B.cond_u_mul_v hnd hν hν']
  split_ifs with h
  · subst h
    rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, div_mul_div_comm,
      mul_comm (Γ.D a), div_self (mul_ne_zero (Γ.D_ne _) (Γ.D_ne _)), one_smul, ← mul_assoc,
      ← map_mul, B.v_mul_incl h2 (Γ.mem_nbr_symm h1)]
  · simp

/-- The range idempotents lie under their vertex. -/
theorem unit_mul_range {a ν : Γ.V} (hν : ν ∈ lowNbr Γ n a) :
    T.incl (n + 1) (C'.unit a) * B.range a ν = B.range a ν ∧
      B.range a ν * T.incl (n + 1) (C'.unit a) = B.range a ν := by
  obtain ⟨h1, h2⟩ := mem_lowNbr.1 hν
  rw [B.range_eq]
  constructor
  · rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ← map_mul,
      B.unit_mul_v h2 (Γ.mem_nbr_symm h1)]
  · rw [smul_mul_assoc, mul_assoc, ← map_mul, B.u_mul_unit h2 (Γ.mem_nbr_symm h1)]

/-- The idempotent of a vertex fixes its Hecke part. -/
theorem unit_mul_hecke {a : Γ.V} (ha : Γ.AtLevel (n + 1) a) :
    T.incl (n + 1) (C'.unit a) * B.hecke a = B.hecke a ∧
      B.hecke a * T.incl (n + 1) (C'.unit a) = B.hecke a := by
  rw [hecke, mul_sub, sub_mul, ← map_mul, C'.mul_self ha, Finset.mul_sum, Finset.sum_mul]
  exact ⟨congrArg _ (Finset.sum_congr rfl fun ν hν => (B.unit_mul_range hν).1),
    congrArg _ (Finset.sum_congr rfl fun ν hν => (B.unit_mul_range hν).2)⟩

/-- **The ideal kills the Hecke part from the left**, first step. -/
theorem e_mul_incl_mul_hecke (hnd : T.IsNondegenerate) {a : Γ.V} (ha : Γ.AtLevel (n + 1) a)
    (x : A (n + 1)) : T.e n * T.incl (n + 1) x * B.hecke a = 0 := by
  classical
  suffices h : ∀ o ∈ Submodule.span k {x | ∃ a, Γ.AtLevel n a ∧ ∃ y z, x = y * C.unit a * z},
      T.e n * T.incl (n + 1) (T.incl n o * x * C'.unit a) * B.hecke a = 0 by
    have e := h 1 C.one_mem
    rw [map_one, one_mul, map_mul, ← mul_assoc, mul_assoc _ _ (B.hecke a),
      (B.unit_mul_hecke ha).1] at e
    exact e
  intro o ho
  induction ho using Submodule.span_induction with
  | mem o ho =>
    obtain ⟨ν, hν, y, z, rfl⟩ := ho
    have hw : T.e n * T.incl (n + 1) (T.incl n (C.unit ν) * (T.incl n z * x) * C'.unit a) *
        B.hecke a = 0 := by
      by_cases hb : a ∈ Γ.nbr ν
      swap
      · rw [(B.exists_eq_smul_u hν ha _).2 hb, map_zero, mul_zero, zero_mul]
      obtain ⟨l, hl⟩ := (B.exists_eq_smul_u hν ha (T.incl n z * x)).1 hb
      have hmem : ν ∈ lowNbr Γ n a := mem_lowNbr.2 ⟨Γ.mem_nbr_symm hb, hν⟩
      rw [hl, map_smul, mul_smul_comm, smul_mul_assoc, hecke, mul_sub, mul_assoc, ← map_mul,
        B.u_mul_unit hν hb, Finset.mul_sum,
        Finset.sum_congr rfl fun ν' hν' => B.e_mul_u_mul_range hnd hmem hν', Finset.sum_ite_eq,
        if_pos hmem, sub_self, smul_zero]
    calc T.e n * T.incl (n + 1) (T.incl n (y * C.unit ν * z) * x * C'.unit a) * B.hecke a
        = T.incl (n + 1) (T.incl n y) * (T.e n *
            T.incl (n + 1) (T.incl n (C.unit ν) * (T.incl n z * x) * C'.unit a) * B.hecke a) := by
          simp only [map_mul, ← mul_assoc, ← (T.commute_e n y).eq]
      _ = 0 := by rw [hw, mul_zero]
  | zero => simp
  | add o o' _ _ ho ho' =>
    simp only [map_add, add_mul, mul_add, ho, ho', add_zero]
  | smul c o _ ho => simp only [map_smul, smul_mul_assoc, mul_smul_comm, ho, smul_zero]

/-- The same from the right. -/
theorem hecke_mul_incl_mul_e (hnd : T.IsNondegenerate) {a : Γ.V} (ha : Γ.AtLevel (n + 1) a)
    (x : A (n + 1)) : B.hecke a * (T.incl (n + 1) x * T.e n) = 0 := by
  classical
  suffices h : ∀ o ∈ Submodule.span k {x | ∃ a, Γ.AtLevel n a ∧ ∃ y z, x = y * C.unit a * z},
      B.hecke a * (T.incl (n + 1) (C'.unit a * x * T.incl n o) * T.e n) = 0 by
    have e := h 1 C.one_mem
    rw [map_one, mul_one, map_mul, mul_assoc, ← mul_assoc (B.hecke a),
      (B.unit_mul_hecke ha).2] at e
    exact e
  intro o ho
  induction ho using Submodule.span_induction with
  | mem o ho =>
    obtain ⟨ν, hν, y, z, rfl⟩ := ho
    have hw : B.hecke a * (T.incl (n + 1) (C'.unit a * (x * T.incl n y) * T.incl n (C.unit ν)) *
        T.e n) = 0 := by
      by_cases hb : a ∈ Γ.nbr ν
      swap
      · rw [(B.exists_eq_smul_v hν ha _).2 hb, map_zero, zero_mul, mul_zero]
      obtain ⟨l, hl⟩ := (B.exists_eq_smul_v hν ha (x * T.incl n y)).1 hb
      have hmem : ν ∈ lowNbr Γ n a := mem_lowNbr.2 ⟨Γ.mem_nbr_symm hb, hν⟩
      rw [hl, map_smul, smul_mul_assoc, mul_smul_comm, hecke, sub_mul, ← mul_assoc, ← map_mul,
        B.unit_mul_v hν hb, Finset.sum_mul,
        Finset.sum_congr rfl fun ν' hν' => B.range_mul_v_mul_e hnd hν' hmem, Finset.sum_ite_eq',
        if_pos hmem, sub_self, smul_zero]
    calc B.hecke a * (T.incl (n + 1) (C'.unit a * x * T.incl n (y * C.unit ν * z)) * T.e n)
        = B.hecke a * (T.incl (n + 1) (C'.unit a * (x * T.incl n y) * T.incl n (C.unit ν)) *
            T.e n) * T.incl (n + 1) (T.incl n z) := by
          simp only [map_mul, mul_assoc, (T.commute_e n z).eq]
      _ = 0 := by rw [hw, zero_mul]
  | zero => simp
  | add o o' _ _ ho ho' =>
    simp only [map_add, add_mul, mul_add, ho, ho', add_zero]
  | smul c o _ ho => simp only [map_smul, smul_mul_assoc, mul_smul_comm, ho, smul_zero]

/-- **The ideal kills the Hecke part from the left.** -/
theorem e_mul_eq_zero (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) {a : Γ.V}
    (ha : Γ.AtLevel (n + 1) a) (c : A (n + 2)) : T.e n * c * B.hecke a = 0 := by
  obtain ⟨x, hx⟩ := (T.exists_absorb hgen n c).2
  rw [hx, B.e_mul_incl_mul_hecke hnd ha]

/-- **The ideal kills the Hecke part from the right.** -/
theorem mul_e_eq_zero (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) {a : Γ.V}
    (ha : Γ.AtLevel (n + 1) a) (c : A (n + 2)) : B.hecke a * (c * T.e n) = 0 := by
  obtain ⟨x, hx⟩ := (T.exists_absorb hgen n c).1
  rw [hx, B.hecke_mul_incl_mul_e hnd ha]

/-- A range idempotent kills the Hecke part of its vertex. -/
theorem range_mul_hecke (hnd : T.IsNondegenerate) {a : Γ.V} (ha : Γ.AtLevel (n + 1) a)
    (ν : Γ.V) : B.range a ν * B.hecke a = 0 := by
  rw [B.range_eq, smul_mul_assoc, mul_assoc (T.incl (n + 1) (B.v ν a)), mul_assoc,
    B.e_mul_incl_mul_hecke hnd ha, mul_zero, smul_zero]

/-- The Hecke part is an idempotent. -/
theorem hecke_mul_self (hnd : T.IsNondegenerate) {a : Γ.V} (ha : Γ.AtLevel (n + 1) a) :
    B.hecke a * B.hecke a = B.hecke a := by
  nth_rw 1 [hecke]
  rw [sub_mul, (B.unit_mul_hecke ha).1, Finset.sum_mul,
    Finset.sum_eq_zero fun ν _ => B.range_mul_hecke hnd ha ν, sub_zero]

/-- The Jucys–Murphy element on the two elements of an edge to a low vertex. -/
theorem jm_mul_lowU (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) {a ν : Γ.V}
    (hν : ν ∈ lowNbr Γ n a) :
    T.jm (n + 1) * B.lowU a ν = Γ.val a ν • B.lowU a ν ∧
      B.lowV a ν * T.jm (n + 1) = Γ.val a ν • B.lowV a ν := by
  obtain ⟨h1, h2⟩ := mem_lowNbr.1 hν
  have h1' := Γ.mem_nbr_symm h1
  have hcomm : ∀ x : A (n + 1), T.jm (n + 1) * T.incl (n + 1) x =
      T.incl (n + 1) x * T.jm (n + 1) := fun x =>
    (T.commute_jm_incl (T.genHom_surjective_of_isGenerated hgen hnd.1.surjective (n + 1)) x).eq
  rw [Γ.val_back h1']
  constructor
  · rw [lowU, ← mul_assoc, hcomm, mul_assoc, T.jm_succ_mul_e, ← mul_assoc, ← map_mul,
      T.mul_conjJm (Γ.one_add_ne h1') (B.v_mul_jm h2 h1'), map_smul, smul_mul_assoc]
  · rw [lowV, smul_mul_assoc, mul_assoc, ← hcomm, ← mul_assoc, T.e_mul_jm_succ, mul_assoc,
      ← map_mul, T.conjJm_mul (Γ.one_add_ne h1') (B.jm_mul_u h2 h1'), map_smul, mul_smul_comm,
      smul_comm]

/-- The Jucys–Murphy element acts on a range idempotent by the eigenvalue of the edge. -/
theorem jm_mul_range (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) {a ν : Γ.V}
    (hν : ν ∈ lowNbr Γ n a) :
    T.jm (n + 1) * B.range a ν = Γ.val a ν • B.range a ν ∧
      B.range a ν * T.jm (n + 1) = Γ.val a ν • B.range a ν := by
  obtain ⟨h, h'⟩ := B.jm_mul_lowU hgen hnd hν
  rw [range]
  exact ⟨by rw [← mul_assoc, h, smul_mul_assoc], by rw [mul_assoc, h', mul_smul_comm]⟩

/-- The Hecke part commutes with the Jucys–Murphy element. -/
theorem commute_jm_hecke (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) (a : Γ.V) :
    Commute (T.jm (n + 1)) (B.hecke a) :=
  (T.commute_jm_incl (T.genHom_surjective_of_isGenerated hgen hnd.1.surjective (n + 1))
    _).sub_right
    (Commute.sum_right _ _ _ fun _ hν => by
      show _ * _ = _ * _
      rw [(B.jm_mul_range hgen hnd hν).1, (B.jm_mul_range hgen hnd hν).2])

/-- The idempotent two levels up, and the two elements of an edge to it. -/
theorem low_edge (hnd : T.IsNondegenerate) {a ν : Γ.V} (hν : ν ∈ lowNbr Γ n a) :
    B.lowV a ν * B.lowU a ν = low C ν ∧ B.lowU a ν * low C ν = B.lowU a ν ∧
      low C ν * B.lowV a ν = B.lowV a ν ∧
      T.incl (n + 1) (C'.unit a) * B.lowU a ν = B.lowU a ν ∧
      B.lowV a ν * T.incl (n + 1) (C'.unit a) = B.lowV a ν := by
  classical
  obtain ⟨h1, h2⟩ := mem_lowNbr.1 hν
  have h1' := Γ.mem_nbr_symm h1
  have hvI : T.incl (n + 1) (B.v ν a) * T.incl (n + 1) (T.incl n (C.unit ν)) =
      T.incl (n + 1) (B.v ν a) := by rw [← map_mul, B.v_mul_incl h2 h1']
  have hIu : T.incl (n + 1) (T.incl n (C.unit ν)) * T.incl (n + 1) (B.u ν a) =
      T.incl (n + 1) (B.u ν a) := by rw [← map_mul, B.incl_mul_u h2 h1']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lowV, lowU, low, smul_mul_assoc, mul_assoc (T.e n), ← mul_assoc (T.incl (n + 1) _),
      ← map_mul, ← mul_assoc, T.e_mul_mul_e, B.cond_u_mul_v hnd hν hν, if_pos rfl, map_smul,
      map_smul, smul_mul_assoc, smul_smul, (T.commute_e n _).eq]
    congr 1
    have := Γ.D_ne a
    have := Γ.D_ne ν
    field_simp
  · rw [lowU, low, mul_smul_comm, mul_assoc, ← mul_assoc (T.e n), T.e_mul_e, smul_mul_assoc,
      mul_smul_comm, smul_smul, inv_mul_cancel₀ P.d_ne, one_smul, (T.commute_e n _).eq,
      ← mul_assoc, hvI]
  · rw [lowV, low, mul_smul_comm, smul_mul_assoc, ← mul_assoc, mul_assoc (T.e n) _ (T.e n),
      ← (T.commute_e n _).eq, ← mul_assoc, T.e_mul_e, smul_mul_assoc, smul_mul_assoc, smul_smul,
      smul_smul, mul_assoc (T.e n), hIu, mul_assoc, inv_mul_cancel₀ P.d_ne, mul_one]
  · rw [lowU, ← mul_assoc, ← map_mul, B.unit_mul_v h2 h1']
  · rw [lowV, smul_mul_assoc, mul_assoc, ← map_mul, B.u_mul_unit h2 h1']

end Branching

end Tower

end TubaWenzl
