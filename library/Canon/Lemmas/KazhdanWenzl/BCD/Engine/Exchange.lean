/-
The corners between the spectral idempotents of the Hecke parts.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Hecke

/-!
# The corners of the Hecke parts

The corner between the spectral idempotents of two ascending edges is zero if the vertices they
lead to differ and a line otherwise; the crossing makes the two idempotents of exchanged walks
equivalent.

## Main definitions

* `TubaWenzl.Param.exchangeWeight`: the product of the two off-diagonal entries of the crossing
  between two exchanged walks.
* `TubaWenzl.Tower.Branching.cross`: the crossing between two spectral idempotents.

## Main results

* `TubaWenzl.Tower.Branching.upper_corner_ne`: different vertices are not linked.
* `TubaWenzl.Tower.Branching.exists_upper_pair`: equal vertices give equivalent idempotents.
-/

namespace TubaWenzl

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)]

namespace Param

/-- The product of the two off-diagonal entries of the crossing between two exchanged walks with
the eigenvalues `v`, `w`. -/
def exchangeWeight (P : Param k) (v w : k) : k :=
  (w - P.right v) * (w - P.below v) / (w - v) ^ 2

/-- The exchange weight is symmetric. -/
theorem exchangeWeight_comm (P : Param k) (v w : k) :
    P.exchangeWeight v w = P.exchangeWeight w v := by
  rw [exchangeWeight, exchangeWeight, sub_right_mul_sub_below, sub_right_mul_sub_below,
    ← neg_sub v w, neg_sq, mul_comm (P.scale w)]

/-- The weight vanishes exactly at adjacent boxes. -/
theorem exchangeWeight_eq_zero_iff {v w : k} (h : v ≠ w) :
    P.exchangeWeight v w = 0 ↔ P.Adjacent v w := by
  rw [exchangeWeight, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 (sub_ne_zero.2 h.symm)),
    mul_eq_zero, sub_eq_zero, sub_eq_zero, Adjacent]

end Param

namespace Tower.Branching

variable {T : Tower P A} {Γ : WalkRule P} {n : ℕ} {C : T.Corners Γ n}
  {C' : T.Corners Γ (n + 1)} (B : Branching C C')

/-- The crossing between the spectral idempotents of two edges, through a vertex below both. -/
noncomputable def cross (ν a b a' b' : Γ.V) : A (n + 2) :=
  B.upper a b * B.crossing ν a a' * B.upper a' b'

variable [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate)
include hgen hnd

omit [CharZero k] in
/-- The spectral idempotents of different vertices below multiply to zero. -/
theorem upper_mul_upper_ne {a a' b b' : Γ.V} (ha : Γ.AtLevel (n + 1) a)
    (ha' : Γ.AtLevel (n + 1) a') (hne : a ≠ a') : B.upper a b * B.upper a' b' = 0 := by
  rw [← (B.unit_mul_upper hgen hnd ha b).2.1, ← (B.unit_mul_upper hgen hnd ha' b').1,
    mul_assoc, ← mul_assoc (T.incl _ _), ← map_mul, ← mul_one (C'.unit a),
    C'.corner_ne ha ha' hne, map_zero, zero_mul, mul_zero]

omit [CharZero k] in
/-- The ideal kills the spectral idempotents. -/
theorem upper_mul_mul_e {a : Γ.V} (ha : Γ.AtLevel (n + 1) a) (b : Γ.V) (c : A (n + 2)) :
    B.upper a b * (c * T.e n) = 0 := by
  rw [← (B.unit_mul_upper hgen hnd ha b).2.2.2, mul_assoc, B.mul_e_eq_zero hgen hnd ha,
    mul_zero]

omit [CharZero k] in
/-- The same on the other side. -/
theorem e_mul_mul_upper {a : Γ.V} (ha : Γ.AtLevel (n + 1) a) (b : Γ.V) (c : A (n + 2)) :
    T.e n * c * B.upper a b = 0 := by
  rw [← (B.unit_mul_upper hgen hnd ha b).2.2.1, ← mul_assoc, B.e_mul_eq_zero hgen hnd ha,
    zero_mul]

/-- The exchange relations between two spectral idempotents. -/
theorem cross_relations {ν a a' b b' : Γ.V} (hν : Γ.AtLevel n ν) (ha : a ∈ Γ.nbr ν)
    (ha' : a' ∈ Γ.nbr ν) (hb : b ∈ upNbr Γ n a) (hb' : b' ∈ upNbr Γ n a')
    [Decidable (a = a')] :
    (Γ.val a' b' - Γ.val ν a) • B.cross ν a b a' b' =
        (if a = a' then (1 + P.eta * Γ.val a' b') • (B.upper a b * B.upper a' b') else 0) ∧
      (Γ.val a b - Γ.val ν a') • B.cross ν a b a' b' =
        (if a = a' then (1 + P.eta * Γ.val a b) • (B.upper a b * B.upper a' b') else 0) := by
  set U := B.upper a b
  set U' := B.upper a' b'
  obtain ⟨-, -, -, hUz⟩ := B.unit_mul_upper hgen hnd (hν.succ ha) b
  obtain ⟨-, -, hzU', -⟩ := B.unit_mul_upper hgen hnd (hν.succ ha') b'
  obtain ⟨hyU', -⟩ := B.jm_mul_upper hgen hnd (hν.succ ha') hb'
  obtain ⟨-, hUy⟩ := B.jm_mul_upper hgen hnd (hν.succ ha) hb
  set z := B.hecke a
  set z' := B.hecke a'
  set K := z * B.crossing ν a a' * z' with hK
  have hKU : U * K * U' = B.cross ν a b a' b' := by
    rw [cross, hK, ← mul_assoc, ← mul_assoc, hUz, mul_assoc _ z', hzU']
  obtain ⟨e1, e2⟩ := B.crossing_relations hgen hnd hν ha ha'
  rw [← hK] at e1 e2
  have hL : U * ((1 + P.eta • T.jm (n + 1)) * z) * U' =
      U * ((1 + P.eta • T.jm (n + 1)) * (z * U')) := by simp only [mul_assoc]
  constructor
  · have e := congrArg (fun x => U * x * U') e1
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hKU] at e
    rw [← mul_assoc U K, mul_assoc (U * K), hyU', mul_smul_comm, hKU] at e
    rw [sub_smul, e]
    split_ifs with h
    · subst h
      rw [hL, show z * U' = U' from hzU', add_mul, one_mul, smul_mul_assoc, hyU', mul_add,
        mul_smul_comm, mul_smul_comm]
      module
    · simp
  · have e := congrArg (fun x => U * x * U') e2
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hKU] at e
    rw [← mul_assoc U (T.jm (n + 1)), hUy, smul_mul_assoc, smul_mul_assoc, hKU] at e
    rw [sub_smul, e]
    split_ifs with h
    · subst h
      rw [hL, show z * U' = U' from hzU', ← mul_assoc, mul_add, mul_one, mul_smul_comm, hUy,
        add_mul, smul_mul_assoc, smul_mul_assoc]
      module
    · simp

/-- The diagonal entry of the crossing. -/
theorem cross_self {ν a b : Γ.V} (hν : Γ.AtLevel n ν) (ha : a ∈ Γ.nbr ν)
    (hb : b ∈ upNbr Γ n a) : B.cross ν a b a b =
      ((1 + P.eta * Γ.val a b) / (Γ.val a b - Γ.val ν a)) • B.upper a b := by
  classical
  obtain ⟨h1, h2, h3⟩ := deg_of_mem_upNbr (hν.succ ha) hb
  have hdeg : Γ.deg a = Γ.deg ν + 1 := by
    have := hν.1
    rcases Γ.deg_nbr ha with h | h <;> omega
  have hne : Γ.val a b - Γ.val ν a ≠ 0 :=
    sub_ne_zero.2 (Γ.step ha h1 hdeg (by omega)).symm
  have e := (B.cross_relations hgen hnd hν ha ha hb hb).1
  rw [if_pos rfl, B.upper_mul_self hgen hnd (hν.succ ha) hb, ← eq_inv_smul_iff₀ hne,
    smul_smul] at e
  rw [e, inv_mul_eq_div]

/-- A nonzero crossing between different spectral idempotents exchanges the eigenvalues. -/
theorem eq_of_cross_ne_zero {ν a a' b b' : Γ.V} (hν : Γ.AtLevel n ν) (ha : a ∈ Γ.nbr ν)
    (ha' : a' ∈ Γ.nbr ν) (hb : b ∈ upNbr Γ n a) (hb' : b' ∈ upNbr Γ n a')
    (hne : a ≠ a' ∨ b ≠ b') (hK : B.cross ν a b a' b' ≠ 0) :
    Γ.val a' b' = Γ.val ν a ∧ Γ.val a b = Γ.val ν a' := by
  classical
  have h0 : B.upper a b * B.upper a' b' = 0 := by
    by_cases h : a = a'
    · subst h
      rw [B.upper_mul_upper hgen hnd (hν.succ ha) hb', if_neg (hne.resolve_left fun e => e rfl)]
    · exact B.upper_mul_upper_ne hgen hnd (hν.succ ha) (hν.succ ha') h
  obtain ⟨e1, e2⟩ := B.cross_relations hgen hnd hν ha ha' hb hb'
  simp only [h0, smul_zero, ite_self, smul_eq_zero, sub_eq_zero] at e1 e2
  exact ⟨e1.resolve_right hK, e2.resolve_right hK⟩

/-- Between two edges from one vertex the crossing is zero. -/
theorem cross_same {ν a b b' : Γ.V} (hν : Γ.AtLevel n ν) (ha : a ∈ Γ.nbr ν)
    (hb : b ∈ upNbr Γ n a) (hb' : b' ∈ upNbr Γ n a) (hne : b ≠ b') :
    B.cross ν a b a b' = 0 := by
  by_contra hK
  obtain ⟨e, -⟩ := B.eq_of_cross_ne_zero hgen hnd hν ha ha hb hb' (Or.inr hne) hK
  obtain ⟨h1, h2, h3⟩ := deg_of_mem_upNbr (hν.succ ha) hb'
  have hdeg : Γ.deg a = Γ.deg ν + 1 := by
    have := hν.1
    rcases Γ.deg_nbr ha with h | h <;> omega
  exact Γ.step ha h1 hdeg (by omega) e.symm

omit [CharZero k] in
/-- A corner between spectral idempotents is generated by the level below and the crossings. -/
theorem upper_corner_mem {a a' b b' : Γ.V} (ha : Γ.AtLevel (n + 1) a)
    (ha' : Γ.AtLevel (n + 1) a') {N : Submodule k (A (n + 2))}
    (h1 : a = a' → B.upper a b * B.upper a' b' ∈ N)
    (h2 : ∀ ν, Γ.AtLevel n ν → a ∈ Γ.nbr ν → a' ∈ Γ.nbr ν → B.cross ν a b a' b' ∈ N)
    (c : A (n + 2)) : B.upper a b * c * B.upper a' b' ∈ N := by
  obtain ⟨-, hUI, -, -⟩ := B.unit_mul_upper hgen hnd ha b
  obtain ⟨hIU', -, -, -⟩ := B.unit_mul_upper hgen hnd ha' b'
  set U := B.upper a b
  set U' := B.upper a' b'
  set I := T.incl (n + 1) (C'.unit a)
  set I' := T.incl (n + 1) (C'.unit a')
  have hc : c ∈ Submodule.span k _ := (hgen.2 n).symm ▸ Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨s, t, rfl | rfl | rfl⟩ := hc
    · have e : U * (T.incl (n + 1) s * T.incl (n + 1) t) * U' =
          U * T.incl (n + 1) (C'.unit a * (s * t) * C'.unit a') * U' := by
        nth_rw 1 [← hUI, ← hIU']
        simp only [map_mul, mul_assoc, I, I']
      rw [e]
      by_cases h : a = a'
      · subst h
        obtain ⟨l, hl⟩ := C'.corner ha (s * t)
        rw [hl, map_smul, mul_smul_comm, smul_mul_assoc, hUI]
        exact N.smul_mem _ (h1 rfl)
      · rw [C'.corner_ne ha ha' h, map_zero, mul_zero, zero_mul]
        exact zero_mem _
    · suffices hkey : ∀ o ∈ Submodule.span k
          {x | ∃ a, Γ.AtLevel n a ∧ ∃ y z, x = y * C.unit a * z},
          U * (T.incl (n + 1) (C'.unit a * s * T.incl n o) * (T.g n : A (n + 2)) *
            T.incl (n + 1) (t * C'.unit a')) * U' ∈ N by
        have e := hkey 1 C.one_mem
        rw [map_one, mul_one, map_mul (T.incl (n + 1)), map_mul (T.incl (n + 1))] at e
        simp only [← mul_assoc] at e ⊢
        rwa [hUI, mul_assoc _ _ U', hIU'] at e
      intro o ho
      induction ho using Submodule.span_induction with
      | mem o ho =>
        obtain ⟨ν, hν, p, q, rfl⟩ := ho
        have e : T.incl (n + 1) (C'.unit a * s * T.incl n (p * C.unit ν * q)) *
            (T.g n : A (n + 2)) * T.incl (n + 1) (t * C'.unit a') =
            T.incl (n + 1) (C'.unit a * (s * T.incl n p) * T.incl n (C.unit ν)) *
              (T.g n : A (n + 2)) *
                T.incl (n + 1) (T.incl n (C.unit ν) * (T.incl n q * t) * C'.unit a') := by
          conv_lhs => rw [← C.mul_self hν]
          simp only [map_mul, ← mul_assoc]
          rw [mul_assoc _ _ (T.g n : A (n + 2)), ← (T.commute_g n q).eq, ← mul_assoc,
            mul_assoc _ _ (T.g n : A (n + 2)), ← (T.commute_g n (C.unit ν)).eq, ← mul_assoc]
        rw [e]
        by_cases hb : a ∈ Γ.nbr ν
        swap
        · rw [(B.exists_eq_smul_v hν ha _).2 hb]
          simp
        by_cases hb' : a' ∈ Γ.nbr ν
        swap
        · rw [(B.exists_eq_smul_u hν ha' _).2 hb']
          simp
        obtain ⟨l, hl⟩ := (B.exists_eq_smul_v hν ha (s * T.incl n p)).1 hb
        obtain ⟨l', hl'⟩ := (B.exists_eq_smul_u hν ha' (T.incl n q * t)).1 hb'
        rw [hl, hl', map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← crossing]
        exact N.smul_mem _ (N.smul_mem _ (h2 ν hν hb hb'))
      | zero => simp
      | add o o' _ _ ho ho' =>
        simp only [map_add, add_mul, mul_add]
        exact add_mem ho ho'
      | smul r o _ ho =>
        simp only [map_smul, smul_mul_assoc, mul_smul_comm]
        exact N.smul_mem _ ho
    · rw [← mul_assoc U, B.upper_mul_mul_e hgen hnd ha, zero_mul, zero_mul]
      exact zero_mem _
  | zero => simp
  | add c d _ _ hc hd =>
    rw [mul_add, add_mul]
    exact add_mem hc hd
  | smul r c _ hc =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact N.smul_mem _ hc

/-- **The crossing there and back between two exchanged walks.** -/
theorem cross_mul_cross {ν a a' b b' : Γ.V} (hν : Γ.AtLevel n ν) (ha : a ∈ Γ.nbr ν)
    (ha' : a' ∈ Γ.nbr ν) (hb : b ∈ upNbr Γ n a) (hb' : b' ∈ upNbr Γ n a') (haa : a ≠ a')
    (hu : Γ.val ν a' = Γ.val a b) (hv : Γ.val a' b' = Γ.val ν a) :
    B.cross ν a b a' b' * B.cross ν a' b' a b =
      P.exchangeWeight (Γ.val ν a) (Γ.val a b) • B.upper a b := by
  classical
  set α := (1 + P.eta * Γ.val a b) / (Γ.val a b - Γ.val ν a) with hα
  set U := B.upper a b
  have ha1 := hν.succ ha
  have hUU : U * U = U := B.upper_mul_self hgen hnd ha1 hb
  obtain ⟨hIU, hUI, -, -⟩ := B.unit_mul_upper hgen hnd ha1 b
  obtain ⟨b1, b2, b3⟩ := deg_of_mem_upNbr ha1 hb
  have hdeg : ∀ {x : Γ.V}, x ∈ Γ.nbr ν → Γ.deg x = n + 1 → Γ.deg x = Γ.deg ν + 1 := by
    intro x hx hd
    have := hν.1
    rcases Γ.deg_nbr hx with h | h <;> omega
  set X : Γ.V → A (n + 2) := fun a'' => B.crossing ν a a'' with hX
  set X' : Γ.V → A (n + 2) := fun a'' => B.crossing ν a'' a with hX'
  have hterm : ∀ a'' ∈ Γ.nbr ν, ∑ c ∈ upNbr Γ n a'', B.cross ν a b a'' c * B.cross ν a'' c a b =
      U * X a'' * (T.incl (n + 1) (C'.unit a'')) * X' a'' * U := by
    intro a'' ha''
    have e : ∀ c ∈ upNbr Γ n a'', B.cross ν a b a'' c * B.cross ν a'' c a b =
        U * X a'' * B.upper a'' c * (X' a'' * U) := by
      intro c hc
      rw [cross, cross, mul_assoc _ (B.upper a'' c) (_ * _ * _),
        mul_assoc (B.upper a'' c) (B.crossing ν a'' a), ← mul_assoc (B.upper a'' c) (B.upper a'' c),
        B.upper_mul_self hgen hnd (hν.succ ha'') hc, ← mul_assoc]
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Finset.mul_sum,
      B.sum_upper hgen hnd (hν.succ ha''), hecke, mul_sub, Finset.mul_sum,
      Finset.sum_eq_zero fun ν' _ => ?_, sub_zero, ← mul_assoc]
    rw [B.range_eq, mul_smul_comm, mul_assoc U, ← mul_assoc (X a''), ← mul_assoc (X a''),
      ← mul_assoc U, B.upper_mul_mul_e hgen hnd ha1, zero_mul, smul_zero]
  have hIν : T.incl (n + 1) (B.v ν a) * T.incl (n + 1) (T.incl n (C.unit ν)) =
      T.incl (n + 1) (B.v ν a) := by rw [← map_mul, B.v_mul_incl hν ha]
  have hsum : ∑ a'' ∈ Γ.nbr ν, ∑ c ∈ upNbr Γ n a'', B.cross ν a b a'' c * B.cross ν a'' c a b =
      (1 + P.eta * α) • U := by
    rw [Finset.sum_congr rfl hterm]
    have e : ∀ a'' ∈ Γ.nbr ν, U * X a'' * T.incl (n + 1) (C'.unit a'') * X' a'' * U =
        U * T.incl (n + 1) (B.v ν a) * (T.g n : A (n + 2)) *
          T.incl (n + 1) (B.u ν a'' * B.v ν a'') *
            ((T.g n : A (n + 2)) * T.incl (n + 1) (B.u ν a) * U) := by
      intro a'' ha''
      simp only [hX, hX', crossing, map_mul, mul_assoc]
      rw [← mul_assoc (T.incl (n + 1) (B.u ν a'')) (T.incl (n + 1) (C'.unit a'')),
        ← map_mul, B.u_mul_unit hν ha'']
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, B.sum_mul hν,
      mul_assoc (U * _) (T.g n : A (n + 2)), (T.commute_g n _).eq,
      ← mul_assoc (U * T.incl (n + 1) (B.v ν a)), mul_assoc U, hIν, ← mul_assoc, ← mul_assoc,
      mul_assoc _ (T.g n : A (n + 2)) (T.g n : A (n + 2)), T.g_mul_g]
    have e1 : U * T.incl (n + 1) (B.v ν a) * T.incl (n + 1) (B.u ν a) * U = U := by
      rw [mul_assoc U, ← map_mul, B.v_mul_u hν ha, hUI, hUU]
    have e2 : U * T.incl (n + 1) (B.v ν a) * (T.g n : A (n + 2)) * T.incl (n + 1) (B.u ν a) * U =
        α • U := by
      rw [← B.cross_self hgen hnd hν ha hb, cross, crossing]
      simp only [mul_assoc, U]
    have e3 : U * T.incl (n + 1) (B.v ν a) * T.e n * T.incl (n + 1) (B.u ν a) * U = 0 := by
      rw [mul_assoc U, B.upper_mul_mul_e hgen hnd ha1, zero_mul, zero_mul]
    simp only [mul_sub, mul_add, sub_mul, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, e1, e2,
      e3, smul_zero, sub_zero, smul_smul]
    module
  have hself : B.cross ν a b a b * B.cross ν a b a b = (α * α) • U := by
    rw [B.cross_self hgen hnd hν ha hb, smul_mul_smul_comm, hUU]
  obtain ⟨c1, c2, c3⟩ := deg_of_mem_upNbr (hν.succ ha') hb'
  have hz : ∀ a'' ∈ Γ.nbr ν, ∀ c ∈ upNbr Γ n a'', (a'' ≠ a ∨ c ≠ b) → (a'' ≠ a' ∨ c ≠ b') →
      B.cross ν a b a'' c * B.cross ν a'' c a b = 0 := by
    intro a'' ha'' c hc h1 h2
    suffices h : B.cross ν a b a'' c = 0 by rw [h, zero_mul]
    by_contra hK
    rcases eq_or_ne a a'' with rfl | hne
    · exact hK (B.cross_same hgen hnd hν ha hb hc fun e => (h1.resolve_left fun e' => e' rfl)
        e.symm)
    obtain ⟨e1, e2⟩ := B.eq_of_cross_ne_zero hgen hnd hν ha ha'' hb hc (Or.inl hne) hK
    obtain ⟨-, d2, d3⟩ := deg_of_mem_upNbr (hν.succ ha'') hc
    obtain rfl : a'' = a' := Γ.val_injOn ha'' ha' (hdeg ha'' d3) (hdeg ha' c3) (by rw [hu, e2])
    exact (h2.resolve_left fun e => e rfl) (val_injOn_upNbr (hν.succ ha'') hc hb' (by rw [e1, hv]))
  rw [Finset.sum_eq_add a a' haa (fun a'' ha'' hne => Finset.sum_eq_zero fun c hc =>
      hz a'' ha'' c hc (Or.inl hne.1) (Or.inl hne.2)) (fun h => absurd ha h) (fun h => absurd ha'
        h),
    Finset.sum_eq_single_of_mem b hb (fun c hc hne => hz a ha c hc (Or.inr hne) (Or.inl haa)),
    Finset.sum_eq_single_of_mem b' hb'
      (fun c hc hne => hz a' ha' c hc (Or.inl haa.symm) (Or.inr hne)), hself] at hsum
  rw [eq_sub_of_add_eq' hsum, ← sub_smul]
  congr 1
  have hne : Γ.val a b - Γ.val ν a ≠ 0 :=
    sub_ne_zero.2 (Γ.step ha b1 (hdeg ha b3) (by omega)).symm
  rw [Param.exchangeWeight, P.sub_right_mul_sub_below, Param.scale, Param.scale, hα]
  field_simp
  ring

/-- **The corner between different vertices is zero.** -/
theorem upper_corner_ne {a a' b b' : Γ.V} (ha : Γ.AtLevel (n + 1) a)
    (ha' : Γ.AtLevel (n + 1) a') (hb : b ∈ upNbr Γ n a) (hb' : b' ∈ upNbr Γ n a') (hne : b ≠ b')
    (c : A (n + 2)) : B.upper a b * c * B.upper a' b' = 0 := by
  classical
  refine (Submodule.mem_bot k).1 (B.upper_corner_mem hgen hnd ha ha' (fun h => ?_)
    (fun ν hν h h' => ?_) c)
  · subst h
    rw [B.upper_mul_upper hgen hnd ha hb', if_neg hne]
    exact zero_mem _
  rw [Submodule.mem_bot]
  rcases eq_or_ne a a' with rfl | haa
  · exact B.cross_same hgen hnd hν h hb hb' hne
  by_contra hK
  obtain ⟨e1, e2⟩ := B.eq_of_cross_ne_zero hgen hnd hν h h' hb hb' (Or.inl haa) hK
  obtain ⟨b1, b2, b3⟩ := deg_of_mem_upNbr ha hb
  obtain ⟨c1, c2, c3⟩ := deg_of_mem_upNbr ha' hb'
  have hdeg : ∀ {μ x : Γ.V}, Γ.AtLevel n μ → x ∈ Γ.nbr μ → Γ.deg x = n + 1 →
      Γ.deg x = Γ.deg μ + 1 := by
    intro μ x hμ hx hd
    have := hμ.1
    rcases Γ.deg_nbr hx with h | h <;> omega
  have hstep : Γ.val ν a ≠ Γ.val a b := Γ.step h b1 (hdeg hν h b3) (by omega)
  by_cases hadj : P.Adjacent (Γ.val ν a) (Γ.val a b)
  swap
  · obtain ⟨a'', h1, h2, h3, h4, h5⟩ := Γ.swap h b1 (hdeg hν h b3) (by omega) hadj
    obtain rfl : a'' = a' := Γ.val_injOn h1 h' h3 (hdeg hν h' c3) (by rw [h4, e2])
    exact hne (Γ.val_injOn h2 c1 (by omega) (by omega) (by rw [h5, e1]))
  set K := B.cross ν a b a' b' with hKdef
  have hKK : K * B.cross ν a' b' a b = 0 := by
    rw [hKdef, B.cross_mul_cross hgen hnd hν h h' hb hb' haa e2.symm e1,
      (P.exchangeWeight_eq_zero_iff hstep).2 hadj, zero_smul]
  have hUK : B.upper a b * K = K ∧ K * B.upper a' b' = K := by
    rw [hKdef, cross]
    exact ⟨by rw [← mul_assoc, ← mul_assoc, B.upper_mul_self hgen hnd ha hb],
      by rw [mul_assoc, B.upper_mul_self hgen hnd ha' hb']⟩
  refine hK (hnd.2.2 (n + 2) K fun d => ?_)
  have hmem : B.upper a' b' * d * B.upper a b ∈ LinearMap.ker (LinearMap.mulLeft k K) := by
    refine B.upper_corner_mem hgen hnd ha' ha (fun e => absurd e.symm haa)
      (fun μ hμ k' k'' => ?_) d
    rw [LinearMap.mem_ker, LinearMap.mulLeft_apply]
    by_cases hK₁ : B.cross μ a' b' a b = 0
    · rw [hK₁, mul_zero]
    obtain ⟨f1, -⟩ := B.eq_of_cross_ne_zero hgen hnd hμ k' k'' hb' hb (Or.inl haa.symm) hK₁
    obtain rfl : ν = μ := by
      by_contra e
      obtain ⟨a₀, h1, h2, h3, h4, h5, -⟩ :=
        Γ.diamond h' k' (hdeg hν h' c3) (hdeg hμ k' c3) e
      exact e (Γ.val_injOn h1 h2 h3
        (by have := hdeg hν h' c3; have := hdeg hμ k' c3; omega)
        (by rw [h5, ← f1, e2, h4]))
    exact hKK
  rw [LinearMap.mem_ker, LinearMap.mulLeft_apply] at hmem
  calc T.trace (n + 2) (K * d) = T.trace (n + 2) (B.upper a b * (K * B.upper a' b' * d)) := by
        rw [hUK.2, ← mul_assoc, hUK.1]
    _ = T.trace (n + 2) (K * (B.upper a' b' * d * B.upper a b)) := by
        rw [hnd.2.1]; simp only [mul_assoc]
    _ = 0 := by rw [hmem, map_zero]

/-- A spectral idempotent has a line as its corner. -/
theorem exists_eq_smul_upper {a b : Γ.V} (ha : Γ.AtLevel (n + 1) a) (hb : b ∈ upNbr Γ n a)
    (c : A (n + 2)) : ∃ l : k, B.upper a b * c * B.upper a b = l • B.upper a b := by
  refine (Submodule.mem_span_singleton.1 (B.upper_corner_mem hgen hnd ha ha
    (N := k ∙ B.upper a b) (fun _ => ?_) (fun ν hν h _ => ?_) c)).imp fun _ e => e.symm
  · rw [B.upper_mul_self hgen hnd ha hb]
    exact Submodule.mem_span_singleton_self _
  · rw [B.cross_self hgen hnd hν h hb]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **The idempotents of equal vertices are equivalent.** -/
theorem exists_upper_pair {a a' b : Γ.V} (ha : Γ.AtLevel (n + 1) a)
    (ha' : Γ.AtLevel (n + 1) a') (hb : b ∈ upNbr Γ n a) (hb' : b ∈ upNbr Γ n a') :
    ∃ u v : A (n + 2), v * u = B.upper a' b ∧ u * v = B.upper a b ∧ B.upper a b * u = u ∧
      u * B.upper a' b = u ∧ B.upper a' b * v = v ∧ v * B.upper a b = v := by
  have h1 := B.upper_mul_self hgen hnd ha hb
  have h1' := B.upper_mul_self hgen hnd ha' hb'
  rcases eq_or_ne a a' with rfl | haa
  · exact ⟨B.upper a b, B.upper a b, h1, h1, h1, h1, h1, h1⟩
  obtain ⟨b1, b2, b3⟩ := deg_of_mem_upNbr ha hb
  obtain ⟨c1, c2, c3⟩ := deg_of_mem_upNbr ha' hb'
  obtain ⟨ν, n1, n2, n3, n4, n5, n6⟩ := Γ.diamond b1 c1 (by omega) (by omega) haa
  have hν : Γ.AtLevel n ν := ⟨by omega, by omega⟩
  have hw : P.exchangeWeight (Γ.val ν a) (Γ.val a b) ≠ 0 := fun e =>
    n6 ((P.exchangeWeight_eq_zero_iff (Γ.step n1 b1 n3 (by omega))).1 e)
  have e1 := B.cross_mul_cross hgen hnd hν n1 n2 hb hb' haa n4 n5.symm
  have e2 := B.cross_mul_cross hgen hnd hν n2 n1 hb' hb haa.symm n5 n4.symm
  rw [← n5, n4, P.exchangeWeight_comm] at e2
  refine ⟨B.cross ν a b a' b, (P.exchangeWeight (Γ.val ν a) (Γ.val a b))⁻¹ • B.cross ν a' b a b,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_assoc, e2, smul_smul, inv_mul_cancel₀ hw, one_smul]
  · rw [mul_smul_comm, e1, smul_smul, inv_mul_cancel₀ hw, one_smul]
  · rw [cross, ← mul_assoc, ← mul_assoc, h1]
  · rw [cross, mul_assoc, h1']
  · rw [mul_smul_comm, cross, ← mul_assoc, ← mul_assoc, h1']
  · rw [smul_mul_assoc, cross, mul_assoc, h1]

end Tower.Branching

end TubaWenzl
