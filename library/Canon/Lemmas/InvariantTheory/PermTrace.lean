import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Option
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.Fintype.Perm

/-!
# Trace monomials of permutations

For a function `t` on a monoid `M` with `t (a * b) = t (b * a)`, a permutation `σ` of a finite type
`α` and labels `s : α → M`, the trace monomial `permTrace t ht σ s` is the product over the cycles
of `σ` of the value of `t` at the product of the labels along the cycle.

## Main results

* `InvariantTheory.permTrace_option_fixed`, `InvariantTheory.permTrace_option_merge`: removing
  one point.
* `InvariantTheory.permTrace_sumCongr`, `InvariantTheory.permTrace_relabel`: disjoint unions and
  relabelling.
* `InvariantTheory.sum_sign_permTrace_eq_zero`: if the alternating sum of trace monomials on `m`
  points vanishes for all labels, so does the alternating sum over any `m` points of a larger
  permutation.
-/

namespace InvariantTheory

open Equiv Function

universe u u' v w

variable {M : Type v} [Monoid M] {A : Type w} [CommMonoid A]
variable {α : Type u}

/-- The product of the labels along the first `k` points of the orbit of `c`. -/
def orbitProd (σ : Perm α) (s : α → M) (k : ℕ) (c : α) : M :=
  ((List.range k).map fun j => s (σ^[j] c)).prod

/-- The empty product along an orbit. -/
theorem orbitProd_zero (σ : Perm α) (s : α → M) (c : α) : orbitProd σ s 0 c = 1 := rfl

/-- One more factor at the end of a product along an orbit. -/
theorem orbitProd_succ (σ : Perm α) (s : α → M) (k : ℕ) (c : α) :
    orbitProd σ s (k + 1) c = orbitProd σ s k c * s (σ^[k] c) := by
  simp [orbitProd, List.range_succ]

/-- One more factor at the beginning of a product along an orbit. -/
theorem orbitProd_succ' (σ : Perm α) (s : α → M) (k : ℕ) (c : α) :
    orbitProd σ s (k + 1) c = s c * orbitProd σ s k (σ c) := by
  simp [orbitProd, List.range_succ_eq_map, comp_def]

/-- The value of `t` at the product of the labels once around the orbit of `c`. -/
noncomputable def cycleTrace (t : M → A) (σ : Perm α) (s : α → M) (c : α) : A :=
  t (orbitProd σ s (minimalPeriod σ c) c)

variable [Fintype α]

/-- Every point of a finite type has positive minimal period under a permutation. -/
theorem minimalPeriod_perm_pos (σ : Perm α) (c : α) : 0 < minimalPeriod σ c :=
  IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ)
    (show σ^[orderOf σ] c = c by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl)

/-- Lying in one cycle means being reached by iteration. -/
theorem sameCycle_iff_exists_iterate (σ : Perm α) (a b : α) :
    σ.SameCycle a b ↔ ∃ k : ℕ, σ^[k] a = b := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rwa [← Equiv.Perm.coe_pow]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

variable (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a))

omit [CommMonoid A] in
include ht in
/-- The value of a cycle does not depend on the starting point: one step. -/
theorem cycleTrace_apply (σ : Perm α) (s : α → M) (c : α) :
    cycleTrace t σ s (σ c) = cycleTrace t σ s c := by
  have hc : c ∈ periodicPts σ :=
    mk_mem_periodicPts (minimalPeriod_perm_pos σ c) (isPeriodicPt_minimalPeriod σ c)
  unfold cycleTrace
  rw [minimalPeriod_apply hc]
  have hp := isPeriodicPt_minimalPeriod σ c
  obtain ⟨p, hp'⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_perm_pos σ c).ne'
  rw [hp', Nat.succ_eq_add_one] at hp ⊢
  rw [orbitProd_succ σ s p (σ c), orbitProd_succ' σ s p c]
  have hend : σ^[p] (σ c) = c := by rw [← iterate_succ_apply]; exact hp
  rw [hend, ht]

omit [CommMonoid A] in
include ht in
/-- The value of a cycle does not depend on the starting point. -/
theorem cycleTrace_congr (σ : Perm α) (s : α → M) {a b : α} (h : σ.SameCycle a b) :
    cycleTrace t σ s a = cycleTrace t σ s b := by
  obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_iterate σ a b).1 h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', cycleTrace_apply t ht]
    exact ih ⟨k, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

/-- Lying in one cycle, as the equivalence relation that defines the cycles of a permutation. -/
def cycleSetoid (σ : Perm α) : Setoid α := Perm.SameCycle.setoid σ

/-- The set of cycles of a permutation, fixed points included. -/
abbrev Cycles (σ : Perm α) : Type u := Quotient (cycleSetoid σ)

noncomputable instance (σ : Perm α) : Fintype (Cycles σ) := Fintype.ofFinite _

/-- The trace monomial of a labelled permutation: the product over its cycles, fixed points
included, of `t` at the product of the labels along the cycle. -/
noncomputable def permTrace (σ : Perm α) (s : α → M) : A :=
  ∏ q : Cycles σ, Quotient.lift (cycleTrace t σ s) (fun _ _ h => cycleTrace_congr t ht σ s h) q

variable {β : Type u'} [Fintype β]

omit [Fintype α] [Fintype β] in
/-- Iterates of conjugate permutations. -/
theorem iterate_relabel (e : α ≃ β) (σ : Perm α) (k : ℕ) (c : α) :
    (e.permCongr σ)^[k] (e c) = e (σ^[k] c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; simp

/-- Relabelling the points leaves the trace monomial unchanged. -/
theorem permTrace_relabel (e : α ≃ β) (σ : Perm α) (s : β → M) :
    permTrace t ht (e.permCongr σ) s = permTrace t ht σ (s ∘ e) := by
  have hcyc : ∀ a b, σ.SameCycle a b ↔ (e.permCongr σ).SameCycle (e a) (e b) := by
    intro a b
    simp only [sameCycle_iff_exists_iterate, iterate_relabel, e.injective.eq_iff]
  refine (Fintype.prod_equiv (Quotient.congr e fun a b => hcyc a b) _ _ ?_).symm
  intro q
  induction q using Quotient.inductionOn with
  | h c =>
    change cycleTrace t σ (s ∘ e) c = cycleTrace t (e.permCongr σ) s (e c)
    have hmp : minimalPeriod (e.permCongr σ) (e c) = minimalPeriod σ c := by
      rw [minimalPeriod_eq_minimalPeriod_iff]
      intro k
      simp only [IsPeriodicPt, IsFixedPt, iterate_relabel, e.injective.eq_iff]
    unfold cycleTrace orbitProd
    rw [hmp]
    simp only [iterate_relabel, comp_def]

/-- The trace monomial on an empty type is `1`. -/
theorem permTrace_of_isEmpty [IsEmpty α] (σ : Perm α) (s : α → M) : permTrace t ht σ s = 1 := by
  have : IsEmpty (Cycles σ) := ⟨fun q => Quotient.inductionOn q fun a => isEmptyElim a⟩
  unfold permTrace
  rw [Fintype.prod_empty]

section Sum

omit [Fintype α] [Fintype β] in
/-- Iterates of a sum of permutations on the left. -/
theorem iterate_sumCongr_inl (σ : Perm α) (τ : Perm β) (k : ℕ) (c : α) :
    (Perm.sumCongr σ τ)^[k] (Sum.inl c) = Sum.inl (σ^[k] c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; rfl

omit [Fintype α] [Fintype β] in
/-- Iterates of a sum of permutations on the right. -/
theorem iterate_sumCongr_inr (σ : Perm α) (τ : Perm β) (k : ℕ) (c : β) :
    (Perm.sumCongr σ τ)^[k] (Sum.inr c) = Sum.inr (τ^[k] c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; rfl

/-- The trace monomial of a disjoint union is the product of the two trace monomials. -/
theorem permTrace_sumCongr (σ : Perm α) (τ : Perm β) (s : α ⊕ β → M) :
    permTrace t ht (Perm.sumCongr σ τ) s =
      permTrace t ht σ (s ∘ Sum.inl) * permTrace t ht τ (s ∘ Sum.inr) := by
  set ρ := Perm.sumCongr σ τ with hρ
  have hll : ∀ a b, ρ.SameCycle (.inl a) (.inl b) ↔ σ.SameCycle a b := by
    intro a b
    simp [sameCycle_iff_exists_iterate, hρ, iterate_sumCongr_inl]
  have hrr : ∀ a b, ρ.SameCycle (.inr a) (.inr b) ↔ τ.SameCycle a b := by
    intro a b
    simp [sameCycle_iff_exists_iterate, hρ, iterate_sumCongr_inr]
  have hlr : ∀ a b, ¬ ρ.SameCycle (.inl a) (.inr b) := by
    intro a b
    simp [sameCycle_iff_exists_iterate, hρ, iterate_sumCongr_inl]
  let F : Cycles σ ⊕ Cycles τ → Cycles ρ :=
    Sum.elim (Quotient.map Sum.inl fun a b h => (hll a b).2 h)
      (Quotient.map Sum.inr fun a b h => (hrr a b).2 h)
  have hF : Bijective F := by
    constructor
    · rintro (q | q) (r | r) h <;> induction q using Quotient.inductionOn with
      | h a => induction r using Quotient.inductionOn with
        | h b => first
          | exact congrArg _ (Quotient.sound ((hll a b).1 (Quotient.exact h)))
          | exact congrArg _ (Quotient.sound ((hrr a b).1 (Quotient.exact h)))
          | exact absurd (Quotient.exact h) (hlr a b)
          | exact absurd (Quotient.exact h).symm (hlr b a)
    · intro q
      induction q using Quotient.inductionOn with
      | h c => cases c with
        | inl a => exact ⟨.inl ⟦a⟧, rfl⟩
        | inr b => exact ⟨.inr ⟦b⟧, rfl⟩
  unfold permTrace
  refine ((Fintype.prod_bijective F hF (Sum.elim
    (fun q => Quotient.lift (cycleTrace t σ (s ∘ Sum.inl))
      (fun _ _ h => cycleTrace_congr t ht σ _ h) q)
    (fun q => Quotient.lift (cycleTrace t τ (s ∘ Sum.inr))
      (fun _ _ h => cycleTrace_congr t ht τ _ h) q)) _ ?_).symm).trans (Fintype.prod_sum_type _)
  rintro (q | q) <;> induction q using Quotient.inductionOn with
    | h c => ?_
  · change cycleTrace t σ (s ∘ Sum.inl) c = cycleTrace t ρ s (.inl c)
    have hmp : minimalPeriod ρ (.inl c) = minimalPeriod σ c := by
      rw [minimalPeriod_eq_minimalPeriod_iff]
      intro k
      simp [IsPeriodicPt, IsFixedPt, hρ, iterate_sumCongr_inl]
    unfold cycleTrace orbitProd
    rw [hmp]
    simp only [hρ, iterate_sumCongr_inl, comp_def]
  · change cycleTrace t τ (s ∘ Sum.inr) c = cycleTrace t ρ s (.inr c)
    have hmp : minimalPeriod ρ (.inr c) = minimalPeriod τ c := by
      rw [minimalPeriod_eq_minimalPeriod_iff]
      intro k
      simp [IsPeriodicPt, IsFixedPt, hρ, iterate_sumCongr_inr]
    unfold cycleTrace orbitProd
    rw [hmp]
    simp only [hρ, iterate_sumCongr_inr, comp_def]

end Sum

section Remove

variable (σ : Perm (Option β)) (s : Option β → M)

omit [Fintype β] in
/-- A point not sent to `none` keeps its image when `none` is removed. -/
theorem removeNone_apply_of_ne {c : β} (h : σ (some c) ≠ none) :
    some (σ.removeNone c) = σ (some c) :=
  removeNone_some σ (Option.ne_none_iff_exists'.1 h)

/-- A fixed point is a factor of the trace monomial. -/
theorem permTrace_option_fixed (h : σ none = none) :
    permTrace t ht σ s = t (s none) * permTrace t ht σ.removeNone (s ∘ some) := by
  set σ' : Perm β := σ.removeNone with hσ'
  have hne : ∀ c, σ (some c) ≠ none := fun c hc => by
    cases σ.injective (hc.trans h.symm)
  have hit : ∀ k c, σ^[k] (some c) = some (σ'^[k] c) := by
    intro k
    induction k with
    | zero => intro c; rfl
    | succ k ih =>
      intro c
      rw [iterate_succ_apply', iterate_succ_apply', ih, removeNone_apply_of_ne σ (hne _)]
  have hnone : ∀ k, σ^[k] none = none := fun k => iterate_fixed h k
  have hss : ∀ a b, σ.SameCycle (some a) (some b) ↔ σ'.SameCycle a b := by
    intro a b
    simp [sameCycle_iff_exists_iterate, hit]
  have hns : ∀ b, ¬ σ.SameCycle none (some b) := by
    intro b
    simp [sameCycle_iff_exists_iterate, hnone]
  let F : Option (Cycles σ') → Cycles σ := fun o =>
    o.elim ⟦none⟧ (Quotient.map some fun a b h => (hss a b).2 h)
  have hF : Bijective F := by
    constructor
    · rintro (_ | q) (_ | r) h
      · rfl
      · induction r using Quotient.inductionOn with
        | h b => exact absurd (Quotient.exact h) (hns b)
      · induction q using Quotient.inductionOn with
        | h a => exact absurd (Quotient.exact h).symm (hns a)
      · induction q using Quotient.inductionOn with
        | h a => induction r using Quotient.inductionOn with
          | h b => exact congrArg _ (Quotient.sound ((hss a b).1 (Quotient.exact h)))
    · intro q
      induction q using Quotient.inductionOn with
      | h c => cases c with
        | none => exact ⟨none, rfl⟩
        | some a => exact ⟨some ⟦a⟧, rfl⟩
  unfold permTrace
  rw [← Fintype.prod_bijective F hF _ _ (fun _ => rfl), Fintype.prod_option]
  congr 1
  · change cycleTrace t σ s none = t (s none)
    have hmp : minimalPeriod σ none = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 h
    simp [cycleTrace, orbitProd, hmp]
  · refine Fintype.prod_congr _ _ fun q => ?_
    induction q using Quotient.inductionOn with
    | h c =>
      change cycleTrace t σ s (some c) = cycleTrace t σ' (s ∘ some) c
      have hmp : minimalPeriod σ (some c) = minimalPeriod σ' c := by
        rw [minimalPeriod_eq_minimalPeriod_iff]
        intro k
        simp [IsPeriodicPt, IsFixedPt, hit]
      unfold cycleTrace orbitProd
      rw [hmp]
      simp only [hit, comp_def]

variable [DecidableEq β] in
/-- A point that is not fixed can be merged into the point before it. -/
theorem permTrace_option_merge {a : β} (ha : σ (some a) = none) :
    permTrace t ht σ s =
      permTrace t ht σ.removeNone (update (s ∘ some) a (s (some a) * s none)) := by
  set σ' : Perm β := σ.removeNone with hσ'
  set s' := update (s ∘ some) a (s (some a) * s none) with hs'
  have hanone : some (σ' a) = σ none := removeNone_none σ ha
  have hother : ∀ c, c ≠ a → some (σ' c) = σ (some c) := fun c hc =>
    removeNone_apply_of_ne σ fun h => hc (Option.some_injective _ (σ.injective (h.trans ha.symm)))
  -- the products along the first `k` steps
  have key : ∀ k c, ∃ K, (k = 0 ↔ K = 0) ∧ σ^[K] (some c) = some (σ'^[k] c) ∧
      orbitProd σ s K (some c) = orbitProd σ' s' k c ∧
      ∀ j, 0 < j → j < K → (σ^[j] (some c) = none ∨
        ∃ i, 0 < i ∧ i < k ∧ σ^[j] (some c) = some (σ'^[i] c)) := by
    intro k
    induction k with
    | zero => exact fun c => ⟨0, Iff.rfl, rfl, rfl, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro c
      obtain ⟨K, hk0, hK, hP, hj⟩ := ih c
      have old : ∀ j, 0 < j → j ≤ K → (σ^[j] (some c) = none ∨
          ∃ i, 0 < i ∧ i < k + 1 ∧ σ^[j] (some c) = some (σ'^[i] c)) := by
        intro j h0 hle
        rcases lt_or_eq_of_le hle with h | rfl
        · rcases hj j h0 h with h' | ⟨i, hi0, hik, hi⟩
          · exact Or.inl h'
          · exact Or.inr ⟨i, hi0, hik.trans (Nat.lt_succ_self k), hi⟩
        · exact Or.inr ⟨k, Nat.pos_of_ne_zero fun hk => h0.ne' (hk0.1 hk), Nat.lt_succ_self k, hK⟩
      by_cases hc : σ'^[k] c = a
      · refine ⟨K + 2, by omega, ?_, ?_, ?_⟩
        · rw [iterate_succ_apply', iterate_succ_apply', hK, hc, ha, ← hanone, iterate_succ_apply',
            hc]
        · rw [orbitProd_succ, orbitProd_succ, orbitProd_succ, hP, mul_assoc, iterate_succ_apply',
            hK, hc, ha, hs', update_self]
        · intro j h0 hlt
          rcases Nat.lt_or_ge K j with h | h
          · left
            obtain rfl : j = K + 1 := by omega
            rw [iterate_succ_apply', hK, hc, ha]
          · exact old j h0 h
      · refine ⟨K + 1, by omega, ?_, ?_, ?_⟩
        · rw [iterate_succ_apply', iterate_succ_apply', hK, hother _ hc]
        · rw [orbitProd_succ, orbitProd_succ, hP, hK, hs', update_of_ne hc, comp_apply]
        · exact fun j h0 hlt => old j h0 (Nat.lt_succ_iff.1 hlt)
  -- once around a cycle
  have loop : ∀ c, orbitProd σ s (minimalPeriod σ (some c)) (some c) =
        orbitProd σ' s' (minimalPeriod σ' c) c ∧
      ∀ j d, σ^[j] (some c) = some d → σ'.SameCycle c d := by
    intro c
    have hpos := minimalPeriod_perm_pos σ' c
    obtain ⟨K, hk0, hK, hP, hj⟩ := key (minimalPeriod σ' c) c
    have hret : σ^[K] (some c) = some c := by rw [hK, iterate_minimalPeriod]
    have hKpos : 0 < K := Nat.pos_of_ne_zero fun h => hpos.ne' (hk0.2 h)
    have hmin : minimalPeriod σ (some c) = K := by
      refine le_antisymm (IsPeriodicPt.minimalPeriod_le hKpos hret) (not_lt.1 fun hlt => ?_)
      have hper : σ^[minimalPeriod σ (some c)] (some c) = some c := iterate_minimalPeriod
      rcases hj _ (minimalPeriod_perm_pos σ _) hlt with h | ⟨i, hi0, hik, hi⟩
      · rw [hper] at h
        exact Option.some_ne_none _ h
      · rw [hper] at hi
        exact hik.not_ge (IsPeriodicPt.minimalPeriod_le hi0 (Option.some_injective _ hi).symm)
    refine ⟨by rw [hmin, hP], fun j d hd => ?_⟩
    rw [← iterate_mod_minimalPeriod_eq, hmin] at hd
    rcases Nat.eq_zero_or_pos (j % K) with h0 | h0
    · rw [h0] at hd
      rw [← Option.some_injective _ hd]
    · rcases hj _ h0 (Nat.mod_lt _ hKpos) with h | ⟨i, -, -, hi⟩
      · rw [hd] at h
        exact absurd h (Option.some_ne_none _)
      · rw [hd] at hi
        exact (sameCycle_iff_exists_iterate σ' c d).2 ⟨i, (Option.some_injective _ hi).symm⟩
  have hss : ∀ c d, σ.SameCycle (some c) (some d) ↔ σ'.SameCycle c d := by
    refine fun c d => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, hj⟩ := (sameCycle_iff_exists_iterate σ _ _).1 h
      exact (loop c).2 j d hj
    · obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_iterate σ' _ _).1 h
      obtain ⟨K, -, hK, -⟩ := key k c
      exact (sameCycle_iff_exists_iterate σ _ _).2 ⟨K, hK⟩
  let F : Cycles σ' → Cycles σ := Quotient.map some fun c d h => (hss c d).2 h
  have hF : Bijective F := by
    constructor
    · intro q r h
      induction q using Quotient.inductionOn with
      | h c => induction r using Quotient.inductionOn with
        | h d => exact Quotient.sound ((hss c d).1 (Quotient.exact h))
    · intro q
      induction q using Quotient.inductionOn with
      | h c => cases c with
        | some c => exact ⟨⟦c⟧, rfl⟩
        | none =>
          exact ⟨⟦a⟧, Quotient.sound
            ((sameCycle_iff_exists_iterate σ _ _).2 ⟨1, by simpa using ha⟩)⟩
  unfold permTrace
  refine (Fintype.prod_bijective F hF _ _ fun q => ?_).symm
  induction q using Quotient.inductionOn with
  | h c => exact (congrArg t (loop c).1).symm

end Remove

section Alternating

variable {B : Type w} [CommRing B] (t : M → B) (ht : ∀ a b, t (a * b) = t (b * a))

/-- If the alternating sum of trace monomials on `m` points vanishes for all labels, then for
every permutation of a larger set the alternating sum over any `m` points vanishes. -/
theorem sum_sign_permTrace_eq_zero {m : ℕ}
    (hF : ∀ w : Fin m → M, ∑ π : Perm (Fin m), (Perm.sign π : ℤ) • permTrace t ht π w = 0)
    (e : Fin m ↪ α) (σ : Perm α) (s : α → M) :
    ∑ π : Perm (Fin m), (Perm.sign π : ℤ) • permTrace t ht (π.viaEmbedding e * σ) s = 0 := by
  classical
  induction hd : Fintype.card α using Nat.strong_induction_on generalizing α with
  | _ d ih =>
    by_cases hsurj : Surjective e
    · let E : Fin m ≃ α := Equiv.ofBijective e ⟨e.injective, hsurj⟩
      have hvia : ∀ π : Perm (Fin m), π.viaEmbedding e = E.permCongr π := by
        intro π
        ext x
        obtain ⟨i, rfl⟩ := hsurj x
        rw [Perm.viaEmbedding_apply]
        have hi : E.symm (e i) = i := E.symm_apply_apply i
        rw [Equiv.permCongr_apply, hi]
        rfl
      obtain ⟨σ₀, rfl⟩ := E.permCongr.surjective σ
      simp only [hvia, ← permCongr_mul]
      have h := congrArg (fun x => (Perm.sign σ₀ : ℤ) • x) (hF (s ∘ E))
      simp only [Finset.smul_sum, smul_zero] at h
      rw [← Equiv.sum_comp (Equiv.mulRight σ₀)] at h
      simp only [Equiv.coe_mulRight, Perm.sign_mul, Units.val_mul, smul_smul] at h
      refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) h
      rw [permTrace_relabel]
      congr 1
      rw [mul_comm (Perm.sign π : ℤ), ← mul_assoc, ← Units.val_mul, Int.units_mul_self]
      simp
    · simp only [Surjective, not_forall, not_exists] at hsurj
      obtain ⟨x, hx⟩ := hsurj
      let E : Option {y // y ≠ x} ≃ α := Equiv.optionSubtypeNe x
      have hE : E none = x := Equiv.optionSubtypeNe_none x
      obtain ⟨σ₁, rfl⟩ := E.permCongr.surjective σ
      let e' : Fin m ↪ {y // y ≠ x} := ⟨fun i => ⟨e i, hx i⟩, fun i j h =>
        e.injective (congrArg Subtype.val h)⟩
      have he : ∀ i, E.symm (e i) = some (e' i) := fun i => by
        rw [Equiv.symm_apply_eq]; rfl
      let P : Perm (Fin m) → Perm (Option {y // y ≠ x}) := fun π =>
        Equiv.optionCongr (π.viaEmbedding e')
      have hvia : ∀ π : Perm (Fin m), π.viaEmbedding e = E.permCongr (P π) := by
        intro π
        ext y
        by_cases hy : y ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hy
          simp only [P, permCongr_apply, he, optionCongr_apply, Option.map_some,
            Perm.viaEmbedding_apply]
          rfl
        · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hy]
          obtain ⟨o, rfl⟩ := E.surjective y
          cases o with
          | none => simp [P]
          | some c =>
            have hc : c ∉ Set.range e' := fun ⟨i, hi⟩ => hy ⟨i, by
              rw [← hi]; exact (E.symm_apply_eq.1 (he i))⟩
            simp [P, Perm.viaEmbedding_apply_of_notMem _ _ _ hc]
      simp only [hvia, ← permCongr_mul, permTrace_relabel]
      have hcard : Fintype.card {y // y ≠ x} < d := by
        rw [← hd]
        exact Fintype.card_subtype_lt (x := x) (by simp)
      have hrem : ∀ π, (P π * σ₁).removeNone = π.viaEmbedding e' * σ₁.removeNone := by
        intro π
        ext c : 1
        apply Option.some_injective
        rcases ho : σ₁ (some c) with _ | d'
        · rw [removeNone_none _ (by simp [P, ho]), Perm.mul_apply, Perm.mul_apply]
          simp only [P, optionCongr_apply, ← removeNone_none σ₁ ho, Option.map_some]
        · rw [removeNone_some _ ⟨π.viaEmbedding e' d', by simp [P, ho]⟩, Perm.mul_apply,
            Perm.mul_apply, ho]
          simp [P, Option.some_injective _ ((removeNone_some σ₁ ⟨d', ho⟩).trans ho)]
      rcases hn : σ₁ none with _ | b
      · have h := congrArg (t (s (E none)) * ·)
          (ih _ hcard e' σ₁.removeNone (fun c => s (E (some c))) rfl)
        simp only [Finset.mul_sum, mul_zero, mul_smul_comm] at h
        refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) h
        rw [permTrace_option_fixed t ht _ _ (by simp [P, hn]), hrem]
        rfl
      · obtain ⟨a, ha⟩ : ∃ a, σ₁ (some a) = none := by
          obtain ⟨o, ho⟩ := σ₁.surjective none
          cases o with
          | none => simp [hn] at ho
          | some a => exact ⟨a, ho⟩
        refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_)
          (ih _ hcard e' σ₁.removeNone
            (update ((s ∘ E) ∘ some) a ((s ∘ E) (some a) * (s ∘ E) none)) rfl)
        rw [permTrace_option_merge t ht _ _ (a := a) (by simp [P, ha]), hrem]

end Alternating

end InvariantTheory
