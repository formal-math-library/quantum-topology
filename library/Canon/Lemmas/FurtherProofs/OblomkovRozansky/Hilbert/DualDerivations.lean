/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.LinearCombination

/-!
# Functions with dual derivations

Let functions `μ i` on a noetherian ring over `ℚ` have derivations `D i` with
`D i (μ j) = δ i j`, as the coordinates of a smooth map do locally. Then they are a weakly regular
sequence in every order, and if each maximal ideal over them has coordinates, they generate a
radical ideal. Both facts are usually deduced from the regularity of smooth algebras; here they
follow from Krull's intersection theorem.

## Main results

* `OblomkovRozansky.isWeaklyRegular_of_derivation`.
* `OblomkovRozansky.isRadical_of_derivation`.
-/

open RingTheory.Sequence

namespace OblomkovRozansky

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- A derivation that carries the generators of an ideal into it preserves it. -/
theorem derivation_mem_span (D : Derivation k R R) {s : Set R}
    (h : ∀ a ∈ s, D a ∈ Ideal.span s) {a : R} (ha : a ∈ Ideal.span s) : D a ∈ Ideal.span s := by
  induction ha using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a hs ha =>
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_right _ _ hs)

variable [Algebra ℚ R]

/-- Positive integers are units. -/
theorem isUnit_natCast_succ (N : ℕ) : IsUnit ((N + 1 : ℕ) : R) := by
  have h : IsUnit ((N + 1 : ℕ) : ℚ) := isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 N.succ_ne_zero)
  simpa using h.map (algebraMap ℚ R)

/-- A function with derivative one is not a zero divisor modulo an ideal that the derivation
preserves. -/
theorem mem_of_mul_mem_of_derivation [IsNoetherianRing R] (D : Derivation k R R) {I : Ideal R}
    (hI : ∀ a ∈ I, D a ∈ I) {x : R} (hx : D x = 1) {a : R} (ha : x * a ∈ I) : a ∈ I := by
  have hD : ∀ N : ℕ, x * D^[N + 1] a + (N + 1 : ℕ) * D^[N] a ∈ I := by
    intro N
    induction N with
    | zero =>
      have := hI _ ha
      rw [D.leibniz, hx] at this
      simpa using this
    | succ N ih =>
      have := hI _ ih
      rw [map_add, D.leibniz, D.leibniz, hx, D.map_natCast, ← Function.iterate_succ_apply' D,
        ← Function.iterate_succ_apply' D] at this
      convert this using 1
      simp only [smul_eq_mul]
      push_cast
      ring
  have hpow : ∀ N : ℕ, ∃ b, a - x ^ N * b ∈ I := by
    suffices h : ∀ N : ℕ, ∃ c, a - x ^ N * (c * D^[N] a) ∈ I from fun N =>
      let ⟨c, hc⟩ := h N
      ⟨_, hc⟩
    intro N
    induction N with
    | zero => exact ⟨1, by simp⟩
    | succ N ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨u, hu⟩ := (isUnit_natCast_succ (R := R) N).exists_right_inv
      refine ⟨-(c * u), ?_⟩
      convert add_mem hc (Ideal.mul_mem_left I (x ^ N * c * u) (hD N)) using 1
      linear_combination (-(x ^ N * c * D^[N] a)) * hu
  have hmem : (Ideal.Quotient.mk I a : R ⧸ I) ∈
      (⨅ i : ℕ, Ideal.span {x} ^ i • ⊤ : Submodule R (R ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro N
    obtain ⟨b, hb⟩ := hpow N
    rw [Ideal.Quotient.eq.2 hb, map_mul, ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) N) trivial
  obtain ⟨⟨r, hr⟩, hra⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (Ideal.span {x}) _).1 hmem
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 hr
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hra, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_right_comm]
  exact Ideal.mul_mem_right _ _ ha

variable {ι : Type*} [DecidableEq ι]

/-- Functions with dual derivations form a weakly regular sequence, in every order. -/
theorem isWeaklyRegular_of_derivation [IsNoetherianRing R] {μ : ι → R}
    {D : ι → Derivation k R R} (h : ∀ i j, D i (μ j) = if i = j then 1 else 0) {l : List ι}
    (hl : l.Nodup) : IsWeaklyRegular R (l.map μ) where
  regular_mod_prev i hi := by
    have hi' : i < l.length := by simpa using hi
    rw [List.getElem_map, ← List.map_take, Ideal.smul_eq_mul, Ideal.mul_top]
    refine isSMulRegular_iff_right_eq_zero_of_smul.2 fun a ha => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem] at ha
    refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_of_mul_mem_of_derivation (D l[i]) (fun b hb => ?_)
      ((h _ _).trans (if_pos rfl)) ha)
    refine derivation_mem_span _ (fun c hc => ?_) hb
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    rw [h, if_neg]
    · exact zero_mem _
    · rintro rfl
      obtain ⟨m, hm, e⟩ := List.mem_take_iff_getElem.1 hj
      have := (hl.getElem_inj_iff).1 e
      omega

omit [DecidableEq ι]

/-- A derivation that preserves an ideal preserves its radical. -/
theorem derivation_mem_radical (E : Derivation k R R) {I : Ideal R} (hI : ∀ a ∈ I, E a ∈ I) {a : R}
    (ha : a ∈ I.radical) : E a ∈ I.radical := by
  obtain ⟨N, hN⟩ := ha
  have hstep : ∀ m j : ℕ, a ^ (m + 1) * E a ^ j ∈ I → a ^ m * E a ^ (j + 2) ∈ I := by
    intro m j h
    obtain ⟨u, hu⟩ := (isUnit_natCast_succ (R := R) m).exists_left_inv
    have hj : E a * E (E a ^ j) = (j : R) * E a ^ j * E (E a) := by
      cases j with
      | zero => simp
      | succ j => simp [E.leibniz_pow]; ring
    have h' := sub_mem (Ideal.mul_mem_left I (u * E a) (hI _ h))
      (Ideal.mul_mem_left I (u * j * E (E a)) h)
    have hm : E (a ^ (m + 1)) = (m + 1 : ℕ) * a ^ m * E a := by
      rw [E.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, mul_assoc]
    rw [E.leibniz, hm] at h'
    convert h' using 1
    simp only [smul_eq_mul]
    linear_combination (-(a ^ m * E a ^ (j + 2))) * hu - u * a ^ (m + 1) * hj
  have hall : ∀ m j : ℕ, a ^ m * E a ^ j ∈ I → E a ^ (j + 2 * m) ∈ I := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro j h
      convert ih _ (hstep m j h) using 2
      ring
  exact ⟨0 + 2 * N, hall N 0 (by simpa using hN)⟩

omit [Algebra ℚ R] in
theorem derivation_sum_apply {τ : Type*} (s : Finset τ) (d : τ → Derivation k R R) (a : R) :
    (∑ i ∈ s, d i) a = ∑ i ∈ s, d i a :=
  map_sum ((Pi.evalAddMonoidHom _ a).comp Derivation.coeFnAddMonoidHom) d s

omit [Algebra ℚ R] in
/-- A derivation lowers the order of vanishing by at most one. -/
theorem derivation_mem_pow (D : Derivation k R R) {P : Ideal R} {N : ℕ} {a : R}
    (ha : a ∈ P ^ (N + 1)) : D a ∈ P ^ N := by
  induction N generalizing a with
  | zero => simp
  | succ N ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) fun b c hb hc => ?_
    · rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm c]
      exact add_mem (Ideal.mul_mem_right _ _ hb) (pow_succ P N ▸ Ideal.mul_mem_mul (ih hb) hc)
    · rw [map_add]
      exact add_mem hb hc

omit [Algebra ℚ R] in
/-- The Euler field of coordinates multiplies the functions vanishing to order `N` by `N`, up to
higher order. -/
theorem euler_sub_mem_pow (E : Derivation k R R) {P : Ideal R} (hE : ∀ a, E a ∈ P)
    (h1 : ∀ a ∈ P, E a - a ∈ P ^ 2) (N : ℕ) {a : R} (ha : a ∈ P ^ N) :
    E a - N * a ∈ P ^ (N + 1) := by
  induction N generalizing a with
  | zero => simpa using hE a
  | succ N ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) fun b c hb hc => ?_
    · have h₁ : b * (E c - c) ∈ P ^ (N + 1 + 1) := by
        rw [add_assoc, pow_add]
        exact Ideal.mul_mem_mul hb (h1 c hc)
      have h₂ : (E b - N * b) * c ∈ P ^ (N + 1 + 1) := by
        rw [pow_succ P (N + 1)]
        exact Ideal.mul_mem_mul (ih hb) hc
      convert add_mem h₁ h₂ using 1
      rw [E.leibniz]
      simp only [smul_eq_mul]
      push_cast
      ring
    · convert add_mem hb hc using 1
      rw [map_add]
      ring

variable [Fintype ι] [DecidableEq ι] {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- Functions with dual derivations generate a radical ideal if each maximal ideal that contains
them has coordinates, that is generators with dual derivations. -/
theorem isRadical_of_derivation [IsNoetherianRing R] {μ : ι → R} {D : ι → Derivation k R R}
    (h : ∀ i j, D i (μ j) = if i = j then 1 else 0)
    (hP : ∀ P : Ideal R, P.IsMaximal → (∀ i, μ i ∈ P) →
      ∃ (y : τ → R) (d : τ → Derivation k R R),
        Ideal.span (Set.range y) = P ∧ ∀ i j, d i (y j) = if i = j then 1 else 0) :
    (Ideal.span (Set.range μ)).IsRadical := by
  set I := Ideal.span (Set.range μ)
  intro a ha
  by_contra hne
  have htop : Ideal.torsionOf R (R ⧸ I) (Ideal.Quotient.mk I a) ≠ ⊤ := fun e => hne <| by
    have h1 : (1 : R) ∈ Ideal.torsionOf R (R ⧸ I) (Ideal.Quotient.mk I a) := e ▸ trivial
    rw [Ideal.mem_torsionOf_iff, one_smul] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  have hsmul : ∀ r : R, r • (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (r * a) := fun r => by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
  obtain ⟨P, hPmax, hPle⟩ := Ideal.exists_le_maximal _ htop
  have hμ : ∀ i, μ i ∈ P := fun i => hPle <| by
    rw [Ideal.mem_torsionOf_iff, hsmul]
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i)))
  obtain ⟨y, d, hy, hd⟩ := hP P hPmax hμ
  have hIP : I ≤ P := Ideal.span_le.2 (Set.range_subset_iff.2 hμ)
  -- the Euler field
  let E : Derivation k R R := ∑ i, y i • d i
  have hE : ∀ a, E a = ∑ i, y i * d i a := fun a => by
    simp [E, derivation_sum_apply]
  have hEP : ∀ a, E a ∈ P := fun a => by
    rw [hE]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (hy ▸ Ideal.subset_span (Set.mem_range_self i))
  have hE1 : ∀ a ∈ P, E a - a ∈ P ^ 2 := fun a ha => by
    rw [← hy] at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨j, rfl⟩ := ha
      simp [hE, hd]
    | zero => simp
    | add a b _ _ ha hb =>
      convert add_mem ha hb using 1
      rw [map_add]
      ring
    | smul r a hs ha =>
      convert add_mem (Ideal.mul_mem_left (P ^ 2) r ha)
        (sq P ▸ Ideal.mul_mem_mul (hEP r) (hy.le hs)) using 1
      simp only [smul_eq_mul, E.leibniz]
      ring
  -- the derivations that preserve the functions
  let F : τ → Derivation k R R := fun i => d i - ∑ j, d i (μ j) • D j
  have hF : ∀ i a, F i a = d i a - ∑ j, d i (μ j) * D j a := fun i a => by
    simp [F, derivation_sum_apply]
  have hFI : ∀ i, ∀ a ∈ I, F i a ∈ I := fun i a ha => by
    refine derivation_mem_span _ (fun b hb => ?_) ha
    obtain ⟨j, rfl⟩ := hb
    rw [hF]
    simp [h]
  have hall : ∀ N : ℕ, I.radical ≤ P ^ (N + 1) ⊔ I := by
    intro N
    induction N with
    | zero => simpa using le_sup_of_le_left (hPmax.isPrime.radical_le_iff.2 hIP)
    | succ N ih =>
      intro a ha
      obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 (ih ha)
      refine add_mem ?_ (Submodule.mem_sup_right hc)
      have hbr : b ∈ I.radical := by
        simpa using sub_mem ha (Ideal.le_radical hc)
      have h₁ : ∑ i, y i * F i b ∈ P ^ (N + 1 + 1) ⊔ I := sum_mem fun i _ => by
        obtain ⟨b', hb', c', hc', e⟩ :=
          Submodule.mem_sup.1 (ih (derivation_mem_radical (F i) (hFI i) hbr))
        rw [← e, mul_add]
        refine add_mem (Submodule.mem_sup_left ?_)
          (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hc'))
        rw [pow_succ' P (N + 1)]
        exact Ideal.mul_mem_mul (hy ▸ Ideal.subset_span (Set.mem_range_self i)) hb'
      have h₂ : ∑ j, E (μ j) * D j b ∈ P ^ (N + 1 + 1) ⊔ I := sum_mem fun j _ => by
        rw [show E (μ j) * D j b = (E (μ j) - μ j) * D j b + μ j * D j b by ring]
        refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j))))
        rw [show N + 1 + 1 = 2 + N by ring, pow_add]
        exact Ideal.mul_mem_mul (hE1 _ (hμ j)) (derivation_mem_pow (D j) hb)
      have h₃ : E b - (N + 1 : ℕ) * b ∈ P ^ (N + 1 + 1) ⊔ I :=
        Submodule.mem_sup_left (euler_sub_mem_pow E hEP hE1 (N + 1) hb)
      have h₄ : ((N + 1 : ℕ) : R) * b ∈ P ^ (N + 1 + 1) ⊔ I := by
        convert sub_mem (add_mem h₁ h₂) h₃ using 1
        have e : ∑ i, y i * F i b = E b - ∑ j, E (μ j) * D j b := by
          simp only [hF, hE, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [mul_assoc]
        rw [e]
        ring
      obtain ⟨u, hu⟩ := (isUnit_natCast_succ (R := R) N).exists_left_inv
      convert Ideal.mul_mem_left _ u h₄ using 1
      rw [← mul_assoc, hu, one_mul]
  have hmem : (Ideal.Quotient.mk I a : R ⧸ I) ∈ (⨅ i : ℕ, P ^ i • ⊤ : Submodule R (R ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro N
    obtain ⟨b, hb, c, hc, e⟩ := Submodule.mem_sup.1 (hall N ha)
    rw [← e, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hc, add_zero, ← mul_one b, map_mul,
      ← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right N.le_succ hb) trivial
  obtain ⟨⟨r, hr⟩, hra⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff P _).1 hmem
  refine hPmax.ne_top ((Ideal.eq_top_iff_one P).2 ?_)
  have h1r : 1 - r ∈ P := hPle <| by
    rw [Ideal.mem_torsionOf_iff, sub_smul, one_smul, sub_eq_zero]
    exact hra.symm
  simpa using add_mem h1r hr

end OblomkovRozansky
