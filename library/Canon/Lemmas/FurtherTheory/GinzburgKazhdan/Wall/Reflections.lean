/-
Derivatives of the invariants of a reflection group along a root and along other vectors.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.Invariants
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

/-!
# Derivatives of the invariants of a reflection group

The derivative of an invariant along the linear form of a reflection is divisible by the vector that
the reflection reverses.  Nothing else divides all such derivatives: for a prime of the polynomial
algebra some invariant has a derivative along the form that the product of the prime and the
reversed vector does not divide, and for a linear form that belongs to no reflection one that the
prime does not divide.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.IsReflectionFamily`: the reflections of a linear group.

## Main results

* `FurtherTheory.GinzburgKazhdan.IsReflectionFamily.dvd_derivation`: divisibility.
* `FurtherTheory.GinzburgKazhdan.IsReflectionFamily.exists_not_mul_dvd`: nothing more along the form
  of a reflection.
* `FurtherTheory.GinzburgKazhdan.IsReflectionFamily.exists_not_dvd`: nothing along other forms.
-/

noncomputable section

namespace FurtherTheory.GinzburgKazhdan

variable {K Q H W ι : Type*} [Field K] [CharZero K] [AddCommGroup Q] [Module K Q] [CommRing H]
  [Algebra K H] [Group W] {ρ : Representation K W Q} {j : Q →ₗ[K] H} {p : H}

/-- Some vector on which a linear form does not vanish is congruent, modulo a prime, only to its
translates under those elements of a finite group that act trivially modulo the prime. -/
theorem exists_apply_ne_zero_forall_dvd [Finite W] {F : Module.Dual K Q} (hF : F ≠ 0) (p : H) :
    ∃ ν, F ν ≠ 0 ∧ ∀ w, p ∣ j (ρ w ν - ν) → ∀ q, p ∣ j (ρ w q - q) := by
  by_contra! hcon
  let N : Option {w : W // ∃ q, ¬p ∣ j (ρ w q - q)} → Submodule K Q := fun o ↦
    o.elim (LinearMap.ker F) fun w ↦
      ((Ideal.span {p}).restrictScalars K).comap (j ∘ₗ (ρ w.1 - LinearMap.id))
  have hN (w : {w : W // ∃ q, ¬p ∣ j (ρ w q - q)}) (ν : Q) :
      ν ∈ N (some w) ↔ p ∣ j (ρ w.1 ν - ν) := by
    simp [N, Ideal.mem_span_singleton]
  obtain ⟨o, ho⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := N) <|
    Set.eq_univ_of_forall fun ν ↦ by
      by_cases hν : F ν = 0
      · exact Set.mem_iUnion.2 ⟨none, hν⟩
      · obtain ⟨w, hw, hq⟩ := hcon ν hν
        exact Set.mem_iUnion.2 ⟨some ⟨w, hq⟩, (hN _ _).2 hw⟩
  cases o with
  | none => exact hF (LinearMap.ker_eq_top.1 ho)
  | some w =>
    obtain ⟨q, hq⟩ := w.2
    exact hq ((hN w q).1 (ho ▸ Submodule.mem_top))

/-- A family of reflections that contains every element, except the unit, of a linear group that
moves all vectors along one line. -/
structure IsReflectionFamily (ρ : Representation K W Q) (s : ι → W) (root : ι → Module.Dual K Q)
    (c : ι → Q) : Prop where
  /-- Each member is a reflection. -/
  apply_eq i q : ρ (s i) q = q - root i q • c i
  /-- The reversed vector is normalised. -/
  root_apply i : root i (c i) = 2
  /-- Every element that moves all vectors along one line is a member. -/
  exists_eq {w : W} {a : Q} : w ≠ 1 → (∀ q, ρ w q - q ∈ K ∙ a) → ∃ i, w = s i

namespace IsReflectionFamily

variable {s : ι → W} {root : ι → Module.Dual K Q} {c : ι → Q}

/-- A reflection is not the unit. -/
theorem ne_one (h : IsReflectionFamily ρ s root c) (i : ι) : s i ≠ 1 := fun hi ↦ by
  have h1 := h.apply_eq i (c i)
  rw [hi, map_one, Module.End.one_apply, h.root_apply, eq_comm, sub_eq_self] at h1
  have h2 := h.root_apply i
  rw [(smul_eq_zero.1 h1).resolve_left two_ne_zero, map_zero] at h2
  exact two_ne_zero h2.symm

/-- Reflections with proportional linear forms reverse proportional vectors. -/
theorem smul_eq_of_root_eq_smul [Finite W] (h : IsReflectionFamily ρ s root c) {i i' : ι} {t : K}
    (ht : root i' = t • root i) : c i = t • c i' := by
  have h2 : t * root i (c i') = 2 := by
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← ht, h.root_apply]
  have hb : root i (c i - t • c i') = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, h2, h.root_apply, sub_self]
  have hw (q : Q) : ρ (s i * s i') q = q + root i q • (c i - t • c i') := by
    rw [map_mul, Module.End.mul_apply, h.apply_eq i', h.apply_eq i, ht, map_sub, map_smul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have : t * root i q * root i (c i') = 2 * root i q := by
      rw [← h2]; ring
    rw [this]
    module
  have hpow (n : ℕ) (q : Q) : ρ ((s i * s i') ^ n) q = q + (n * root i q) • (c i - t • c i') := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, hw, map_add, map_smul, hb]
      push_cast
      module
  have hn := hpow (Nat.card W) (c i)
  rw [pow_card_eq_one', map_one, Module.End.one_apply, left_eq_add, h.root_apply,
    smul_eq_zero] at hn
  refine sub_eq_zero.1 (hn.resolve_left (mul_ne_zero ?_ two_ne_zero))
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- The reversed vector does not vanish. -/
theorem ne_zero (h : IsReflectionFamily ρ s root c) (i : ι) : c i ≠ 0 := fun h0 ↦ by
  have := h.root_apply i
  rw [h0, map_zero] at this
  exact two_ne_zero this.symm

omit [CharZero K] in
/-- A reflection reverses the vectors along its line. -/
theorem apply_of_mem_span (h : IsReflectionFamily ρ s root c) {i : ι} {q : Q}
    (hq : q ∈ K ∙ c i) : ρ (s i) q = -q := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hq
  rw [h.apply_eq, map_smul, h.root_apply]
  module

variable [MulSemiringAction W H] {D : Module.Dual K Q →ₗ[K] Derivation K H H}

/-- The elements of a group with a reflection family that act trivially modulo a prime: the unit and
at most one reflection. -/
theorem eq_one_or_exists [IsDomain H] (h : IsReflectionFamily ρ s root c)
    (hm : IsPolynomialModel ρ j D) (hp : Prime p) :
    (∀ w, (∀ q, p ∣ j (ρ w q - q)) → w = 1) ∨
      ∃ i, p ∣ j (c i) ∧ ∀ w, (∀ q, p ∣ j (ρ w q - q)) → w = 1 ∨ w = s i := by
  by_cases hall : ∀ w, (∀ q, p ∣ j (ρ w q - q)) → w = 1
  · exact Or.inl hall
  have hspan {a q : Q} (ha : a ≠ 0) (hpa : p ∣ j a) (hpq : p ∣ j q) : q ∈ K ∙ a :=
    hm.mem_span ha (((hp.associated_of_dvd (hm.prime ha) hpa).symm.dvd).trans hpq)
  -- an element that acts trivially is a reflection
  have hrefl {w : W} (hw : ∀ q, p ∣ j (ρ w q - q)) (h1 : w ≠ 1) : ∃ i, w = s i := by
    by_cases hz : ∀ q, ρ w q - q = 0
    · exact h.exists_eq (a := 0) h1 fun q ↦ by simp [hz q]
    · push Not at hz
      obtain ⟨q₀, hq₀⟩ := hz
      exact h.exists_eq h1 fun q ↦ hspan hq₀ (hw q₀) (hw q)
  have hpc {i : ι} (hw : ∀ q, p ∣ j (ρ (s i) q - q)) : p ∣ j (c i) := by
    have := hw (c i)
    rw [h.apply_eq, h.root_apply, sub_sub_cancel_left, map_neg, dvd_neg, map_smul,
      Algebra.smul_def] at this
    exact (hp.dvd_or_dvd this).resolve_left fun h2 ↦
      two_ne_zero (eq_zero_of_prime_dvd_algebraMap hp h2)
  -- the product of two reflections that act trivially is the unit
  have hmul {i i' : ι} (hi : ∀ q, p ∣ j (ρ (s i) q - q)) (hi' : ∀ q, p ∣ j (ρ (s i') q - q)) :
      s i * s i' = 1 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hrefl (w := s i * s i') (fun q ↦ by
      rw [map_mul, Module.End.mul_apply, ← sub_add_sub_cancel _ (ρ (s i') q), map_add]
      exact dvd_add (hi _) (hi' q)) hne
    have hpk : p ∣ j (c k) := hpc fun q ↦ by
      rw [← hk, map_mul, Module.End.mul_apply, ← sub_add_sub_cancel _ (ρ (s i') q), map_add]
      exact dvd_add (hi _) (hi' q)
    have h1 := h.apply_of_mem_span (Submodule.mem_span_singleton_self (c k))
    rw [← hk, map_mul, Module.End.mul_apply,
      h.apply_of_mem_span (hspan (h.ne_zero i') (hpc hi') hpk), map_neg,
      h.apply_of_mem_span (hspan (h.ne_zero i) (hpc hi) hpk), neg_neg, eq_neg_iff_add_eq_zero,
      ← two_smul K] at h1
    exact h.ne_zero k ((smul_eq_zero.1 h1).resolve_left two_ne_zero)
  push Not at hall
  obtain ⟨w₀, hw₀, h1⟩ := hall
  obtain ⟨i, rfl⟩ := hrefl hw₀ h1
  refine Or.inr ⟨i, hpc hw₀, fun w hw ↦ or_iff_not_imp_left.2 fun hw1 ↦ ?_⟩
  obtain ⟨i', rfl⟩ := hrefl hw hw1
  exact mul_left_cancel ((hmul hw₀ hw).trans (hmul hw₀ hw₀).symm)

omit [CharZero K] in
/-- A reflection moves every polynomial by a multiple of the vector that it reverses. -/
theorem dvd_smul_sub [SMulCommClass W K H] (h : IsReflectionFamily ρ s root c)
    (hm : IsPolynomialModel ρ j D) (i : ι) (g : H) : j (c i) ∣ s i • g - g := by
  induction (hm.adjoin_eq_top ▸ Algebra.mem_top : g ∈ Algebra.adjoin K (Set.range j))
    using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨q, rfl⟩ := hg
    rw [hm.smul_apply, h.apply_eq, map_sub, sub_sub_cancel_left, dvd_neg, map_smul,
      Algebra.smul_def]
    exact dvd_mul_left _ _
  | algebraMap t => simp
  | add g g' _ _ hg hg' =>
    rw [smul_add, add_sub_add_comm]
    exact dvd_add hg hg'
  | mul g g' _ _ hg hg' =>
    rw [smul_mul', show s i • g * s i • g' - g * g' =
      (s i • g - g) * s i • g' + g * (s i • g' - g') by ring]
    exact dvd_add (hg.mul_right _) (hg'.mul_left _)

/-- **The derivative of an invariant along the form of a reflection is divisible by the vector that
the reflection reverses.** -/
theorem dvd_derivation [SMulCommClass W K H] (h : IsReflectionFamily ρ s root c)
    (hm : IsPolynomialModel ρ j D) {δ : Module.Dual K Q} {i : ι} (hi : δ ∈ K ∙ root i) {f : H}
    (hf : ∀ w : W, w • f = f) : j (c i) ∣ D δ f := by
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hi
  have hs : (s i)⁻¹ • D (t • root i) f = -D (t • root i) f := by
    rw [hm.smul_derivation, hf, inv_inv, ← Derivation.neg_apply, ← map_neg]
    congr 2
    refine LinearMap.ext fun q ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      h.apply_eq, map_sub, map_smul, h.root_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have h2 := h.dvd_smul_sub hm i (D (t • root i) f)
  rw [inv_smul_eq_iff, smul_neg, eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero] at hs
  rw [hs, ← neg_add', dvd_neg, ← two_smul K, Algebra.smul_def] at h2
  exact ((isUnit_iff_ne_zero.2 (two_ne_zero (α := K))).map (algebraMap K H)).dvd_mul_left.1 h2

variable [Fintype W]

omit [CharZero K] [MulSemiringAction W H] in
/-- Over a reflection that acts trivially modulo a prime a general vector is congruent only to
itself and its mirror image. -/
theorem filter_dvd_eq (h : IsReflectionFamily ρ s root c) {i : ι} (hi : p ∣ j (c i))
    (hone : ∀ w, (∀ q, p ∣ j (ρ w q - q)) → w = 1 ∨ w = s i) {ν : Q}
    (hν : ∀ w, p ∣ j (ρ w ν - ν) → ∀ q, p ∣ j (ρ w q - q)) [DecidableEq W]
    [DecidablePred fun w ↦ p ∣ j (ρ w ν - ν)] :
    ({w | p ∣ j (ρ w ν - ν)} : Finset W) = {1, s i} := by
  ext w
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hw ↦ hone w (hν w hw.2), ?_⟩
  rintro (rfl | rfl)
  · simp
  · refine ⟨Finset.mem_univ _, ?_⟩
    rw [h.apply_eq, sub_sub_cancel_left, map_neg, dvd_neg, map_smul, Algebra.smul_def]
    exact hi.mul_left _

variable [IsDomain H] {δ : Module.Dual K Q}

/-- If the derivatives of all invariants along a vector are divisible by a prime, the vector is zero
or a multiple of a root, and the prime divides the form of that root. -/
theorem exists_of_forall_dvd (h : IsReflectionFamily ρ s root c)
    (hm : IsPolynomialModel ρ j D) (hp : Prime p) (hδ : δ ≠ 0)
    (hf : ∀ f : H, (∀ w : W, w • f = f) → p ∣ D δ f) :
    ∃ i, δ ∈ K ∙ root i ∧ p ∣ j (c i) ∧ ∀ w, (∀ q, p ∣ j (ρ w q - q)) → w = 1 ∨ w = s i := by
  classical
  obtain hone | ⟨i, hi, hone⟩ := h.eq_one_or_exists hm hp
  · obtain ⟨ν, hν, hgen⟩ := exists_apply_ne_zero_forall_dvd (ρ := ρ) (j := j) hδ p
    have hsum := hm.sum_filter_apply_eq_zero hp hf ν
    rw [Finset.sum_eq_single_of_mem 1 (by simp) fun w hw hw1 ↦
      absurd (hone w (hgen w (Finset.mem_filter.1 hw).2)) hw1, map_one] at hsum
    exact absurd hsum hν
  · refine ⟨i, ?_, hi, hone⟩
    by_contra hspan
    have hF : δ + δ ∘ₗ ρ (s i) ≠ 0 := fun h0 ↦ hspan <| Submodule.mem_span_singleton.2
      ⟨δ (c i) / 2, LinearMap.ext fun q ↦ by
        have := LinearMap.congr_fun h0 q
        rw [LinearMap.add_apply, LinearMap.comp_apply, h.apply_eq, map_sub, map_smul,
          LinearMap.zero_apply, smul_eq_mul] at this
        rw [LinearMap.smul_apply, smul_eq_mul]
        linear_combination -this / 2⟩
    obtain ⟨ν, hν, hgen⟩ := exists_apply_ne_zero_forall_dvd (ρ := ρ) (j := j) hF p
    have hsum := hm.sum_filter_apply_eq_zero hp hf ν
    rw [h.filter_dvd_eq hi hone hgen, Finset.sum_pair (h.ne_one i).symm, map_one] at hsum
    exact hν hsum

/-- **The derivative of some invariant along a vector that is no multiple of a root is not divisible
by a given prime.** -/
theorem exists_not_dvd (h : IsReflectionFamily ρ s root c)
    (hm : IsPolynomialModel ρ j D) (hp : Prime p) (hδ : δ ≠ 0) (hroot : ∀ i, δ ∉ K ∙ root i) :
    ∃ f : H, (∀ w : W, w • f = f) ∧ ¬p ∣ D δ f := by
  by_contra! hf
  obtain ⟨i, hi, -⟩ := h.exists_of_forall_dvd hm hp hδ hf
  exact hroot i hi

/-- **The derivative of some invariant along a root is not divisible by the product of a given prime
and the form of the root.** -/
theorem exists_not_mul_dvd (h : IsReflectionFamily ρ s root c)
    (hm : IsPolynomialModel ρ j D) (hp : Prime p) (hδ : δ ≠ 0) {i : ι} (hi : δ ∈ K ∙ root i) :
    ∃ f : H, (∀ w : W, w • f = f) ∧ ¬p * j (c i) ∣ D δ f := by
  classical
  by_contra! hf
  obtain ⟨i', hi', hpi, hone⟩ := h.exists_of_forall_dvd hm hp hδ
    fun f hf' ↦ (dvd_mul_right p _).trans (hf f hf')
  -- the two reflections are equal
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hi
  obtain ⟨t', ht'⟩ := Submodule.mem_span_singleton.1 hi'
  have ht0 : t ≠ 0 := fun h0 ↦ hδ (by rw [← ht, h0, zero_smul])
  have hc := h.smul_eq_of_root_eq_smul (i := i') (i' := i) (t := t⁻¹ * t') <| by
    rw [mul_smul, ht', ← ht, inv_smul_smul₀ ht0]
  have hpc : p ∣ j (c i) := by
    rw [hc, map_smul, Algebra.smul_def] at hpi
    refine (hp.dvd_or_dvd hpi).resolve_left fun h0 ↦ h.ne_zero i' ?_
    rw [hc, eq_zero_of_prime_dvd_algebraMap hp h0, zero_smul]
  -- so the second derivatives are divisible by the prime
  have hf2 : ∀ f : H, (∀ w : W, w • f = f) → p ∣ D δ (D δ f) := fun f hf' ↦ by
    obtain ⟨g, hg⟩ := (mul_dvd_mul_left p hpc).trans (hf f hf')
    rw [hg, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact ⟨p * D δ g + g * (D δ p + D δ p), by ring⟩
  obtain ⟨ν, hν, hgen⟩ := exists_apply_ne_zero_forall_dvd (ρ := ρ) (j := j) hδ p
  have hsum := hm.sum_filter_apply_sq_eq_zero hp hf2 ν
  rw [h.filter_dvd_eq hpi hone hgen, Finset.sum_pair (h.ne_one i').symm, map_one, ← ht',
    Module.End.one_apply, LinearMap.smul_apply, LinearMap.smul_apply, h.apply_eq, map_sub, map_smul,
    h.root_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hsum
  rw [← ht', LinearMap.smul_apply, smul_eq_mul] at hν
  exact hν (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hsum / 2))

end IsReflectionFamily

end FurtherTheory.GinzburgKazhdan
