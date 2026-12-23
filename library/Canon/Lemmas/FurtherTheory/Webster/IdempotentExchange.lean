import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Idempotents with the same ranks are isomorphic

Let `S` be a subspace closed under products of a finite-dimensional algebra `A`, not necessarily
containing the unit. Two idempotents of `S` that have the same rank on every subspace of `A` that
is stable under `S` are isomorphic in `S`.

## Main results

* `FurtherTheory.Webster.exists_exchange`: the isomorphism.
-/

namespace FurtherTheory.Webster

section Linear

variable {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [Module.Finite k V']

/-- If `g ∘ f` is idempotent, its rank is at most that of `f ∘ g`. -/
theorem finrank_map_comp_le {f : V →ₗ[k] V'} {g : V' →ₗ[k] V} (h : g ∘ₗ f ∘ₗ g ∘ₗ f = g ∘ₗ f)
    {U : Submodule k V} {U' : Submodule k V'} (hf : ∀ x ∈ U, f x ∈ U') :
    Module.finrank k (U.map (g ∘ₗ f)) ≤ Module.finrank k (U'.map (f ∘ₗ g)) := by
  refine le_trans (Submodule.finrank_mono (t := (U'.map (f ∘ₗ g)).map g) ?_)
    (Submodule.finrank_map_le _ _)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨f x, hf x hx, rfl⟩, LinearMap.congr_fun h x⟩

/-- The ranks of orthogonal idempotents add up. -/
theorem finrank_map_add [Module.Finite k V] {p q : V →ₗ[k] V} (hp : p ∘ₗ p = p)
    (hq : q ∘ₗ q = q) (hpq : p ∘ₗ q = 0) (hqp : q ∘ₗ p = 0) {U : Submodule k V}
    (hpU : ∀ x ∈ U, p x ∈ U) (hqU : ∀ x ∈ U, q x ∈ U) :
    Module.finrank k (U.map (p + q)) = Module.finrank k (U.map p) + Module.finrank k (U.map q) := by
  have hp' : ∀ x, p (p x) = p x := LinearMap.congr_fun hp
  have hq' : ∀ x, q (q x) = q x := LinearMap.congr_fun hq
  have hpq' : ∀ x, p (q x) = 0 := LinearMap.congr_fun hpq
  have hqp' : ∀ x, q (p x) = 0 := LinearMap.congr_fun hqp
  have h1 : U.map (p + q) = U.map p ⊔ U.map q := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨p x, hpU x hx, by simp [hp', hqp']⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨q x, hqU x hx, by simp [hq', hpq']⟩
  have h2 : U.map p ⊓ U.map q = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨⟨x, -, rfl⟩, ⟨y, -, hy⟩⟩
    rw [← hp', ← hy, hpq']
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (U.map p) (U.map q)
  rw [h2, finrank_bot, add_zero, ← h1] at h3
  exact h3

end Linear

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The rank of the multiplication by an element on a subspace. -/
noncomputable abbrev rankOn (e : A) (J : Submodule k A) : ℕ :=
  Module.finrank k (J.map (LinearMap.mulLeft k e))

open Polynomial in
/-- An element times a polynomial in it lies in every subspace closed under products that contains
it. -/
theorem mul_aeval_mem (S : NonUnitalSubalgebra k A) {c : A} (hc : c ∈ S) (p : k[X]) :
    c * aeval c p ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add]; exact add_mem hp hq
  | monomial n a =>
    have h : c * c ^ n ∈ S := by
      induction n with
      | zero => simpa using hc
      | succ n ih => rw [pow_succ, ← mul_assoc]; exact mul_mem ih hc
    rw [aeval_monomial, ← Algebra.smul_def, mul_smul_comm]
    exact SMulMemClass.smul_mem a h

variable [Module.Finite k A]

/-- If `a * b` is idempotent, its rank is at most that of `b * a`. -/
theorem rankOn_mul_le {a b : A} (h : a * b * (a * b) = a * b) {J J' : Submodule k A}
    (hb : ∀ x ∈ J, b * x ∈ J') : rankOn (a * b) J ≤ rankOn (b * a) J' := by
  rw [rankOn, rankOn, LinearMap.mulLeft_mul, LinearMap.mulLeft_mul]
  refine finrank_map_comp_le (LinearMap.ext fun x => ?_) hb
  simpa [mul_assoc] using congrArg (· * x) h

/-- The ranks of orthogonal idempotents add up. -/
theorem rankOn_add {e f : A} (he : e * e = e) (hf : f * f = f) (hef : e * f = 0) (hfe : f * e = 0)
    {J : Submodule k A} (heJ : ∀ x ∈ J, e * x ∈ J) (hfJ : ∀ x ∈ J, f * x ∈ J) :
    rankOn (e + f) J = rankOn e J + rankOn f J := by
  have h : LinearMap.mulLeft k (e + f) = LinearMap.mulLeft k e + LinearMap.mulLeft k f :=
    map_add (LinearMap.mul k A) e f
  rw [rankOn, h]
  exact finrank_map_add (by rw [← LinearMap.mulLeft_mul, he]) (by rw [← LinearMap.mulLeft_mul, hf])
    (by rw [← LinearMap.mulLeft_mul, hef, LinearMap.mulLeft_zero_eq_zero])
    (by rw [← LinearMap.mulLeft_mul, hfe, LinearMap.mulLeft_zero_eq_zero]) heJ hfJ

/-- An element has rank zero on a subspace exactly when it kills it. -/
theorem rankOn_eq_zero {e : A} {J : Submodule k A} : rankOn e J = 0 ↔ ∀ x ∈ J, e * x = 0 := by
  rw [rankOn, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  exact ⟨fun h x hx => h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

open Polynomial in
/-- An element with a nonzero fixed vector has a multiple that is a nonzero idempotent, and the
factor is a polynomial in the element without constant term. -/
theorem exists_idempotent_of_fixed (S : NonUnitalSubalgebra k A) {c w : A} (hc : c ∈ S)
    (hw : c * w = w) : ∃ z ∈ S, c * z = z * c ∧ c * z * (c * z) = c * z ∧ c * z * w = w := by
  obtain ⟨q, hp, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly k c)
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral c)) 0
  rw [C_0, sub_zero] at hp hq
  set n := rootMultiplicity 0 (minpoly k c)
  have hq0 : q.coeff 0 ≠ 0 := fun h => hq (X_dvd_iff.2 h)
  have h0 : c ^ n * aeval c q = 0 := by
    have := minpoly.aeval k c
    rw [hp, map_mul, map_pow, aeval_X] at this
    exact this
  -- `c ^ n` is a multiple of `c ^ (n + 1)`
  set y : A := aeval c (-(q.coeff 0)⁻¹ • q.divX) with hy
  have h1 : c ^ (n + 1) * y = c ^ n := by
    have h2 : aeval c q = c * aeval c q.divX + algebraMap k A (q.coeff 0) := by
      have := congrArg (aeval c) (X_mul_divX_add q).symm
      rwa [map_add, map_mul, aeval_X, aeval_C] at this
    rw [h2, mul_add, ← mul_assoc, ← pow_succ, add_eq_zero_iff_eq_neg] at h0
    rw [hy, map_smul, mul_smul_comm, h0, smul_neg, neg_smul, neg_neg,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ hq0,
      one_smul]
  have hcy : Commute c y := by
    have := (Commute.all X (-(q.coeff 0)⁻¹ • q.divX)).map (aeval c)
    rwa [aeval_X] at this
  have h3 (m j : ℕ) : c ^ (n + m + j) * y ^ j = c ^ (n + m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' y, ← mul_assoc, show n + m + (j + 1) = m + j + (n + 1) by omega, pow_add,
        mul_assoc (c ^ (m + j)), h1, ← pow_add, ← ih]
      congr 2
      omega
  have hpow (j : ℕ) : c ^ j * w = w := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, hw, ih]
  have hyw (j : ℕ) : y ^ j * w = w := by
    conv_lhs => rw [← hpow (n + 0 + j)]
    rw [← mul_assoc, ← (hcy.pow_pow _ _).eq, h3, hpow]
  have hz : c * (c ^ (n + 1) * y ^ (n + 2)) = c ^ (n + 2) * y ^ (n + 2) := by
    rw [← mul_assoc, ← pow_succ']
  refine ⟨c ^ (n + 1) * y ^ (n + 2), ?_, ?_, ?_, ?_⟩
  · have := mul_aeval_mem S hc (X ^ n * (-(q.coeff 0)⁻¹ • q.divX) ^ (n + 2))
    rwa [map_mul, map_pow, map_pow, aeval_X, ← mul_assoc, ← pow_succ'] at this
  · exact ((Commute.refl c).pow_right _).mul_right (hcy.pow_right _)
  · rw [hz, mul_assoc, ← mul_assoc (y ^ (n + 2)), ← (hcy.pow_pow _ _).eq, mul_assoc, ← mul_assoc,
      ← pow_add, ← mul_assoc, h3 2 (n + 2)]
  · rw [hz, mul_assoc, hyw, hpow]

/-- Two idempotents that have the same rank on every stable subspace, the first one not zero,
have a common nonzero part. -/
theorem exists_exchange_part (S : NonUnitalSubalgebra k A) {e e' : A} (he : e ∈ S) (he' : e' ∈ S)
    (hee : e * e = e) (hee' : e' * e' = e') (he0 : e ≠ 0)
    (h : ∀ J : Submodule k A, (∀ s ∈ S, ∀ x ∈ J, s * x ∈ J) → rankOn e J = rankOn e' J) :
    ∃ u ∈ S, ∃ u' ∈ S, e * u = u ∧ u * e' = u ∧ e' * u' = u' ∧ u' * e = u' ∧
      u * u' * u = u ∧ u' * u * u' = u' ∧ u * u' ≠ 0 := by
  -- a minimal stable subspace that is not killed by `e`
  obtain ⟨J, ⟨hJ, hJe⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule k A))
    {J | (∀ s ∈ S, ∀ x ∈ J, s * x ∈ J) ∧ rankOn e J ≠ 0}
    ⟨⊤, fun _ _ _ _ => Submodule.mem_top, fun h0 => he0 (by
      simpa using rankOn_eq_zero.1 h0 1 Submodule.mem_top)⟩
  -- it is generated by every vector fixed by `e` or by `e'`
  have hgen {v : A} (hv : v ∈ J) (hev : e * v = v ∨ e' * v = v) (hv0 : v ≠ 0) {x : A}
      (hx : x ∈ J) : ∃ s ∈ S, s * v = x := by
    set K : Submodule k A := S.toSubmodule.map (LinearMap.mulRight k v)
    have hK : ∀ s ∈ S, ∀ x ∈ K, s * x ∈ K := by
      rintro s hs _ ⟨t, ht, rfl⟩
      exact ⟨s * t, S.mul_mem hs ht, by simp [mul_assoc]⟩
    have hKJ : K ≤ J := by
      rintro _ ⟨t, ht, rfl⟩
      exact hJ t ht v hv
    have hKe : rankOn e K ≠ 0 := by
      rcases hev with hev | hev
      · exact fun h0 => hv0 (by rw [← hev, rankOn_eq_zero.1 h0 v ⟨e, he, hev⟩])
      · rw [h K hK]
        exact fun h0 => hv0 (by rw [← hev, rankOn_eq_zero.1 h0 v ⟨e', he', hev⟩])
    have hKJ' : K = J := by
      by_contra hne
      exact hmin K ⟨hK, hKe⟩ (lt_of_le_of_ne hKJ hne)
    rw [← hKJ'] at hx
    exact hx
  -- a vector fixed by `e`, one fixed by `e'`, and elements that carry one to the other
  obtain ⟨w, hw, hew, hw0⟩ : ∃ w ∈ J, e * w = w ∧ w ≠ 0 := by
    by_contra! h0
    exact hJe (rankOn_eq_zero.2 fun x hx => h0 _ (hJ e he x hx) (by rw [← mul_assoc, hee]))
  obtain ⟨v, hv, hev, hv0⟩ : ∃ v ∈ J, e' * v = v ∧ v ≠ 0 := by
    by_contra! h0
    exact hJe ((h J hJ).trans
      (rankOn_eq_zero.2 fun x hx => h0 _ (hJ e' he' x hx) (by rw [← mul_assoc, hee'])))
  obtain ⟨s, hs, hsw⟩ := hgen hw (.inl hew) hw0 hv
  obtain ⟨t, ht, htv⟩ := hgen hv (.inr hev) hv0 hw
  obtain ⟨a, haS, hea, hae, hav⟩ : ∃ a ∈ S, e * a = a ∧ a * e' = a ∧ a * v = w :=
    ⟨e * t * e', S.mul_mem (S.mul_mem he ht) he', by simp [← mul_assoc, hee],
      by simp [mul_assoc, hee'], by rw [mul_assoc, hev, mul_assoc, htv, hew]⟩
  obtain ⟨b, hbS, heb, hbe, hbw⟩ : ∃ b ∈ S, e' * b = b ∧ b * e = b ∧ b * w = v :=
    ⟨e' * s * e, S.mul_mem (S.mul_mem he' hs) he, by simp [← mul_assoc, hee'],
      by simp [mul_assoc, hee], by rw [mul_assoc, hew, mul_assoc, hsw, hev]⟩
  obtain ⟨z, hz, hcz, hff, hfw⟩ := exists_idempotent_of_fixed S (S.mul_mem haS hbS)
    (w := w) (by rw [mul_assoc, hbw, hav])
  have hfe : a * b * z * e = a * b * z := by rw [hcz, ← mul_assoc, mul_assoc, hbe]
  have huu : a * b * z * a * (b * z * (a * b * z)) = a * b * z := by
    rw [mul_assoc, ← mul_assoc a, ← mul_assoc a, hff, hff]
  refine ⟨a * b * z * a, S.mul_mem (S.mul_mem (S.mul_mem haS hbS) hz) haS, b * z * (a * b * z),
    S.mul_mem (S.mul_mem hbS hz) (S.mul_mem (S.mul_mem haS hbS) hz), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [← mul_assoc, hea]
  · rw [mul_assoc, hae]
  · simp only [← mul_assoc, heb]
  · rw [mul_assoc, hfe]
  · rw [huu, ← mul_assoc, hff]
  · rw [mul_assoc, huu, mul_assoc, hff]
  · rw [huu]
    exact fun h0 => hw0 (by rw [← hfw, h0, zero_mul])

/-- **Two idempotents of a subspace closed under products that have the same rank on every stable
subspace are isomorphic there.** -/
theorem exists_exchange (S : NonUnitalSubalgebra k A) {e e' : A} (he : e ∈ S) (he' : e' ∈ S)
    (hee : e * e = e) (hee' : e' * e' = e')
    (h : ∀ J : Submodule k A, (∀ s ∈ S, ∀ x ∈ J, s * x ∈ J) → rankOn e J = rankOn e' J) :
    ∃ u ∈ S, ∃ u' ∈ S, e * u = u ∧ u * e' = u ∧ e' * u' = u' ∧ u' * e = u' ∧
      u * u' = e ∧ u' * u = e' := by
  induction hm : rankOn e (⊤ : Submodule k A) using Nat.strong_induction_on generalizing e e' with
  | _ m ih =>
  obtain rfl | he0 := eq_or_ne e 0
  · have h0 := h ⊤ fun _ _ _ _ => Submodule.mem_top
    rw [rankOn_eq_zero.2 fun x _ => zero_mul x] at h0
    have h1 : e' = 0 := by simpa using rankOn_eq_zero.1 h0.symm 1 Submodule.mem_top
    subst h1
    exact ⟨0, zero_mem S, 0, zero_mem S, by simp⟩
  obtain ⟨u, huS, u', huS', heu, hue, heu', hue', huu, huu', hu0⟩ :=
    exists_exchange_part S he he' hee hee' he0 h
  have hf : u * u' * (u * u') = u * u' := by rw [← mul_assoc, huu]
  have hf' : u' * u * (u' * u) = u' * u := by rw [← mul_assoc, huu']
  have hsub {e f : A} (hee : e * e = e) (hff : f * f = f) (hef : e * f = f) (hfe : f * e = f)
      (he : e ∈ S) (hf : f ∈ S) (J : Submodule k A) (hJ : ∀ s ∈ S, ∀ x ∈ J, s * x ∈ J) :
      rankOn e J = rankOn (e - f) J + rankOn f J := by
    rw [← rankOn_add (by simp [mul_sub, sub_mul, *]) hff (by simp [sub_mul, *])
      (by simp [mul_sub, *]) (hJ _ (sub_mem he hf)) (hJ _ hf), sub_add_cancel]
  have hf0 : rankOn (u * u') (⊤ : Submodule k A) ≠ 0 := fun h0 => hu0 (by
    simpa using rankOn_eq_zero.1 h0 1 Submodule.mem_top)
  have h1 : e * (u * u') = u * u' := by rw [← mul_assoc, heu]
  have h2 : u * u' * e = u * u' := by rw [mul_assoc, hue']
  have h3 : e' * (u' * u) = u' * u := by rw [← mul_assoc, heu']
  have h4 : u' * u * e' = u' * u := by rw [mul_assoc, hue]
  -- what is left of `e` and of `e'` has smaller rank
  obtain ⟨x, hx, x', hx', hex, hxe, hex', hxe', hxx, hxx'⟩ :=
    ih (rankOn (e - u * u') (⊤ : Submodule k A))
      (by rw [← hm, hsub hee hf h1 h2 he (S.mul_mem huS huS') ⊤ fun _ _ _ _ => Submodule.mem_top]
          omega)
      (sub_mem he (S.mul_mem huS huS')) (sub_mem he' (S.mul_mem huS' huS))
      (by rw [mul_sub, sub_mul, sub_mul, hee, h1, h2, hf, sub_self, sub_zero])
      (by rw [mul_sub, sub_mul, sub_mul, hee', h3, h4, hf', sub_self, sub_zero]) (fun J hJ => by
        have := h J hJ
        rw [hsub hee hf h1 h2 he (S.mul_mem huS huS') J hJ,
          hsub hee' hf' h3 h4 he' (S.mul_mem huS' huS) J hJ,
          le_antisymm (rankOn_mul_le hf (hJ u' huS')) (rankOn_mul_le hf' (hJ u huS))] at this
        exact Nat.add_right_cancel this) rfl
  have hux' : u * x' = 0 := by
    rw [← hex', ← mul_assoc, mul_sub, hue, ← mul_assoc, huu, sub_self, zero_mul]
  have hux : u' * x = 0 := by
    rw [← hex, ← mul_assoc, mul_sub, hue', ← mul_assoc, huu', sub_self, zero_mul]
  have hxu : x * u' = 0 := by
    rw [← hxe, mul_assoc, sub_mul, heu', huu', sub_self, mul_zero]
  have hxu' : x' * u = 0 := by
    rw [← hxe', mul_assoc, sub_mul, heu, huu, sub_self, mul_zero]
  refine ⟨u + x, add_mem huS hx, u' + x', add_mem huS' hx', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_add, heu, ← hex, ← mul_assoc, mul_sub, hee, h1]
  · rw [add_mul, hue, ← hxe, mul_assoc, sub_mul, hee', h4]
  · rw [mul_add, heu', ← hex', ← mul_assoc, mul_sub, hee', h3]
  · rw [add_mul, hue', ← hxe', mul_assoc, sub_mul, hee, h2]
  · rw [mul_add, add_mul, add_mul, hxu, hux', hxx, add_zero, zero_add, add_sub_cancel]
  · rw [mul_add, add_mul, add_mul, hxu', hux, hxx', add_zero, zero_add, add_sub_cancel]

end FurtherTheory.Webster
