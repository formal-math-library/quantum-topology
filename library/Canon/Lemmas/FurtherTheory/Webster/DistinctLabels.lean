import Canon.Lemmas.KLR.GrothendieckRing
import Canon.Lemmas.KLR.ParameterPolynomials
import Canon.Lemmas.KLR.TensorProductAlgebra

/-!
# Arrangements with different black labels

For an arrangement of strands whose black labels are all different, the tensor product algebra has
a character that is `1` on the straight diagram and `0` on the other generating diagrams, as soon as
no double crossing from the arrangement is a multiple of the straight diagram. On the other hand an
arrangement is zero when a black strand of it can be pulled to the left of all strands.

## Main results

* `FurtherTheory.WebsterCups.exists_character`: the character.
* `FurtherTheory.WebsterCups.idem_eq_zero_of_free`: the arrangements with a free strand.
-/

universe u v

namespace FurtherTheory.WebsterCups

open KLR KLR.StendhalAlgebra QuantumGroup
open KLRAlgebra (lo hi)

section Character

variable {I : Type u} {k : Type v} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lam : Fin l → I → ℕ} {ν : Multiset I}

open Classical in
/-- **The character of an arrangement with different labels**: the straight diagram goes to `1` and
the other generating diagrams go to `0`, when no double crossing from the arrangement is a multiple
of the straight diagram. -/
theorem exists_character {s₀ : StendhalTriple lam ν} (hv : ¬ s₀.IsViolated)
    (hinj : Function.Injective s₀.seq.1)
    (hQ : ∀ a, s₀.Adjacent a → (Q (s₀.seq (lo a)) (s₀.seq (hi a))).coeff 0 = 0)
    (hup : ∀ (m : Fin l) (t : StendhalTriple lam ν) (h : s₀.Step m t),
      lam m (s₀.seq h.strand) ≠ 0)
    (hdown : ∀ (m : Fin l) (t : StendhalTriple lam ν) (h : t.Step m s₀),
      lam m (t.seq h.strand) ≠ 0) :
    ∃ χ : TensorProductAlgebra Q lam ν →ₐ[k] k, χ (TensorProductAlgebra.idem Q lam s₀) = 1 := by
  let g : Gen lam ν → k := genMap (fun s => if s = s₀ then 1 else 0) (fun _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ _ _ => 0) fun _ _ _ _ => 0
  have h0 : ∀ s, FreeAlgebra.lift k g (idemF s) = if s = s₀ then 1 else 0 := fun s =>
    FreeAlgebra.lift_ι_apply _ _
  have h1 : ∀ a s, FreeAlgebra.lift k g (dotF a s) = 0 := fun _ _ => FreeAlgebra.lift_ι_apply _ _
  have h2 : ∀ a s h, FreeAlgebra.lift k g (crossF a s h) = 0 := fun _ _ _ =>
    FreeAlgebra.lift_ι_apply _ _
  have h3 : ∀ {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t),
      FreeAlgebra.lift k g (upF h) = 0 := fun _ => FreeAlgebra.lift_ι_apply _ _
  have h4 : ∀ {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t),
      FreeAlgebra.lift k g (downF h) = 0 := fun _ => FreeAlgebra.lift_ι_apply _ _
  have hlabel : ∀ a, s₀.seq (lo a) ≠ s₀.seq (hi a) := fun a h => by
    have := congrArg Fin.val (hinj h)
    simp at this
  have hrel : ∀ ⦃p q : FreeAlgebra k (Gen lam ν)⦄, StendhalAlgebra.Rel Q lam ν p q →
      FreeAlgebra.lift k g p = FreeAlgebra.lift k g q := by
    rintro p q (h | h | h | h)
    · rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
        ⟨a, s, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩
      · by_cases e : s = s₀ <;> simp [h0, e]
      · rw [map_mul, h0, h0, map_zero]
        split_ifs with hs ht
        · exact absurd (hs.trans ht.symm) hst
        all_goals simp
      · rw [finsum_eq_sum_of_fintype, map_sum, map_one]
        simp [h0]
      all_goals simp [h1, h2, h3, h4]
    · rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, h, -, -, rfl, rfl⟩ |
        ⟨a, b, s, ha, hb, -, -, -, rfl, rfl⟩ | ⟨b, m, s, t, h, rfl, rfl⟩ |
        ⟨b, m, s, t, h, rfl, rfl⟩ | ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
        ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ | ⟨m, m', s, t, t', u, e, e', f, f', -, rfl, rfl⟩ |
        ⟨m, m', s, t, t', u, e, e', f, f', -, rfl, rfl⟩ |
        ⟨m, m', s, t, t', u, e, e', f, f', -, rfl, rfl⟩ <;>
      simp [h1, h2, h3, h4]
    · rcases h with ⟨a, s, h, -, rfl, rfl⟩ | ⟨a, s, h, -, rfl, rfl⟩ | ⟨a, s, h, he, rfl, rfl⟩ |
        ⟨a, s, h, he, rfl, rfl⟩ | ⟨a, s, h, he, rfl, rfl⟩ | ⟨a, s, h, he, rfl, rfl⟩ |
        ⟨a, b, s, ha, hb, -, -, rfl, rfl⟩ | ⟨a, b, s, ha, hb, hab, he, -, rfl, rfl⟩
      · simp [h1, h2]
      · simp [h1, h2]
      · have : s ≠ s₀ := fun e => hlabel a (e ▸ he)
        simp [h0, h1, h2, this]
      · have : s ≠ s₀ := fun e => hlabel a (e ▸ he)
        simp [h0, h1, h2, this]
      · simp [h2]
      · rw [map_mul, h2, zero_mul, KLRAlgebra.map_evalTwo, h1, h1, h0,
          KLRAlgebra.evalTwo_zero_zero]
        split_ifs with e
        · subst e
          rw [hQ a h, zero_mul]
        · rw [mul_zero]
      · simp [h2]
      · have : s ≠ s₀ := fun e => by
          have := congrArg Fin.val (hinj (e ▸ he))
          have h2 := congrArg Fin.val hab
          simp at this h2
          omega
        rw [map_add, KLRAlgebra.map_divDiff, h0, if_neg this, KLRAlgebra.divDiff_eq_mul, zero_mul]
        simp [h2]
    · rcases h with ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ |
        ⟨a, m, s, t, u, e, e', f, f', hs, hu, -, rfl, rfl⟩ |
        ⟨a, m, s, t, u, e, e', f, f', hs, hu, -, rfl, rfl⟩ |
        ⟨a, m, r, s, t, e, e', f, f', hr, ht, -, -, rfl, rfl⟩ |
        ⟨a, m, r, s, t, e, e', f, f', hr, ht, -, he, rfl, rfl⟩
      · rw [map_mul, h3, mul_zero, map_mul, map_pow, h0, h1]
        split_ifs with e
        · subst e
          rw [zero_pow (hup m t h), zero_mul]
        · rw [mul_zero]
      · rw [map_mul, h3, zero_mul, map_mul, map_pow, h0, h1]
        split_ifs with e
        · subst e
          rw [zero_pow (hdown m s h), zero_mul]
        · rw [mul_zero]
      · simp [h2, h3]
      · simp [h2, h4]
      · simp [h2, h3, h4]
      · have : s ≠ s₀ := fun e => hlabel a (e ▸ he)
        simp [h0, h2, h3, h4, this]
  refine ⟨TensorProductAlgebra.lift Q lam (StendhalAlgebra.lift Q lam g hrel) fun s h => ?_, ?_⟩
  · rw [StendhalAlgebra.idem, lift_mk, h0, if_neg]
    rintro rfl
    exact hv h
  · rw [TensorProductAlgebra.idem, TensorProductAlgebra.lift_mk, StendhalAlgebra.idem, lift_mk, h0,
      if_pos rfl]

end Character

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ} {ν : Multiset I}

/-- An arrangement is zero when one of its black strands can be pulled to the left across strands
orthogonal to it and across the first red strand, whose weight is `0` on it. -/
theorem idem_eq_zero_of_free (hQ : IsParameterPolynomials C Q) {lam : Fin (l + 1) → I → ℕ} :
    ∀ (p : ℕ) (hp : p < Multiset.card ν) (s : StendhalTriple lam ν), (s.kappa 0 : ℕ) = 0 →
      (∀ m, m ≠ 0 → p < s.kappa m) → lam 0 (s.seq ⟨p, hp⟩) = 0 →
      (∀ q : Fin (Multiset.card ν), (q : ℕ) < p → C.cartan (s.seq q) (s.seq ⟨p, hp⟩) = 0) →
      TensorProductAlgebra.idem Q lam s = 0
  | 0, hp, s, h0, h1, hl, _ => by
    obtain ⟨t, h⟩ := s.exists_step 0 (by omega) fun m hm => Fin.lt_def.2 (by
      rw [h0]
      exact h1 m hm.ne')
    have ht : t.IsViolated := ⟨⟨0, hp⟩, fun m => by
      by_cases hm : m = 0
      · subst hm
        rw [h.kappa_eq]
        exact Nat.succ_pos _
      · rw [h.kappa_eq_of_ne hm]
        exact h1 m hm⟩
    have h2 := TensorProductAlgebra.mk_dot_pow_mul_idem_eq_zero Q lam h ht
    rwa [show h.strand = ⟨0, hp⟩ from Fin.ext h0, hl, pow_zero, one_mul] at h2
  | p + 1, hp, s, h0, h1, hl, hq => by
    let a : Fin (Multiset.card ν - 1) := ⟨p, by omega⟩
    have hlo : lo a = ⟨p, by omega⟩ := Fin.ext rfl
    have hhi : hi a = ⟨p + 1, hp⟩ := Fin.ext rfl
    have hadj : s.Adjacent a := fun m => by
      by_cases hm : m = 0
      · subst hm
        rw [h0, hhi]
        exact (Nat.succ_ne_zero p).symm
      · exact (h1 m hm).ne'
    have hc : C.cartan (s.seq (lo a)) (s.seq (hi a)) = 0 := hq _ (Nat.lt_succ_self p)
    have hne : s.seq (lo a) ≠ s.seq (hi a) := fun e => by
      rw [e, C.cartan_diag] at hc
      norm_num at hc
    have hswap : ∀ q : Fin (Multiset.card ν), (q : ℕ) < p → (s.swap a).seq q = s.seq q :=
      fun q h => congrArg s.seq (Equiv.swap_apply_of_ne_of_ne
        (fun e => by rw [e] at h; exact lt_irrefl _ h)
        (fun e => by rw [e] at h; exact absurd h (by show ¬ p + 1 < p; omega)))
    have hp' : (s.swap a).seq ⟨p, by omega⟩ = s.seq ⟨p + 1, hp⟩ :=
      congrArg s.seq (Equiv.swap_apply_left _ _)
    have ih := idem_eq_zero_of_free hQ p (by omega) (s.swap a) h0
      (fun m hm => (Nat.lt_succ_self p).trans (h1 m hm)) (by rw [hp', hl])
      fun q h => by rw [hp', hswap q h]; exact hq q (h.trans (Nat.lt_succ_self p))
    have h2 := congrArg (TensorProductAlgebra.mk Q lam)
      (StendhalAlgebra.cross_mul_cross_of_ne Q lam hadj hne)
    rw [← StendhalAlgebra.idem_mul_cross Q lam a s hadj, ← mul_assoc, map_mul, map_mul,
      TensorProductAlgebra.mk_idem, ih, mul_zero, zero_mul, hQ.eq_C_of_cartan_eq_zero hc,
      MvPolynomial.C_apply, KLRAlgebra.evalTwo_monomial] at h2
    have hu := hQ.isUnit_coeff _ _ hne
    rw [hc, neg_zero, Int.toNat_zero, Finsupp.single_zero] at hu
    have h3 := h2.symm
    simp only [pow_zero, mul_one, map_smul, Finsupp.coe_zero, Pi.zero_apply] at h3
    exact (smul_eq_zero.1 h3).resolve_left hu.ne_zero

/-- The double crossing of two different strands, the left one without dots. -/
theorem evalTwo_zero_left (hQ : IsParameterPolynomials C Q) {i j : I}
    {A : Type*} [Semiring A] [Algebra k A] (e y : A) :
    KLRAlgebra.evalTwo (Q i j) e 0 y =
      (Q i j).coeff (Finsupp.single 1 (-C.cartan j i).toNat) •
        (e * y ^ (-C.cartan j i).toNat) := by
  rw [KLRAlgebra.evalTwo, Finset.sum_eq_single (Finsupp.single 1 (-C.cartan j i).toNat)]
  · simp
  · intro m hm hne
    by_cases h0 : m 0 = 0
    · refine absurd ?_ hne
      have h := hQ.weight_eq (MvPolynomial.mem_support_iff.1 hm)
      have hd : (C.d j : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (C.d_pos j).ne'
      have h1 : (m 1 : ℤ) = -C.cartan j i := mul_right_cancel₀ hd (by
        rw [h0, Nat.cast_zero, zero_mul, zero_add] at h
        linarith [C.symm i j])
      refine Finsupp.ext fun a => ?_
      fin_cases a
      · simpa using h0
      · show m 1 = Finsupp.single 1 _ 1
        rw [Finsupp.single_eq_same]
        omega
    · rw [zero_pow h0, mul_zero, zero_mul, smul_zero]
  · intro hm
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

end FurtherTheory.WebsterCups
