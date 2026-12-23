import Canon.Lemmas.QuantumTorus.InverseParameter
import Canon.Lemmas.QuantumTorus.MutationFractionField

/-!
# Existence and uniqueness of the mutation automorphisms of a quantum torus

Everything here is a helper for proofs; no notion of the library is defined in this file.

Let `ω` be a skew-symmetric form on a group `L` and `b` a vector on which the form does not
vanish.  The values of `ω b` are the multiples of the least positive one, `d`.  There is exactly
one automorphism of the skew field of fractions of the quantum torus of `ω` that fixes the
generators `X ^ a` with `ω b a = 0` and sends those with `ω b a = -d` to `X ^ a + X ^ (a + ε b)`.

## Main results

* `Published2.QuantumTorus.exists_isLeast_dvd`: the least positive value of an additive map to
  the integers divides all its values.
* `Published2.QuantumTorus.exists_mutation`: the automorphism, with its values on all generators.
* `Published2.QuantumTorus.algEquiv_ext_mutation`: its uniqueness.
* `Published2.QuantumTorus.existsUnique_mutation`: both in one statement.
* `Published2.QuantumTorus.existsUnique_dilogConjugation`: the conjugation by the quantum
  dilogarithm, by the products that it multiplies the generators with.
-/

namespace Published2.QuantumTorus

open Skein Skein.QuantumTorus

/-- The least positive value of a non-zero additive map to the integers divides all its
values. -/
theorem exists_isLeast_dvd {L : Type*} [AddCommGroup L] {f : L →+ ℤ} (hf : f ≠ 0) :
    ∃ d : ℤ, IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range f} d ∧ ∀ a, d ∣ f a := by
  obtain ⟨a₀, ha₀⟩ : ∃ a, f a ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (AddMonoidHom.ext h)
  have hne : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ Set.range f := by
    rcases lt_or_gt_of_ne ha₀ with h | h
    · exact ⟨(f a₀).natAbs, Int.natAbs_pos.2 ha₀, -a₀, by rw [map_neg]; omega⟩
    · exact ⟨(f a₀).natAbs, Int.natAbs_pos.2 ha₀, a₀, by omega⟩
  classical
  obtain ⟨hd0, a₁, ha₁⟩ := Nat.find_spec hne
  have hmin : ∀ n : ℤ, 0 < n → n ∈ Set.range f → (Nat.find hne : ℤ) ≤ n := by
    intro n hn hr
    have h := Nat.find_min' hne (m := n.toNat)
      ⟨by omega, by rwa [Int.toNat_of_nonneg hn.le]⟩
    omega
  refine ⟨Nat.find hne, ⟨⟨by exact_mod_cast hd0, a₁, ha₁⟩, fun n hn => hmin n hn.1 hn.2⟩,
    fun a => Int.dvd_of_emod_eq_zero ?_⟩
  have hd0' : (0 : ℤ) < Nat.find hne := by exact_mod_cast hd0
  have h1 := Int.emod_nonneg (f a) hd0'.ne'
  have h2 := Int.emod_lt_of_pos (f a) hd0'
  by_contra h0
  have h3 := hmin (f a % Nat.find hne) (lt_of_le_of_ne h1 (Ne.symm h0))
    ⟨a - (f a / Nat.find hne) • a₁, by
      rw [map_sub, map_zsmul, ha₁, smul_eq_mul, Int.emod_def, mul_comm]⟩
  omega

variable {R : Type*} [CommRing R] [IsDomain R] {v : Rˣ} {L : Type*} [AddCommGroup L]
  [UniqueSums L] {ω : L →+ L →+ ℤ}

/-- The mutation automorphism of the skew field of fractions of a quantum torus, with its values
on all generators: for a skew-symmetric form `ω`, a vector `b` with least positive value `d` of
`ω b`, and a sign `ε`, the generator `X ^ a` is multiplied on the left by the ratio of the finite
quantum dilogarithm of `X ^ (ε b)` for the integer `-ω b a / d`. -/
theorem exists_mutation (hω : ∀ a c, ω a c = -ω c a) {b : L} {d : ℤ}
    (hd : IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} d) (hdvd : ∀ a, d ∣ ω b a) (ε : ℤˣ) :
    ∃ ρ : FractionField R v ω ≃ₐ[R] FractionField R v ω, ∀ a,
      ρ (toFractionField v ω (e v ω a)) =
        dilogRatio (v ^ ((ε : ℤ) * d)) (toFractionField v ω (e v ω ((ε : ℤ) • b)))
          (-(ω b a / d)) * toFractionField v ω (e v ω a) := by
  obtain ⟨⟨hd0, a₁, ha₁⟩, -⟩ := hd
  have hself : ω b b = 0 := by
    have h := hω b b
    omega
  let s : L →+ ℤ := AddMonoidHom.mk' (fun a => -(ω b a / d)) fun a c => by
    rw [map_add, Int.add_ediv_of_dvd_left (hdvd a)]
    ring
  have hs : ∀ a, s a = -(ω b a / d) := fun _ => rfl
  have hsd : ∀ a, d * s a = -ω b a := fun a => by
    rw [hs, mul_neg, Int.mul_ediv_cancel' (hdvd a)]
  have hdir : DilogTwist.IsDirection v (v ^ ((ε : ℤ) * d)) ω ((ε : ℤ) • b) s := by
    refine ⟨?_, fun k => ?_⟩
    · rw [hs, map_zsmul, hself, smul_zero, Int.zero_ediv, neg_zero]
    · rw [← zpow_mul, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, hω k b, smul_eq_mul,
        smul_eq_mul]
      congr 1
      linear_combination (-2 * (ε : ℤ)) * hsd k
  let ℓ : L →+ ℤ := -((ε : ℤ) • ω a₁)
  have hε : (ε : ℤ) * (ε : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hℓ : 0 < ℓ ((ε : ℤ) • b) := by
    have h : ℓ ((ε : ℤ) • b) = d := by
      rw [AddMonoidHom.neg_apply, AddMonoidHom.zsmul_apply, map_zsmul, hω a₁ b, ha₁, smul_eq_mul,
        smul_eq_mul]
      linear_combination d * hε
    rw [h]
    exact hd0
  exact ⟨mutationEquiv (v ^ ((ε : ℤ) * d)) ((ε : ℤ) • b) s hdir ℓ hℓ, fun a =>
    mutationEquiv_e _ _ s hdir ℓ hℓ a⟩

/-- Two automorphisms of the skew field of fractions of a quantum torus are equal when they agree
on the generators `X ^ a` with `ω b a = 0` and on those with `ω b a = -d`, for a value `d` of
`ω b` that divides all its values. -/
theorem algEquiv_ext_mutation {b : L} {d : ℤ} (hd : d ∈ Set.range (ω b))
    (hdvd : ∀ a, d ∣ ω b a) {ρ σ : FractionField R v ω ≃ₐ[R] FractionField R v ω}
    (h : ∀ a, ω b a = 0 ∨ ω b a = -d →
      ρ (toFractionField v ω (e v ω a)) = σ (toFractionField v ω (e v ω a))) : ρ = σ := by
  obtain ⟨a₁, ha₁⟩ := hd
  have key : (ρ : FractionField R v ω →ₐ[R] FractionField R v ω) = σ := by
    refine FractionField.algHom_ext_e fun a => ?_
    have hcl := DilogTwist.agree_closure (ι := toFractionField v ω)
      (ρ : FractionField R v ω →ₐ[R] FractionField R v ω) σ {a | ω b a = 0 ∨ ω b a = -d} h
    refine hcl a ?_
    have ha : a = (ω b a / d) • a₁ + (a - (ω b a / d) • a₁) := by abel
    rw [ha]
    refine add_mem (zsmul_mem ?_ _) (AddSubgroup.subset_closure (Or.inl ?_))
    · rw [← neg_neg a₁]
      exact neg_mem (AddSubgroup.subset_closure (Or.inr (by rw [map_neg, ha₁])))
    · rw [map_sub, map_zsmul, ha₁, smul_eq_mul, Int.ediv_mul_cancel (hdvd a), sub_self]
  exact AlgEquiv.ext fun x => DFunLike.congr_fun key x

/-- A quotient of the opposite of a non-zero integer by that integer. -/
theorem neg_ediv_eq_one {d : ℤ} (hd : d ≠ 0) {n : ℤ} (hn : n = -d) : -(n / d) = 1 := by
  rw [hn, Int.neg_ediv_of_dvd dvd_rfl, Int.ediv_self hd, neg_neg]

/-- The value of the mutation automorphism on a generator `X ^ a` with `ω b a = -d` is
`X ^ a + X ^ (a + ε b)`. -/
theorem dilogRatio_one_mul {a b : L} {d : ℤ} (ha : ω b a = -d) (ε : ℤˣ) :
    dilogRatio (v ^ ((ε : ℤ) * d)) (toFractionField v ω (e v ω ((ε : ℤ) • b))) 1 *
        toFractionField v ω (e v ω a) =
      (toFractionField v ω (e v ω a) + toFractionField v ω (e v ω (a + (ε : ℤ) • b)) :
        FractionField R v ω) := by
  rw [dilogRatio_one, add_mul, one_mul, smul_mul_assoc, FractionField.toFractionField_e_mul,
    smul_smul, ← Units.val_mul, ← zpow_add, map_zsmul, AddMonoidHom.zsmul_apply, ha, smul_eq_mul,
    mul_neg, add_neg_cancel, zpow_zero, Units.val_one, one_smul, add_comm a]

/-- **Existence and uniqueness of the mutation automorphism**: for a skew-symmetric form `ω`, a
vector `b` with `ω b ≠ 0` and a sign `ε` there is exactly one automorphism of the skew field of
fractions of the quantum torus that fixes `X ^ a` when `ω b a = 0` and sends `X ^ a` to
`X ^ a + X ^ (a + ε b)` when `-ω b a` is the least positive value of `ω b`. -/
theorem existsUnique_mutation (hω : ∀ a c, ω a c = -ω c a) {b : L} (hb : ω b ≠ 0) (ε : ℤˣ) :
    ∃! ρ : FractionField R v ω ≃ₐ[R] FractionField R v ω, ∀ a,
      (ω b a = 0 → ρ (toFractionField v ω (e v ω a)) = toFractionField v ω (e v ω a)) ∧
      (IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} (-ω b a) →
        ρ (toFractionField v ω (e v ω a)) =
          toFractionField v ω (e v ω a) + toFractionField v ω (e v ω (a + (ε : ℤ) • b))) := by
  obtain ⟨d, hd, hdvd⟩ := exists_isLeast_dvd hb
  have hd0 : d ≠ 0 := hd.1.1.ne'
  obtain ⟨ρ, hρ⟩ := exists_mutation (R := R) (v := v) hω hd hdvd ε
  refine ⟨ρ, fun a => ⟨fun ha => ?_, fun ha => ?_⟩, fun σ hσ => ?_⟩
  · rw [hρ, ha, Int.zero_ediv, neg_zero, dilogRatio_zero, one_mul]
  · have hda : ω b a = -d := by
      have h := ha.unique hd
      omega
    rw [hρ, neg_ediv_eq_one hd0 hda, dilogRatio_one_mul hda]
  · refine algEquiv_ext_mutation hd.1.2 hdvd fun a ha => ?_
    rcases ha with ha | ha
    · rw [(hσ a).1 ha, hρ, ha, Int.zero_ediv, neg_zero, dilogRatio_zero, one_mul]
    · rw [(hσ a).2 (by rwa [ha, neg_neg]), hρ, neg_ediv_eq_one hd0 ha, dilogRatio_one_mul ha]

/-- **Existence and uniqueness of the conjugation by the quantum dilogarithm**: for a skew-symmetric
form `ω`, a vector `b` and a positive integer `m` that divides all values of `ω b` there is exactly
one automorphism of the skew field of fractions of the quantum torus that multiplies `X ^ a` on the
right by the product of the `1 + v ^ (m (2 p + 1)) X ^ b` for `p < r` whenever `ω a b = -(r m)`. -/
theorem existsUnique_dilogConjugation (hω : ∀ a c, ω a c = -ω c a) (b : L) {m : ℕ} (hm0 : 0 < m)
    (hm : ∀ a, (m : ℤ) ∣ ω b a) :
    ∃! μ : FractionField R v ω ≃ₐ[R] FractionField R v ω, ∀ (a : L) (r : ℕ),
      ω a b = -(r * m) → μ (toFractionField v ω (e v ω a)) = toFractionField v ω (e v ω a) *
        ((List.range r).map fun p : ℕ => (1 : FractionField R v ω) +
          (v : R) ^ (m * (2 * p + 1)) • toFractionField v ω (e v ω b)).prod := by
  have hm0' : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hbb : ω b b = 0 := by
    have h := hω b b
    omega
  refine existsUnique_of_exists_of_unique ?_ fun μ ν hμ hν => ?_
  · by_cases hb : ω b = 0
    · refine ⟨AlgEquiv.refl, fun a r hr => ?_⟩
      have h0 : r = 0 := by
        rw [hω a b, hb, AddMonoidHom.zero_apply, neg_zero, eq_comm, neg_eq_zero] at hr
        exact_mod_cast (mul_eq_zero.1 hr).resolve_right hm0'
      rw [h0, List.range_zero, List.map_nil, List.prod_nil, mul_one]
      rfl
    · let s : L →+ ℤ := AddMonoidHom.mk' (fun a => ω b a / m) fun a c => by
        rw [map_add, Int.add_ediv_of_dvd_left (hm a)]
      have hs : ∀ a, s a = ω b a / m := fun _ => rfl
      have hsm : ∀ a, m * s a = ω b a := fun a => by rw [hs, Int.mul_ediv_cancel' (hm a)]
      have hdir : DilogTwist.IsDirection v (v ^ (-(m : ℤ))) ω b s := by
        refine ⟨by rw [hs, hbb, Int.zero_ediv], fun k => ?_⟩
        rw [← zpow_mul, hω k b]
        congr 1
        linear_combination 2 * hsm k
      obtain ⟨a₁, ha₁⟩ : ∃ a, ω b a ≠ 0 := by
        by_contra h
        push Not at h
        exact hb (AddMonoidHom.ext h)
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : L →+ ℤ, 0 < ℓ b := by
        have h := hω a₁ b
        rcases lt_or_gt_of_ne ha₁ with h1 | h1
        · exact ⟨ω a₁, by omega⟩
        · exact ⟨-ω a₁, by rw [AddMonoidHom.neg_apply]; omega⟩
      refine ⟨mutationEquiv (v ^ (-(m : ℤ))) b s hdir ℓ hℓ, fun a r hr => ?_⟩
      have hsr : s a = r := by
        have h := hsm a
        rw [← neg_neg (ω b a), ← hω a b, hr, neg_neg, mul_comm] at h
        exact mul_right_cancel₀ hm0' h
      have hcomm : toFractionField v ω (e v ω a) * toFractionField v ω (e v ω b) =
          ((((v ^ m) ^ (2 * (-(r : ℤ))) : Rˣ) : R) • toFractionField v ω (e v ω b)) *
            (toFractionField v ω (e v ω a) : FractionField R v ω) := by
        rw [smul_mul_assoc, ← map_mul, ← map_mul, e_mul_e_comm, map_smul, hω b a, hr,
          ← zpow_natCast, ← zpow_mul]
        congr 4
        ring
      have hfac : ∀ p : ℕ, (v : R) ^ (m * (2 * p + 1)) = ((v ^ m : Rˣ) : R) ^ (2 * p + 1) :=
        fun p => by rw [Units.val_pow_eq_pow_val, ← pow_mul]
      simp only [hfac]
      rw [mutationEquiv_e, hsr, dilogRatio_natCast, zpow_neg, zpow_natCast,
        ← mul_dilogPoly_of_comm_neg hcomm, dilogPoly_eq_prod_range]
  · have key : (μ : FractionField R v ω →ₐ[R] FractionField R v ω) = ν := by
      refine FractionField.algHom_ext_e fun a => ?_
      have hcl := DilogTwist.agree_closure (ι := toFractionField v ω)
        (μ : FractionField R v ω →ₐ[R] FractionField R v ω) ν {a | 0 ≤ ω b a} fun a ha => by
          have hr : ω a b = -(((ω b a / m).toNat : ℕ) * m) := by
            rw [Int.toNat_of_nonneg (Int.ediv_nonneg ha (by positivity)),
              Int.ediv_mul_cancel (hm a), hω a b]
          exact (hμ a _ hr).trans (hν a _ hr).symm
      rcases le_total 0 (ω b a) with h | h
      · exact hcl a (AddSubgroup.subset_closure h)
      · refine hcl a ?_
        rw [← neg_neg a]
        refine neg_mem (AddSubgroup.subset_closure ?_)
        change 0 ≤ ω b (-a)
        rw [map_neg]
        omega
    exact AlgEquiv.ext fun x => DFunLike.congr_fun key x

end Published2.QuantumTorus
