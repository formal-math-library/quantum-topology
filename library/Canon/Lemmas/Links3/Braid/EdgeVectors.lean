import Canon.Lemmas.Braid.Homological.Rel.KrammerCell

/-!
# The square cell of two neighbouring edges

Over the field of fractions the vector of the square cell of two neighbouring edges is not zero:
otherwise the half turn of the three punctures, a product of half twists, would not act on the
vectors of the triangle cells as it does.
-/

open Braid Braid.LKCover TensorProduct

namespace Published3.LawrenceKrammer

variable (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
  [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] {n : ℕ}

/-- **The vector of the square cell of two neighbouring edges is not zero.** -/
theorem sqVec_succ_ne_zero (a : ℕ) (ha : a + 2 < n) :
    sqVec F n (a := ⟨a, by omega⟩) (b := ⟨a + 1, by omega⟩) (Fin.mk_lt_mk.2 (Nat.lt_succ_self a)) ≠
      0 := by
  intro h0
  let ρ := coverHomologyRepBaseChange (standardPunctures n) 2 F
  let A := ρ (QuotientGroup.mk (halfTwist n ⟨a, by omega⟩))
  let B := ρ (QuotientGroup.mk (halfTwist n ⟨a + 1, by omega⟩))
  let D := ρ (QuotientGroup.mk (tripleHalfTwist n a ha))
  obtain ⟨q, hq⟩ : ∃ q, q = algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
    (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
    (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = triVec F n ⟨a, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = triVec F n ⟨a + 1, by omega⟩ := ⟨_, rfl⟩
  have hD (w : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
      coverHomology (standardPunctures n) 2) :
      A • B • A • w = D • w := by
    rw [smul_smul, smul_smul, ← map_mul, ← map_mul]
    exact congrArg (fun g => ρ g • w) (mk_halfTwist_mul_mul_eq_mk_tripleHalfTwist n ⟨a, by omega⟩
      ⟨a + 1, by omega⟩ rfl ha)
  have hAu : A • u = (-(t * q ^ 2)) • u := by rw [hu, ht, hq]; exact halfTwist_smul_triVec_self F _
  have hBv : B • v = (-(t * q ^ 2)) • v := by rw [hv, ht, hq]; exact halfTwist_smul_triVec_self F _
  have hBu : B • u = u + v := by
    have h := halfTwist_smul_triVec_succ F a ha
    rw [h0, add_zero] at h
    rw [hu, hv]
    exact h
  have hDu : D • u = (-(t * q ^ 2)) • v := by
    rw [hu, hv, ht, hq]; exact tripleHalfTwist_smul_triVec_left F a ha
  have hDv : D • v = (-(t * q ^ 4)) • u := by
    rw [hu, hv, ht, hq]; exact tripleHalfTwist_smul_triVec_right F a ha
  have hunit (γ : Multiplicative (ℤ × ℤ)) : algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) γ) ≠ 0 :=
    (((Group.isUnit γ).map (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)))).map
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F)).ne_zero
  have hq0 : q ≠ 0 := hq ▸ hunit _
  have ht0 : t ≠ 0 := ht ▸ hunit _
  have hx : -(t * q ^ 2) ≠ 0 := neg_ne_zero.2 (mul_ne_zero ht0 (pow_ne_zero 2 hq0))
  have hu0 : u ≠ 0 := hu ▸ triVec_ne_zero F _
  have hAv : A • v = v - (-(t * q ^ 2)) • u := by
    have h := hD u
    rw [hAu, smul_comm B, hBu, smul_comm A, smul_add A, hAu, hDu] at h
    exact eq_sub_of_add_eq' (smul_right_injective _ hx h)
  have h := hD v
  rw [hAv, smul_sub B, smul_comm B, hBu, hBv, smul_add, sub_add_cancel_right, smul_neg, smul_comm A,
    hAu, hDv, smul_smul, ← neg_smul] at h
  have h1 := smul_left_injective F hu0 h
  have h2 : t * q ^ 4 * (t - 1) = 0 := by linear_combination -h1
  have h3 : t = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left
    (mul_ne_zero ht0 (pow_ne_zero 4 hq0)))
  rw [ht, ← map_one (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F)] at h3
  have h4 := MonoidAlgebra.of_injective ((IsFractionRing.injective _ F h3).trans (map_one _).symm)
  exact absurd (congrArg Multiplicative.toAdd h4) (by decide)

end Published3.LawrenceKrammer
