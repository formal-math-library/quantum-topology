/-
Bounded colours from the bounds at the characters of the double cover of a pretzel knot.
-/
import Canon.Lemmas.Knot.PretzelCover.Homology
import Canon.Lemmas.Knot.SliceRibbon.PretzelCharacters
import Canon.Lemmas.Knot.SliceRibbon.PretzelQuotient
import Canon.Lemmas.Knot.SliceRibbon.PretzelCaps

/-!
# Bounded colours from the characters of the glued space

The double cover of the mirror image of `P(p, q, -r)` is the glued space of parameters
`q, p, -r`.  A character killing a subgroup of square order dividing the order of the first
homology has the colour `b` on the first centre and `a` on the second, and `-p a` on the fibre.
If every such character obeys the bound on the caps of the refilled fibres, in the case of a unit
on the fibre and in the case of a zero at a prime, the colours are bounded.

## Main results

* `PretzelColour.hasBoundedColours_of_cover`.
-/

open CategoryTheory AlgebraicTopology FundamentalGroup CassonGordon Knot.PretzelCover

noncomputable section

namespace PretzelColour

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p q r m : ℤ}

include hσ hσ1 in
/-- **Bounded colours from the characters.**  See the module docstring. -/
theorem hasBoundedColours_of_cover (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hm : r * (p + q) = p * q + m ^ 2) (hmo : Odd m) (x₀ : space σ ![q, p, -r])
    (L : AddSubgroup (firstHomology σ ![q, p, -r]))
    (hL : Nat.card L ^ 2 ∣ Nat.card (firstHomology σ ![q, p, -r]))
    (hU : ∀ {d : ℕ} (ψ : firstHomology σ ![q, p, -r] →+ ZMod d), IsPrimePow d →
      Function.Surjective ψ →
      (∀ x ∈ L, ψ x = 0) → ∀ {e k₁ k₂ k₃ : ℤ} {n₁ n₂ n₃ : ℕ},
      (∀ g, RepresentsLoop g (fibreLoop hσ hσ1 ![q, p, -r]) →
        ψ (intLoopClass x₀ (Additive.ofMul g)) = e) →
      IsCoprime e (d : ℤ) → k₁ + k₂ + k₃ = 0 → (d : ℤ) ∣ p * k₁ - 1 → (d : ℤ) ∣ q * k₂ - 1 →
      (d : ℤ) ∣ -r * k₃ - 1 → 0 < p * k₁ - 1 → q * k₂ - 1 < 0 → 0 < -r * k₃ - 1 →
      n₁ = (p * k₁ - 1).natAbs → n₂ = (q * k₂ - 1).natAbs → n₃ = (-r * k₃ - 1).natAbs →
      |capTerm n₁ k₁ (e * (n₁ / d : ℕ)) + capTerm n₂ (-k₂) (e * (n₂ / d : ℕ)) +
        capTerm n₃ k₃ (e * (n₃ / d : ℕ))| ≤ 1)
    (hZ : ∀ {d : ℕ} (ψ : firstHomology σ ![q, p, -r] →+ ZMod d), d.Prime →
      Function.Surjective ψ →
      (∀ x ∈ L, ψ x = 0) → ∀ {a b : ℤ} {η : ℕ},
      (∀ g, RepresentsLoop g (fibreLoop hσ hσ1 ![q, p, -r]) →
        ψ (intLoopClass x₀ (Additive.ofMul g)) = 0) →
      (∀ g, RepresentsLoop g (centreLoop hσ hσ1 ![q, p, -r] 0) →
        ψ (intLoopClass x₀ (Additive.ofMul g)) = b) →
      (∀ g, RepresentsLoop g (centreLoop hσ hσ1 ![q, p, -r] 1) →
        ψ (intLoopClass x₀ (Additive.ofMul g)) = a) →
      (∀ g, RepresentsLoop g (centreLoop hσ hσ1 ![q, p, -r] 2) →
        ψ (intLoopClass x₀ (Additive.ofMul g)) = -(a + b : ℤ)) →
      η + 2 = (if a % (d : ℤ) = 0 then 0 else 1) + (if b % (d : ℤ) = 0 then 0 else 1) +
        (if (a + b) % (d : ℤ) = 0 then 0 else 1) →
      |capTerm r.natAbs 1 ((a + b) % d * (r.natAbs / d : ℕ)) -
        capTerm p.natAbs 1 (a % d * (p.natAbs / d : ℕ)) -
        capTerm q.natAbs 1 (b % d * (q.natAbs / d : ℕ)) - 1| ≤ 1 + η) :
    HasBoundedColours p q r m := by
  have hm0 : m ≠ 0 := fun h => by simp [h] at hmo
  have hD : ![q, p, -r] 0 * ![q, p, -r] 1 + ![q, p, -r] 1 * ![q, p, -r] 2 +
      ![q, p, -r] 2 * ![q, p, -r] 0 = -m ^ 2 := by
    show q * p + p * -r + -r * q = -m ^ 2
    linear_combination -hm
  obtain ⟨hfin, hcard, c, z, hc, hz, hrel, hsum, hgen⟩ :=
    exists_homology_generators hσ hσ1 x₀ (p := ![q, p, -r])
      (hD ▸ neg_ne_zero.2 (pow_ne_zero 2 hm0))
  rw [hD, Int.natAbs_neg, Int.natAbs_pow] at hcard
  have h0 : q • c 0 + z = 0 := hrel 0
  have h1 : p • c 1 + z = 0 := hrel 1
  have h2 : (-r) • c 2 + z = 0 := hrel 2
  have hz' : z = -(p • c 1) := eq_neg_of_add_eq_zero_right h1
  have hc2 : c 2 = -(c 1 + c 0) := by
    rw [add_comm (c 1)]
    exact eq_neg_of_add_eq_zero_right hsum
  have e₁ : p • c 1 = q • c 0 := add_right_cancel (h1.trans h0.symm)
  have e₂ : p • c 1 = r • (c 1 + c 0) := by
    rw [hc2, zsmul_neg, neg_zsmul, neg_neg] at h2
    exact add_right_cancel (h1.trans h2.symm)
  obtain ⟨S, hS, hrel', hmul, hprime, hnine⟩ := exists_colours L hcard hL (c₀ := c 1) (c₁ := c 0)
    (fun x => by
      obtain ⟨u, v, h⟩ := hgen x
      exact ⟨v, u, (add_comm _ _).trans h⟩) e₁ e₂
  -- the values of the character of a colour
  have hval : ∀ {d : ℕ} {a b : ℤ}, S d a b → ∃ ψ :
      firstHomology σ ![q, p, -r] →+ ZMod d, Function.Surjective ψ ∧
      (∀ x ∈ L, ψ x = 0) ∧ ψ (c 0) = b ∧ ψ (c 1) = a ∧ ψ (c 2) = -((a + b : ℤ) : ZMod d) ∧
      ψ z = (-(p * a) : ℤ) := by
    intro d a b h
    obtain ⟨-, ψ, hs, hk, ha, hb⟩ := hS h
    refine ⟨ψ, hs, hk, hb, ha, ?_, ?_⟩
    · rw [hc2, map_neg, map_add, ha, hb, Int.cast_add]
    · rw [hz', map_neg, map_zsmul, ha, zsmul_eq_mul, Int.cast_neg, Int.cast_mul]
  refine hasBoundedColours_of_lensDefects S hp hq hr hm hmo hrel' hmul
    (fun Q hQ hQm => hprime Q hQ (Int.natCast_dvd_natCast.2 (Int.natCast_dvd.1 hQm)))
    (fun h9 => hnine (Int.natCast_dvd_natCast.2 (Int.natCast_dvd.1 (h9 : ((9 : ℕ) : ℤ) ∣ m)))) ?_ ?_
  · intro d a b k₁ k₂ k₃ h hpa hk d₁ d₂ d₃ s₁ s₂ s₃
    obtain ⟨hd, -⟩ := hS h
    obtain ⟨ψ, hs, hkill, -, -, -, hfib⟩ := hval h
    obtain ⟨d1, d2⟩ := hrel' h
    have hquot : ∀ {K : ℤ}, (d : ℤ) ∣ K →
        ((d : ℤ) * ((K.natAbs / d : ℕ) : ℤ)) = K.natAbs := fun {K} hK => by
      exact_mod_cast Nat.mul_div_cancel' (Int.natCast_dvd.1 hK)
    have ht : ∀ {P k x e : ℤ}, (d : ℤ) ∣ P * k - 1 → (d : ℤ) ∣ P * x + e →
        (d : ℤ) * (P * k - 1).natAbs ∣
          d * (e * ((P * k - 1).natAbs / d : ℕ)) + P * x * (P * k - 1).natAbs := by
      intro P k x e hK hx
      obtain ⟨u, hu⟩ := hx
      exact ⟨u, by linear_combination ((P * k - 1).natAbs : ℤ) * hu + e * hquot hK⟩
    have hle := hU ψ hd hs hkill (fun g hg => by rw [hz g hg, hfib]) hpa.neg_left hk d₁ d₂ d₃ s₁
      s₂ s₃ rfl rfl rfl
    have hn₃ : NeZero (-r * k₃ - 1).natAbs := ⟨Int.natAbs_ne_zero.2 s₃.ne'⟩
    rw [show capTerm (-r * k₃ - 1).natAbs k₃ (-(p * a) * ((-r * k₃ - 1).natAbs / d : ℕ)) =
        capTerm (-r * k₃ - 1).natAbs k₃ (p * a * ((-r * k₃ - 1).natAbs / d : ℕ)) by
      rw [capTerm, capTerm, neg_mul (p * a), pairSum_neg_right]] at hle
    refine abs_fibreTerms_le_of_capTerms hd.pos hp hq hr d₁ d₂ d₃ s₁ s₂ s₃ rfl rfl rfl (ht d₁ ?_)
      (ht d₂ ?_) (ht d₃ ?_) hle
    · exact (dvd_sub ((dvd_refl (d : ℤ)).mul_right (-p * (a / d))) (dvd_zero _)).trans
        (dvd_of_eq (by rw [Int.emod_def]; ring))
    · exact (dvd_sub ((dvd_refl (d : ℤ)).mul_right (-q * (b / d))) d1).trans
        (dvd_of_eq (by rw [Int.emod_def]; ring))
    · exact (dvd_add ((dvd_refl (d : ℤ)).mul_right (r * ((a + b) / d))) d2).trans
        (dvd_of_eq (by rw [Int.emod_def]; ring))
  · intro d a b h hd hpa
    obtain ⟨ψ, hs, hkill, hb, ha, hab, hfib⟩ := hval h
    obtain ⟨d1, d2⟩ := hrel' h
    have hd' : Prime (d : ℤ) := Nat.prime_iff_prime_int.1 hd
    have hdvd : ∀ {P x : ℤ}, (d : ℤ) ∣ P * x → x % d ≠ 0 → d ∣ P.natAbs := fun {P x} hx hne =>
      Int.natCast_dvd.1 ((hd'.dvd_or_dvd hx).resolve_right fun e => hne (Int.emod_eq_zero_of_dvd e))
    have hap := hdvd hpa
    have hbq := hdvd (P := q) (x := b) ((dvd_sub hpa d1).trans (dvd_of_eq (by ring)))
    have hcr := hdvd (P := r) (x := a + b) ((dvd_sub hpa d2).trans (dvd_of_eq (by ring)))
    have ht : ∀ {P x : ℤ}, (x % d ≠ 0 → d ∣ P.natAbs) →
        (d : ℤ) * P.natAbs ∣ d * (x % d * (P.natAbs / d : ℕ)) - x * P.natAbs := by
      intro P x hx
      refine ⟨-(x / d), ?_⟩
      by_cases h0 : x % (d : ℤ) = 0
      · have := Int.emod_add_mul_ediv x d
        rw [h0] at this ⊢
        linear_combination (P.natAbs : ℤ) * this
      · have e : ((d : ℤ) * ((P.natAbs / d : ℕ) : ℤ)) = P.natAbs := by
          exact_mod_cast Nat.mul_div_cancel' (hx h0)
        linear_combination (x % (d : ℤ)) * e + (P.natAbs : ℤ) * Int.emod_add_mul_ediv x d
    have hnz : ¬ ((d : ℤ) ∣ a ∧ (d : ℤ) ∣ b) := fun ⟨e, e'⟩ => by
      have : Fact d.Prime := ⟨hd⟩
      obtain ⟨x, hx⟩ := hs 1
      obtain ⟨u, v, rfl⟩ := hgen x
      rw [map_add, map_zsmul, map_zsmul, hb, ha, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 e,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 e', zsmul_zero, zsmul_zero, add_zero] at hx
      exact zero_ne_one hx
    obtain ⟨η, hη⟩ : ∃ η : ℕ, η + 2 = (if a % (d : ℤ) = 0 then 0 else 1) +
        (if b % (d : ℤ) = 0 then 0 else 1) + if (a + b) % (d : ℤ) = 0 then 0 else 1 := by
      simp only [← Int.dvd_iff_emod_eq_zero]
      by_cases ea : (d : ℤ) ∣ a
      · have eb : ¬ (d : ℤ) ∣ b := fun e => hnz ⟨ea, e⟩
        exact ⟨0, by simp [ea, eb, Int.dvd_add_right ea]⟩
      · by_cases eb : (d : ℤ) ∣ b
        · exact ⟨0, by simp [ea, eb, Int.dvd_add_left eb]⟩
        · by_cases ec : (d : ℤ) ∣ a + b
          · exact ⟨0, by simp [ea, eb, ec]⟩
          · exact ⟨1, by simp [ea, eb, ec]⟩
    exact abs_zeroFibreTerms_le_of_capTerms hd.pos (by omega) (by omega) (by omega) hap hbq hcr
      (ht hap) (ht hbq) (ht hcr) hη (hZ ψ hd hs hkill
        (fun g hg => by
          rw [hz g hg, hfib, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
          exact hpa)
        (fun g hg => by rw [hc 0 g hg, hb]) (fun g hg => by rw [hc 1 g hg, ha])
        (fun g hg => by rw [hc 2 g hg, hab]) hη)

end PretzelColour
