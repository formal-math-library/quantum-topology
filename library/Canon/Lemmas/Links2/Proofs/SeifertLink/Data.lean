/-
The links of the proofs on complements of Seifert links and the Seifert links.
-/
import Canon.Lemmas.Knot.SeifertLinkComplement

/-!
# Seifert links from their data

The proof that the complement of a Seifert link is a Seifert manifold takes the link of data that
consist of the number of components, of coprime exponents with a unimodular completion, and of the
modulus of `z₁` on the link.  These links are the Seifert links `Knot.seifertLink p q ∅` with
non-zero `p` and `q`.

## Main results

* `Published2.Links.SeifertLink.exists_data`: every such Seifert link has data.
* `Published2.Links.SeifertLink.range_link`: the links of the data are exactly these.
-/

namespace Published2.Links.SeifertLink

open Knot Knot.SeifertComplement

/-- **Every Seifert link `S(p, q | ∅)` with non-zero `p` and `q` is the link of data** whose number
of components is the greatest common divisor of `p` and `q`. -/
theorem exists_data {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ d : Data, d.g = Int.gcd p q ∧ (d.g : ℤ) * d.p = p ∧ (d.g : ℤ) * d.q = q ∧
      d.link = seifertLink p q ∅ := by
  have hg : 0 < Int.gcd p q := Int.gcd_pos_of_ne_zero_left q hp
  have hp' : (Int.gcd p q : ℤ) * (p / (Int.gcd p q : ℤ)) = p :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
  have hq' : (Int.gcd p q : ℤ) * (q / (Int.gcd p q : ℤ)) = q :=
    Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
  have hp0 : p / (Int.gcd p q : ℤ) ≠ 0 := fun h0 => hp (by rw [← hp', h0, mul_zero])
  have hq0 : q / (Int.gcd p q : ℤ) ≠ 0 := fun h0 => hq (by rw [← hq', h0, mul_zero])
  obtain ⟨s, hs0, hs1, hs⟩ :=
    exists_modulus (Int.natAbs_ne_zero.2 hp0) (Int.natAbs_ne_zero.2 hq0)
  obtain ⟨m, l, h⟩ : IsCoprime (p / (Int.gcd p q : ℤ)) (q / (Int.gcd p q : ℤ)) :=
    Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hg)
  refine ⟨⟨Int.gcd p q, _, _, m, -l, s, hg, hp0, hq0, by linarith, hs0, hs1, hs⟩, rfl, hp', hq', ?_⟩
  rw [Data.link, hp', hq']

/-- **The links of the data are the Seifert links without special circles.**  A subset of the
three-sphere is the link of data exactly when it is `Knot.seifertLink p q ∅` for non-zero integers
`p` and `q`. -/
theorem range_link :
    Set.range Data.link = {L | ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ L = seifertLink p q ∅} := by
  ext L
  constructor
  · rintro ⟨d, rfl⟩
    have hg : (d.g : ℤ) ≠ 0 := by exact_mod_cast d.hg.ne'
    exact ⟨_, _, mul_ne_zero hg d.hp, mul_ne_zero hg d.hq, rfl⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    obtain ⟨d, -, -, -, hd⟩ := exists_data hp hq
    exact ⟨d, hd⟩

end Published2.Links.SeifertLink
