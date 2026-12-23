import Canon.Lemmas.FoundationalLemmas.Isocrystal.Groups
import Canon.Lemmas.FoundationalLemmas.Isocrystal.KottwitzSet
import Mathlib.RingTheory.WittVector.FrobeniusFractionField

/-!
# Kottwitz's set of the multiplicative group

For `G = 𝔾_m` the powers of `p` have pairwise distinct classes in `B(G)`, over every perfect
field, and over an algebraically closed field they are all the classes: `B(𝔾_m) ≅ ℤ`.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory WittVector
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

section Perfect

variable [PerfectRing k p]

variable (p k) in
/-- The element `p ^ n` of `𝔾_m(L) = Lˣ`. -/
def primePower (n : ℤ) :
    (multiplicative (FractionRing.frobeniusFixedField p k)).obj (fieldL p k) :=
  (Units.mk0 _ (zpow_ne_zero n (FractionRing.p_nonzero p k)) : K(p, k)ˣ)

/-- No element of `L` other than `0` is multiplied by a power of `p` other than `1` by `σ`:
`σ` preserves the valuation. -/
theorem eq_zero_of_frobenius_eq_zpow_mul {g : K(p, k)} (hg : g ≠ 0) {d : ℤ}
    (h : φ(p, k) g = (p : K(p, k)) ^ d * g) : d = 0 := by
  have hp := FractionRing.p_nonzero p k
  have hinj := IsFractionRing.injective (WittVector p k) K(p, k)
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := WittVector p k) g
  have hx : x ≠ 0 := fun h => hg (by simp [h])
  have hy' : y ≠ 0 := nonZeroDivisors.ne_zero hy
  obtain ⟨a, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' x hx
  obtain ⟨c, v, rfl⟩ := WittVector.exists_eq_pow_p_mul' y hy'
  have hw (w : (WittVector p k)ˣ) : ∃ w' : (WittVector p k)ˣ,
      φ(p, k) (algebraMap (WittVector p k) K(p, k) (w : WittVector p k)) =
        algebraMap (WittVector p k) K(p, k) (w' : WittVector p k) :=
    ⟨Units.map (WittVector.frobeniusEquiv p k).toMonoidHom w,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _⟩
  obtain ⟨u', hu'⟩ := hw u
  obtain ⟨v', hv'⟩ := hw v
  simp only [map_div₀, map_mul, map_pow, map_natCast, hu', hv'] at h
  have hne (w : (WittVector p k)ˣ) :
      algebraMap (WittVector p k) K(p, k) (w : WittVector p k) ≠ 0 :=
    fun e => w.ne_zero (hinj (e.trans (map_zero _).symm))
  have key : algebraMap (WittVector p k) K(p, k) ((u' * v : (WittVector p k)ˣ) : WittVector p k) =
      (p : K(p, k)) ^ d *
        algebraMap (WittVector p k) K(p, k) ((u * v' : (WittVector p k)ˣ) : WittVector p k) := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul]
    have := hne v
    have := hne v'
    field_simp at h ⊢
    linear_combination h
  have irr : ∀ (n : ℕ) (w w' : (WittVector p k)ˣ),
      (p : WittVector p k) ^ n * (w : WittVector p k) = w' → n = 0 := fun n w w' e => by
    by_contra hn
    exact (WittVector.irreducible p).not_isUnit
      ((isUnit_pow_iff hn).1 (isUnit_of_mul_isUnit_left (e ▸ w'.isUnit)))
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [irr n (u * v') (u' * v) (hinj ?_), Nat.cast_zero]
    rw [map_mul, map_pow, map_natCast, key, zpow_natCast]
  · rw [irr n (u' * v) (u * v') (hinj ?_), Nat.cast_zero, neg_zero]
    rw [map_mul, map_pow, map_natCast, key, zpow_neg, zpow_natCast,
      mul_inv_cancel_left₀ (pow_ne_zero n hp)]

/-- The classes of the powers of `p` in `B(𝔾_m)` are pairwise distinct; in particular `B(𝔾_m)`
is infinite. -/
theorem primePower_mk_injective :
    Function.Injective fun n : ℤ =>
      (Quot.mk _ (primePower p k n) :
        KottwitzSet p k (multiplicative (FractionRing.frobeniusFixedField p k))) := by
  intro m n h
  obtain ⟨g, hg⟩ := kottwitzSet_mk_eq_iff.1 h
  let g' : K(p, k)ˣ := g
  have hg' : (Units.mk0 _ (zpow_ne_zero n (FractionRing.p_nonzero p k)) : K(p, k)ˣ) =
      g' * Units.mk0 _ (zpow_ne_zero m (FractionRing.p_nonzero p k)) *
        (Units.map φ(p, k).toMonoidHom g')⁻¹ := hg
  have e : (p : K(p, k)) ^ n =
      (g' : K(p, k)) * (p : K(p, k)) ^ m * (φ(p, k) (g' : K(p, k)))⁻¹ := by
    simpa using congrArg Units.val hg'
  have hσ : φ(p, k) (g' : K(p, k)) ≠ 0 := (map_ne_zero _).2 g'.ne_zero
  have : φ(p, k) (g' : K(p, k)) = (p : K(p, k)) ^ (m - n) * (g' : K(p, k)) := by
    have hp := FractionRing.p_nonzero p k
    rw [zpow_sub₀ hp]
    field_simp at e ⊢
    linear_combination e
  have := eq_zero_of_frobenius_eq_zpow_mul g'.ne_zero this
  omega

end Perfect

section AlgClosed

variable [IsAlgClosed k]

/-- Over an algebraically closed field every class of `B(𝔾_m)` is that of exactly one power of
`p`: `n ↦ [p ^ n]` is a bijection `ℤ ≅ B(𝔾_m)`. -/
theorem primePower_mk_bijective :
    Function.Bijective fun n : ℤ =>
      (Quot.mk _ (primePower p k n) :
        KottwitzSet p k (multiplicative (FractionRing.frobeniusFixedField p k))) := by
  refine ⟨primePower_mk_injective, fun β => ?_⟩
  obtain ⟨a, rfl⟩ := Quot.exists_rep β
  let a' : K(p, k)ˣ := a
  obtain ⟨b, hb, m, hm⟩ := WittVector.exists_frobenius_solution_fractionRing p a'.ne_zero
  replace hm : φ(p, k) b * (a' : K(p, k)) = (p : K(p, k)) ^ m * b := by convert! hm
  refine ⟨m, kottwitzSet_mk_eq_iff.2 ⟨(Units.mk0 b hb : K(p, k)ˣ), ?_⟩⟩
  have hσ : φ(p, k) b ≠ 0 := (map_ne_zero _).2 hb
  have : a' = Units.mk0 b hb * Units.mk0 _ (zpow_ne_zero m (FractionRing.p_nonzero p k)) *
      (Units.map φ(p, k).toMonoidHom (Units.mk0 b hb))⁻¹ := by
    refine Units.ext ?_
    simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    field_simp
    linear_combination hm
  exact this

end AlgClosed

end FoundationalLemmas.Isocrystal
