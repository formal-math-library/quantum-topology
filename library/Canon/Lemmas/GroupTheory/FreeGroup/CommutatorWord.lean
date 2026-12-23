/-
Words with two crossings in a free group of rank two that die in the abelianisation.
-/
import Canon.Lemmas.GroupTheory.CommutingCoprod
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Words with two crossings

Let a homomorphism onto the free group of rank two send a subgroup `H` to a commutative one, and
let `H` and one element `g` generate. The image of `H` lies in the powers of one element `r`, so
`r` and the image `t` of `g` are a basis. A word `r ^ a * t ^ i * r ^ b * t ^ j * r ^ c` that dies
in the commutative quotient has `a + b + c = 0` and `i + j = 0`, so for `|i| ≤ 1` it is conjugate to
the commutator of a power of `r` and `t`.

## Main results

* `FreeGroup.exists_isConj_commutator_of_two_crossings`
-/

open Function Set

namespace FreeGroup

/-- **A word with two crossings that dies in commutative groups is a commutator.** -/
theorem exists_isConj_commutator_of_two_crossings {G : Type*} [Group G]
    (ρ : G →* FreeGroup (Fin 2)) (hρ : Surjective ρ) (H : Subgroup G) (g : G)
    (htop : H ⊔ Subgroup.zpowers g = ⊤) (hcomm : ∀ a ∈ H, ∀ b ∈ H, Commute (ρ a) (ρ b))
    {w : G} {h₁ h₂ h₃ : G} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) (hh₃ : h₃ ∈ H) {i j : ℤ} (hi : |i| ≤ 1)
    (hw : IsConj (ρ w) (ρ h₁ * ρ g ^ i * ρ h₂ * ρ g ^ j * ρ h₃))
    (hab : ∀ χ : G →* Multiplicative (ℤ × ℤ), χ w = 1) :
    ∃ (φ : MulAut (FreeGroup (Fin 2))) (n : ℤ),
      IsConj (ρ w) (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)) := by
  have : IsMulCommutative (H.map ρ) := ⟨⟨by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    exact Subtype.ext (hcomm a ha b hb)⟩⟩
  obtain ⟨r, -, hr⟩ := IsFreeGroup.exists_le_zpowers_of_isMulCommutative (H.map ρ)
    fun a ha b hb => congrArg Subtype.val
      (mul_comm' (⟨a, ha⟩ : H.map ρ) ⟨b, hb⟩)
  have hpow : ∀ h ∈ H, ∃ a : ℤ, r ^ a = ρ h := fun h hh =>
    Subgroup.mem_zpowers_iff.1 (hr ⟨h, hh, rfl⟩)
  -- the basis
  let f : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := lift ![r, ρ g]
  have h0 : f (of 0) = r := by simp [f]
  have h1 : f (of 1) = ρ g := by simp [f]
  have hf : Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← MonoidHom.range_eq_top.2 hρ,
      MonoidHom.range_eq_map, ← htop, Subgroup.map_sup, sup_le_iff]
    refine ⟨hr.trans (Subgroup.zpowers_le.2 ⟨_, h0⟩), ?_⟩
    rw [MonoidHom.map_zpowers]
    exact Subgroup.zpowers_le.2 ⟨_, h1⟩
  let e : MulAut (FreeGroup (Fin 2)) :=
    MulEquiv.ofBijective f ⟨injective_of_surjective_endomorphism hf, hf⟩
  obtain ⟨a, ha⟩ := hpow h₁ hh₁
  obtain ⟨b, hb⟩ := hpow h₂ hh₂
  obtain ⟨c, hc⟩ := hpow h₃ hh₃
  have hw' : IsConj (ρ w) (e (of 0 ^ a * of 1 ^ i * of 0 ^ b * of 1 ^ j * of 0 ^ c)) := by
    have he : ∀ v, e v = f v := fun v => rfl
    rwa [he, _root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_zpow,
      _root_.map_zpow, _root_.map_zpow, _root_.map_zpow, _root_.map_zpow, h0, h1, ha, hb, hc]
  -- the exponent sums vanish
  let χ : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
    lift ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]
  have hsum : a + b + c = 0 ∧ i + j = 0 := by
    have h := (χ.comp e.symm.toMonoidHom).map_isConj hw'
    rw [isConj_iff_eq, ← MonoidHom.comp_apply _ ρ, hab, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h
    have h' := congrArg Multiplicative.toAdd h
    simp [χ, Prod.ext_iff] at h'
    constructor <;> linarith [h'.1, h'.2]
  obtain ⟨hab0, hij⟩ := hsum
  obtain rfl : j = -i := by linarith
  obtain rfl : a = -b - c := by linarith
  have turn : ∀ v : FreeGroup (Fin 2),
      IsConj (ρ w) (e v) → ∀ u, IsConj (ρ w) (e (u * v * u⁻¹)) := fun v hv u =>
    hv.trans (isConj_iff.2 ⟨e u, by simp⟩)
  rcases (show i = 0 ∨ i = 1 ∨ i = -1 by rw [abs_le] at hi; omega) with rfl | rfl | rfl
  · refine ⟨e, 0, ?_⟩
    have := turn _ hw' (of 0 ^ c)
    convert this using 2
    group
  · refine ⟨e, -b, ?_⟩
    have := turn _ hw' (of 0 ^ c)
    convert this using 2
    group
  · refine ⟨e, b, ?_⟩
    have := turn _ hw' (of 0 ^ b * of 1 * of 0 ^ c)
    convert this using 2
    group

end FreeGroup
