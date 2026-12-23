import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Characters of an abelian group that can be divided

For an element `t ≠ 1` of an abelian group and a prime `p` that divides its order there is a
character with values in the roots of unity of order a power of `p` that is not one at `t`.  It has
roots of all orders that are not divisible by `p`.

## Main results

* `FurtherProofs.ReflectionComparison.exists_character_ne_one`: the character.
-/

open CommGroup

namespace FurtherProofs.ReflectionComparison

/-- A homomorphism from the integers to a divisible group extends along an element. -/
theorem exists_addMonoidHom_of_divisible {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    [DivisibleBy C ℤ] (a : A) (c : C) (h : ∀ n : ℤ, n • a = 0 → n • c = 0) :
    ∃ β : A →+ C, β a = c := by
  let d := zmultiplesHom A a
  obtain ⟨β, hβ⟩ := (Module.Baer.of_divisible C).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift d) (QuotientAddGroup.kerLift_injective d)
    (QuotientAddGroup.lift d.ker (zmultiplesHom C c) fun n hn => h n hn)
  refine ⟨β, ?_⟩
  have h1 := DFunLike.congr_fun hβ ((1 : ℤ) : ℤ ⧸ d.ker)
  exact ((congrArg β (one_zsmul a)).symm.trans h1).trans (one_zsmul c)

/-- The group of the roots of unity of order a power of `p` is divisible. -/
theorem exists_pow_eq_primaryComponent (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    (z : primaryComponent ℂˣ p) : ∃ w : primaryComponent ℂˣ p, w ^ n = z := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  obtain ⟨w, hw⟩ := ((primaryComponent.isPGroup (G := ℂˣ) (p := p)).powEquiv' hm).surjective z
  obtain ⟨k, hk⟩ := mem_primaryComponent.1 w.2
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq ((w : ℂˣ) : ℂ) (pow_pos hp.out.pos a)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.pow_pos hp.out.pos).ne'] at hv
    exact w.1.ne_zero hv.symm
  have hv' : Units.mk0 v hv0 ^ p ^ a = w.1 := Units.ext hv
  refine ⟨⟨Units.mk0 v hv0, mem_primaryComponent.2 ⟨a + k, by rw [pow_add, pow_mul, hv', hk]⟩⟩,
    (Subtype.ext ?_).trans hw⟩
  change Units.mk0 v hv0 ^ (p ^ a * m) = w.1 ^ m
  rw [pow_mul, hv']

/-- **Characters with roots.**  An abelian group has for every element `t ≠ 1` a character that is
not one at `t` and has roots of the orders `q ^ k`, for some `q ≥ 2`. -/
theorem exists_character_ne_one {T : Type*} [CommGroup T] {t : T} (h1 : t ≠ 1) :
    ∃ (χ : T →* ℂˣ) (q : ℕ), 2 ≤ q ∧ χ t ≠ 1 ∧ ∀ k : ℕ, ∃ χ' : T →* ℂˣ, χ' ^ q ^ k = χ := by
  obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.2 h1)
  have : Fact p.Prime := ⟨hp⟩
  let _ : DivisibleBy (Additive (primaryComponent ℂˣ p)) ℕ :=
    divisibleByOfSMulRightSurj _ _ fun {n} hn z => exists_pow_eq_primaryComponent p hn z
  let _ : DivisibleBy (Additive (primaryComponent ℂˣ p)) ℤ :=
    AddGroup.divisibleByIntOfDivisibleByNat _
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let ζ : ℂˣ := Units.mk0 _ (hζ.ne_zero hp.ne_zero)
  have hζp : ζ ^ p = 1 := Units.ext hζ.pow_eq_one
  have hζ1 : ζ ≠ 1 := fun h => hζ.ne_one hp.one_lt (congrArg Units.val h)
  let z : primaryComponent ℂˣ p := ⟨ζ, mem_primaryComponent.2 ⟨1, by rw [pow_one, hζp]⟩⟩
  obtain ⟨β, hβ⟩ := exists_addMonoidHom_of_divisible (Additive.ofMul t) (Additive.ofMul z)
    fun n hn => by
      obtain ⟨m, rfl⟩ : (p : ℤ) ∣ n := (Int.natCast_dvd_natCast.2 hpt).trans
        (orderOf_dvd_iff_zpow_eq_one.2 hn)
      refine congrArg Additive.ofMul (Subtype.ext ?_ : z ^ ((p : ℤ) * m) = 1)
      change ζ ^ ((p : ℤ) * m) = 1
      rw [zpow_mul, zpow_natCast, hζp, one_zpow]
  let χ : T →* primaryComponent ℂˣ p := AddMonoidHom.toMultiplicative β
  have hχ : χ t = z := hβ
  have hcop : ∀ k : ℕ, p.Coprime ((p + 1) ^ k) := fun k =>
    Nat.Coprime.pow_right k (by simp)
  refine ⟨(primaryComponent ℂˣ p).subtype.comp χ, p + 1, by have := hp.two_le; omega,
    fun h => hζ1 ?_, fun k => ?_⟩
  · rw [← h]
    exact congrArg Subtype.val hχ.symm
  · let e : primaryComponent ℂˣ p ≃* primaryComponent ℂˣ p :=
      MulEquiv.ofBijective (powMonoidHom ((p + 1) ^ k))
        (primaryComponent.isPGroup.powEquiv (hcop k)).bijective
    refine ⟨(primaryComponent ℂˣ p).subtype.comp (e.symm.toMonoidHom.comp χ), ?_⟩
    exact MonoidHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply (χ x))

end FurtherProofs.ReflectionComparison
