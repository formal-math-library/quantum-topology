/-
Localisations of a domain in its field of fractions.
-/
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Localisations of a domain at one element

A homomorphism from an algebra of finite type to the field of fractions of a domain has its values
in the localisation at one element.

## Main definitions

* `FockGoncharov.awayInclusion k K hd`: the inclusion of the localisation at `d ≠ 0` in the field.

## Main results

* `FockGoncharov.exists_awayInclusion_comp_eq`: homomorphisms from algebras of finite type.
-/

noncomputable section

namespace FockGoncharov

section

variable (k : Type*) {S : Type*} (K : Type*) [CommRing k] [CommRing S] [Field K] [Algebra S K]
  [Algebra k S] [Algebra k K] [IsScalarTower k S K] [IsFractionRing S K]

/-- The inclusion of the localisation of a domain at `d ≠ 0` in its field of fractions. -/
def awayInclusion {d : S} (hd : d ≠ 0) : Localization.Away d →ₐ[k] K :=
  IsLocalization.liftAlgHom (M := .powers d) (f := IsScalarTower.toAlgHom k S K) (by
    rintro ⟨_, n, rfl⟩
    exact IsUnit.mk0 _ (by simpa using fun h => absurd h hd))

variable {K} {d : S} (hd : d ≠ 0)

theorem awayInclusion_algebraMap (s : S) :
    awayInclusion k K hd (algebraMap S _ s) = algebraMap S K s :=
  IsLocalization.lift_eq _ s

theorem awayInclusion_injective : Function.Injective (awayInclusion k K hd) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨⟨s, t⟩, h⟩ := IsLocalization.surj (Submonoid.powers d) x
  have h1 := congrArg (awayInclusion k K hd) h
  rw [map_mul, hx, zero_mul, awayInclusion_algebraMap] at h1
  rw [(IsFractionRing.injective S K) (h1.symm.trans (map_zero _).symm), map_zero] at h
  exact (IsLocalization.map_units _ t).mul_left_eq_zero.1 h

end

variable {k S K A : Type*} [CommRing k] [CommRing S] [Field K] [CommRing A] [Algebra S K]
  [Algebra k S] [Algebra k K] [IsScalarTower k S K] [IsFractionRing S K] [Algebra k A]

/-- A homomorphism from an algebra of finite type to the field of fractions of a domain has values
in the localisation at one multiple of a given element. -/
theorem exists_awayInclusion_comp_eq [Algebra.FiniteType k A] (f : A →ₐ[k] K) {c : S}
    (hc : c ≠ 0) : ∃ (d : S) (hd : d ≠ 0) (f' : A →ₐ[k] Localization.Away d), c ∣ d ∧
      (awayInclusion k K hd).comp f' = f := by
  have : IsDomain S := (IsFractionRing.injective S K).isDomain (algebraMap S K)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors S) s f
  have hd : c * b ≠ 0 := mul_ne_zero hc (nonZeroDivisors.coe_ne_zero b)
  have hmem (x : A) : f x ∈ (awayInclusion k K hd).range := by
    refine (Algebra.adjoin_le (S := (awayInclusion k K hd).range.comap f) fun x hx => ?_ :
      Algebra.adjoin k (s : Set A) ≤ _) (hs ▸ Algebra.mem_top : x ∈ Algebra.adjoin k (s : Set A))
    obtain ⟨y, hy⟩ := hb x hx
    obtain ⟨u, hu⟩ := isUnit_of_dvd_unit (map_dvd (algebraMap S (Localization.Away (c * b)))
      (dvd_mul_left (b : S) c)) (IsLocalization.Away.algebraMap_isUnit (c * b : S))
    have h1 : awayInclusion k K hd u * f x = awayInclusion k K hd (algebraMap S _ y) := by
      rw [hu, awayInclusion_algebraMap, awayInclusion_algebraMap, hy, Algebra.smul_def]
    refine ⟨algebraMap S _ y * ↑u⁻¹, ?_⟩
    change awayInclusion k K hd _ = f x
    rw [map_mul, ← h1, mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
  let e := AlgEquiv.ofInjective _ (awayInclusion_injective k (K := K) hd)
  exact ⟨c * b, hd, e.symm.toAlgHom.comp (f.codRestrict _ hmem), dvd_mul_right c b,
    AlgHom.ext fun x => congrArg Subtype.val (e.apply_symm_apply ⟨f x, hmem x⟩)⟩

end FockGoncharov
