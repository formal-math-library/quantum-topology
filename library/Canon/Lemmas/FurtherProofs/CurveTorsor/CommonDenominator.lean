/-
Common denominators of maps to a field.
-/
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Common denominators

## Main results

* `CurveTorsor.exists_algHom_away_of_mul`: a map of algebras to a field such that the values at
  generators have a common denominator `b` in a subring comes from a map to the localization at `b`.
* `CurveTorsor.exists_algHom_away`: a map from an algebra of finite type over a domain to the field
  of fractions gives one to a localization at one element.
-/

namespace CurveTorsor

/-- A map to a field has values in the localization of the subring `A` at `b` if its values at
generators have the denominator `b`. -/
theorem exists_algHom_away_of_mul {k A B K : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] [Field K] [Algebra A K] [FaithfulSMul A K] [Algebra k K]
    [IsScalarTower k A K] (q : B →ₐ[k] K) {s : Set B} (hs : Algebra.adjoin k s = ⊤) {b : A}
    (hb : b ≠ 0) (h : ∀ x ∈ s, ∃ a, algebraMap A K a = algebraMap A K b * q x) :
    ∃ (g : B →ₐ[k] Localization.Away b) (j : Localization.Away b →ₐ[A] K),
      Function.Injective j ∧ ∀ x, j (g x) = q x := by
  have hbK : algebraMap A K b ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A K)).2 hb
  let j : Localization.Away b →ₐ[A] K := IsLocalization.liftAlgHom (M := .powers b)
    (f := Algebra.ofId A K) fun ⟨_, n, hn⟩ => by
      subst hn
      exact isUnit_iff_ne_zero.2 (by simpa using pow_ne_zero n hbK)
  have hj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun z hz => by
    obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers b) z
    have ha := congrArg j ht
    rw [map_mul, hz, zero_mul, j.commutes] at ha
    obtain rfl : a = 0 := FaithfulSMul.algebraMap_injective A K (by rw [← ha, map_zero])
    rw [map_zero] at ht
    exact (IsLocalization.map_units (Localization.Away b) t).mul_left_eq_zero.1 ht
  have hrange : q.range ≤ (j.restrictScalars k).range := by
    rw [← Algebra.map_top, ← hs, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := h x hx
    refine ⟨IsLocalization.mk' _ a (⟨b, 1, pow_one b⟩ : Submonoid.powers b),
      mul_right_cancel₀ hbK ?_⟩
    have h1 := congrArg j (IsLocalization.mk'_spec (Localization.Away b) a
      (⟨b, 1, pow_one b⟩ : Submonoid.powers b))
    rw [map_mul, j.commutes, j.commutes, ha] at h1
    exact h1.trans (mul_comm _ _)
  let e := AlgEquiv.ofInjective (j.restrictScalars k) hj
  exact ⟨e.symm.toAlgHom.comp (q.codRestrict (j.restrictScalars k).range fun x => hrange ⟨x, rfl⟩),
    j, hj, fun x => congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- A map from an algebra of finite type to the field of fractions has a common denominator. -/
theorem exists_algHom_away {A B K : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] [Field K] [Algebra A K] [IsFractionRing A K] (q : B →ₐ[A] K) :
    ∃ b : A, b ≠ 0 ∧ Nonempty (B →ₐ[A] Localization.Away b) := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType A B›.out
  obtain ⟨⟨b, hb⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (s.image q)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective A K).2 (IsFractionRing.injective A K)
  obtain ⟨g, -⟩ := exists_algHom_away_of_mul q hs hb0 fun x hx => by
    obtain ⟨a, ha⟩ := h (q x) (Finset.mem_image_of_mem q hx)
    exact ⟨a, ha.trans (Algebra.smul_def b (q x))⟩
  exact ⟨b, hb0, ⟨g⟩⟩

end CurveTorsor
