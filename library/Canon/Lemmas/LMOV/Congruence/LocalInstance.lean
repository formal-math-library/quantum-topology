/-
The setting of the congruences at a root of unity.
-/
import Canon.Lemmas.LMOV.Configuration.Basic
import Canon.Lemmas.LMOV.Congruence.UnknotValue

/-!
# The setting at a root of unity

The setting with the sign `ε ^ (n - 1)` as weight and `z • X` as decoration, `X` standing for
`[n]` times the power sum, is standard, its decorated circle has the value `v⁻ⁿ - vⁿ`, and it
satisfies the local identities once the five congruences of the crossings hold.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open HeckeAlgebraB HeckeAlgebraB.ContentRep

namespace LMOV.Congruence

open Configuration

variable {R : Type*} [CommRing R] (s v : Rˣ) (n : ℕ) (ε : R) (X : Hk s n)

/-- The setting at a root of unity. -/
def localSetting : Setting R where
  s := s
  v := v
  n := n
  circle := Ring.inverse (skeinZ s) * (((v⁻¹ : Rˣ) : R) - v)
  param := s * skeinZ s * Ring.inverse (1 - (v : R) ^ 2)
  weight := ε ^ (n - 1)
  deco := skeinZ s • X

variable {s v n ε X}

/-- The setting is standard. -/
theorem isStandard_localSetting (hs : IsRootParam s n ε) (hv : IsUnit (1 - (v : R) ^ 2)) :
    (localSetting s v n ε X).IsStandard where
  circle_mul := by
    change Ring.inverse (skeinZ s) * (((v⁻¹ : Rˣ) : R) - v) * skeinZ s = ((v⁻¹ : Rˣ) : R) - v
    rw [mul_right_comm, Ring.inverse_mul_cancel _ hs.isUnit_z, one_mul]
  param_mul := by
    change (s : R) * skeinZ s * Ring.inverse (1 - (v : R) ^ 2) * (1 - (v : R) ^ 2) =
      (s : R) * skeinZ s
    rw [mul_assoc, Ring.inverse_mul_cancel _ hv, mul_one]
  isUnit_one_sub := hv

/-- The weight is a sign. -/
theorem weight_mul_localSetting (hs : IsRootParam s n ε) :
    (localSetting s v n ε X).weight * (localSetting s v n ε X).weight = 1 := by
  change ε ^ (n - 1) * ε ^ (n - 1) = 1
  rw [← mul_pow, hs.mul_self, one_pow]

/-- The decorated circle of the setting. -/
theorem unknot_localSetting {K : Type*} [Field K] [CharZero K] {f : R →+* K}
    (hf : Function.Injective f) {ht : Admissible (Units.map (f : R →* K) (s ^ 2))}
    (hs : IsRootParam s n ε) (hv : IsUnit (1 - (v : R) ^ 2)) (hX : IsPowerSumElt s f ht n X) :
    (localSetting s v n ε X).circle ^ n *
        Induced.family (localSetting s v n ε X).param n (localSetting s v n ε X).deco =
      ((v⁻¹ ^ n : Rˣ) : R) - ((v ^ n : Rˣ) : R) :=
  unknot_value hf hs hX (isStandard_localSetting (X := X) hs hv).circle_mul
    (isStandard_localSetting (X := X) hs hv).param_mul

/-- **The setting satisfies the local identities**, given the congruences of the crossings. -/
theorem hasLocal_localSetting {K : Type*} [Field K] [CharZero K] {f : R →+* K}
    (hf : Function.Injective f) {ht : Admissible (Units.map (f : R →* K) (s ^ 2))}
    (hs : IsRootParam s n ε) (hv : IsUnit (1 - (v : R) ^ 2)) (hX : IsPowerSumElt s f ht n X)
    {ys ym : Hk s (n + n)} {ya ya' : Hk s (n + 1)} {yf yf' : Hk s n}
    (hself : ∀ τ : Hk s (n + n) →ₗ[R] R, IsBundleTrace τ →
      ε ^ (n - 1) * τ (onBundles s (skeinZ s • X) 1 *
          ((bundleCross s (n + n) n n : Hk s (n + n)) -
            ((bundleCross s (n + n) n n)⁻¹ : (Hk s (n + n))ˣ))) =
        τ (onBundles s (skeinZ s • X) (skeinZ s • X)) + skeinE s n ^ 2 * τ ys)
    (hmixed : ∀ τ : Hk s (n + n) →ₗ[R] R, IsSwapTrace τ →
      ε ^ (n - 1) * τ (onBundles s (skeinZ s • X) (skeinZ s • X) *
          ((bundleCross s (n + n) n n : Hk s (n + n)) -
            ((bundleCross s (n + n) n n)⁻¹ : (Hk s (n + n))ˣ))) =
        (n : R) * skeinE s n ^ 2 * τ (onBundles s (skeinZ s • X) 1) + skeinE s n ^ 4 * τ ym)
    (hright : ∀ τ : Hk s (n + 1) →ₗ[R] R,
      (∀ (a : Hk s n) g, τ (slot _ _ (n + 1) 0 a * g) = τ (g * slot _ _ (n + 1) 1 a)) →
      τ (slot _ _ (n + 1) 0 (skeinZ s • X) *
          ((bundleCross s (n + 1) 1 n : Hk s (n + 1)) -
            ((bundleCross s (n + 1) n 1)⁻¹ : (Hk s (n + 1))ˣ))) = skeinE s n ^ 2 * τ ya)
    (hleft : ∀ τ : Hk s (n + 1) →ₗ[R] R,
      (∀ (a : Hk s n) g, τ (slot _ _ (n + 1) 1 a * g) = τ (g * slot _ _ (n + 1) 0 a)) →
      τ (slot _ _ (n + 1) 1 (skeinZ s • X) *
          ((bundleCross s (n + 1) n 1 : Hk s (n + 1)) -
            ((bundleCross s (n + 1) 1 n)⁻¹ : (Hk s (n + 1))ˣ))) = skeinE s n ^ 2 * τ ya')
    (hkink : ∀ τ : Hk s n →ₗ[R] R, (∀ a b, τ (a * b) = τ (b * a)) →
      ε ^ (n - 1) * τ ((bundleTwist s n : Hk s n) * skeinZ s • X) =
        τ (skeinZ s • X) + skeinE s n ^ 2 * τ yf)
    (hkink' : ∀ τ : Hk s n →ₗ[R] R, (∀ a b, τ (a * b) = τ (b * a)) →
      ε ^ (n - 1) * τ (((bundleTwist s n)⁻¹ : (Hk s n)ˣ) * skeinZ s • X) =
        τ (skeinZ s • X) + skeinE s n ^ 2 * τ yf') :
    (localSetting s v n ε X).HasLocal ys ym ya ya' yf yf' where
  weight_mul := weight_mul_localSetting hs
  selfCrossing := hself
  mixedCrossing := hmixed
  arcRight := hright
  arcLeft := hleft
  kink := hkink
  kink_inv := hkink'
  unknot := unknot_localSetting hf hs hv hX

end LMOV.Congruence
