/-
Single strands satisfy the local identities exactly.
-/
import Canon.Lemmas.LMOV.Configuration.Basic

/-!
# The setting of single strands

Over a field, single strands with the framing `v` and the decoration `z = s - s⁻¹` satisfy the
local identities of marked classes.  The crossings and the kinks have no error; a marked strand
next to an ordinary one differs from two ordinary strands by the factor `z`, so the error of the
arcs is `1`.  The setting of the powers `s ^ n` and `v ^ n` is of this kind.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Setting.singleStrand_isStandard`,
  `LMOV.Configuration.Setting.singleStrand_hasLocal`.
* `LMOV.Configuration.Setting.levelOne_isStandard`,
  `LMOV.Configuration.Setting.levelOne_hasLocal`.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB Braid

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- A multiple of `1` in a slot. -/
theorem slot_smul_one {l N p : ℕ} (h : p + l ≤ N) (c : R) :
    slot _ _ N p (c • (1 : Hk s l)) = c • (1 : Hk s N) := by
  rw [slot_of_le _ _ h, map_smul, map_smul, map_one, map_one]

/-- Two multiples of `1` on two bundles. -/
theorem onBundles_smul_one {n : ℕ} (c d : R) :
    onBundles s (c • (1 : Hk s n)) (d • (1 : Hk s n)) = (c * d) • (1 : Hk s (n + n)) := by
  rw [onBundles, slot_smul_one s (by omega), slot_smul_one s (by omega), smul_mul_smul_comm,
    one_mul]

/-- The crossing of two single strands less its inverse is `z`. -/
theorem bundleCross_one_sub_inv :
    (bundleCross s (1 + 1) 1 1 : Hk s (1 + 1)) -
        ((bundleCross s (1 + 1) 1 1)⁻¹ : (Hk s (1 + 1))ˣ) =
      skeinZ s • (1 : Hk s (1 + 1)) := by
  have hb : ArtinFamily.blockProd (BraidGroup.σNat (1 + 1)) 1 1 =
      BraidGroup.σ (⟨0, by omega⟩ : Fin (1 + 1 - 1)) := by
    simp [ArtinFamily.blockProd, ArtinFamily.descProd, ArtinFamily.shift, BraidGroup.σNat]
  have hs : (((s ^ 2)⁻¹ : Rˣ) : R) * ((s * s : Rˣ) : R) = 1 := by
    rw [sq, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [bundleCross, hb, crossHom, BraidGroup.lift_σ]
  change ((s⁻¹ : Rˣ) : R) • T _ _ (⟨0, by omega⟩ : Fin (1 + 1 - 1)) -
      ((s * (s ^ 2)⁻¹ : Rˣ) : R) • (T _ _ (⟨0, by omega⟩ : Fin (1 + 1 - 1)) -
        (((s ^ 2 : Rˣ) : R) - 1) • (1 : Hk s (1 + 1))) = _
  have e : s * (s ^ 2)⁻¹ = s⁻¹ := by group
  rw [e, smul_sub, smul_smul, sub_sub_cancel]
  congr 1
  rw [skeinZ, mul_sub, mul_one, ← Units.val_mul, show s⁻¹ * s ^ 2 = s by group]

/-- One strand has no twist. -/
theorem bundleTwist_one : bundleTwist s 1 = 1 := by
  simp [bundleTwist, Garside.ascProd]

/-- At one strand `e` is `z`. -/
theorem skeinE_one : skeinE s 1 = skeinZ s := by
  simp [skeinE, skeinZ]

/-- A self-crossing of single strands. -/
theorem selfCrossing_aux (τ : Hk s (1 + 1) →ₗ[R] R) :
    1 * τ (onBundles s (skeinZ s • (1 : Hk s 1)) 1 *
        ((bundleCross s (1 + 1) 1 1 : Hk s (1 + 1)) -
          ((bundleCross s (1 + 1) 1 1)⁻¹ : (Hk s (1 + 1))ˣ))) =
      τ (onBundles s (skeinZ s • (1 : Hk s 1)) (skeinZ s • 1)) + skeinE s 1 ^ 2 * τ 0 := by
  rw [bundleCross_one_sub_inv, ← one_smul R (1 : Hk s 1), smul_smul, onBundles_smul_one,
    onBundles_smul_one]
  simp [mul_assoc]

/-- A crossing of two marked single strands. -/
theorem mixedCrossing_aux (τ : Hk s (1 + 1) →ₗ[R] R) :
    1 * τ (onBundles s (skeinZ s • (1 : Hk s 1)) (skeinZ s • 1) *
        ((bundleCross s (1 + 1) 1 1 : Hk s (1 + 1)) -
          ((bundleCross s (1 + 1) 1 1)⁻¹ : (Hk s (1 + 1))ˣ))) =
      ((1 : ℕ) : R) * skeinE s 1 ^ 2 * τ (onBundles s (skeinZ s • (1 : Hk s 1)) 1) +
        skeinE s 1 ^ 4 * τ 0 := by
  rw [bundleCross_one_sub_inv, ← one_smul R (1 : Hk s 1), smul_smul, onBundles_smul_one,
    onBundles_smul_one, skeinE_one]
  simp
  ring

/-- A marked single strand next to an ordinary one. -/
theorem arc_aux {p : ℕ} (τ : Hk s (1 + 1) →ₗ[R] R) (hp : p + 1 ≤ 1 + 1) :
    τ (slot _ _ (1 + 1) p (skeinZ s • (1 : Hk s 1)) *
        ((bundleCross s (1 + 1) 1 1 : Hk s (1 + 1)) -
          ((bundleCross s (1 + 1) 1 1)⁻¹ : (Hk s (1 + 1))ˣ))) =
      skeinE s 1 ^ 2 * τ 1 := by
  rw [bundleCross_one_sub_inv, slot_smul_one s hp, skeinE_one]
  simp [sq, mul_assoc]

/-- A positive kink of one strand. -/
theorem kink_aux (τ : Hk s 1 →ₗ[R] R) :
    1 * τ ((bundleTwist s 1 : Hk s 1) * (skeinZ s • 1)) =
      τ (skeinZ s • 1) + skeinE s 1 ^ 2 * τ 0 := by
  simp [bundleTwist_one]

/-- A negative kink of one strand. -/
theorem kink_inv_aux (τ : Hk s 1 →ₗ[R] R) :
    1 * τ ((↑(bundleTwist s 1)⁻¹ : Hk s 1) * (skeinZ s • 1)) =
      τ (skeinZ s • 1) + skeinE s 1 ^ 2 * τ 0 := by
  simp [bundleTwist_one]

end LMOV.Congruence

namespace LMOV.Configuration.Setting

open Congruence HeckeAlgebraB

variable {R K : Type*} [CommRing R] [Field K]

/-- The setting of single strands at `s` and `v` in a field, the decoration being `z`. -/
def singleStrand (s v : Kˣ) : Setting K where
  s := s
  v := v
  n := 1
  circle := (((v⁻¹ : Kˣ) : K) - v) / skeinZ s
  param := s * skeinZ s / (1 - (v : K) ^ 2)
  weight := 1
  deco := skeinZ s • 1

/-- The setting at the powers is one of single strands. -/
theorem levelOne_eq_singleStrand (P : Setting R) (f : R →+* K) :
    P.levelOne f = singleStrand (Units.map (f : R →* K) P.s ^ P.n)
      (Units.map (f : R →* K) P.v ^ P.n) :=
  rfl

/-- The `z` of the powers is the image of `e`. -/
theorem skeinZ_levelOne (P : Setting R) (f : R →+* K) :
    skeinZ (P.levelOne f).s = f (skeinE P.s P.n) := by
  simp [levelOne, skeinZ, skeinE, map_sub, ← inv_pow]

/-- Single strands are a standard setting when `z` and `1 - v²` are not zero. -/
theorem singleStrand_isStandard (s v : Kˣ) (hz : skeinZ s ≠ 0) (hv : (v : K) ^ 2 ≠ 1) :
    (singleStrand s v).IsStandard where
  circle_mul := div_mul_cancel₀ _ hz
  param_mul := div_mul_cancel₀ _ (sub_ne_zero.2 hv.symm)
  isUnit_one_sub := isUnit_iff_ne_zero.2 (sub_ne_zero.2 hv.symm)

/-- Single strands satisfy the local identities: crossings and kinks without error, arcs with the
error `1`. -/
theorem singleStrand_hasLocal (s v : Kˣ) (hz : skeinZ s ≠ 0) :
    (singleStrand s v).HasLocal 0 0 1 1 0 0 := by
  refine ⟨one_mul 1, fun τ _ => selfCrossing_aux s τ, fun τ _ => mixedCrossing_aux s τ,
    fun τ _ => arc_aux s τ (by omega), fun τ _ => arc_aux s τ (by omega),
    fun τ _ => kink_aux s τ, fun τ _ => kink_inv_aux s τ, ?_⟩
  change ((((v⁻¹ : Kˣ) : K) - v) / skeinZ s) ^ 1 *
      Induced.family (s * skeinZ s / (1 - (v : K) ^ 2)) 1 (skeinZ s • (1 : Hk s 1)) =
    ((v⁻¹ ^ 1 : Kˣ) : K) - ((v ^ 1 : Kˣ) : K)
  simp [Induced.family_one, div_mul_cancel₀ _ hz]

/-- The setting at the powers is standard. -/
theorem levelOne_isStandard (P : Setting R) (f : R →+* K) (he : f (skeinE P.s P.n) ≠ 0)
    (hv : (f P.v ^ P.n) ^ 2 ≠ 1) : (P.levelOne f).IsStandard := by
  rw [levelOne_eq_singleStrand]
  exact singleStrand_isStandard _ _ (by rwa [← skeinZ_levelOne] at he) (by simpa using hv)

/-- The setting at the powers satisfies the local identities: crossings and kinks without error,
arcs with the error `1`. -/
theorem levelOne_hasLocal (P : Setting R) (f : R →+* K) (he : f (skeinE P.s P.n) ≠ 0) :
    (P.levelOne f).HasLocal 0 0 1 1 0 0 :=
  singleStrand_hasLocal _ _ (by rwa [← skeinZ_levelOne] at he)

end LMOV.Configuration.Setting
