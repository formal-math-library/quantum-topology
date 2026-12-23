import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Connections on the first local cohomology module of a hypersurface

An operator on a module obeying the Leibniz rule for a derivation `δ` extends uniquely to every
localisation, so acts on the quotient of the localisation at `x` by the module, the first local
cohomology along `x = 0`. Every element of the quotient is killed by a power of `x`, those killed
by `x` are the classes `m / x`, hence the module modulo `x`, and an element regular on the module
modulo `x` is regular on the quotient. These facts iterate to the local cohomology along a
coordinate subspace with its connection.

## Main results

* `Semipurity.exists_leibniz_extension`: the extension to a localisation.
* `Semipurity.exists_leibniz_quotient`: the operator on the quotient.
* `Semipurity.exists_pow_smul_quotient_eq_zero`: the quotient is supported on `x = 0`.
* `Semipurity.range_classDiv`, `Semipurity.ker_classDiv`: the classes killed by `x`.
* `Semipurity.isSMulRegular_quotient`: regularity passes to the quotient.
-/

namespace Semipurity

open IsLocalizedModule
open scoped Pointwise

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] (f : M →ₗ[R] M')

section Leibniz

variable (S : Submonoid R) [IsLocalizedModule S f] (δ : Derivation ℤ R R) (D : M →+ M)
  (hD : ∀ (a : R) (m : M), D (a • m) = a • D m + δ a • m)

include hD in
/-- The value of the extension at a fraction does not depend on the fraction. -/
theorem smul_sub_smul_eq {m m' : M} {s s' : S} {y : M'} (h : s • y = f m) (h' : s' • y = f m') :
    s' • (f (D m) - δ s • y) = s • (f (D m') - δ s' • y) := by
  obtain ⟨c, hc⟩ : ∃ c : S, c • (s' • m) = c • (s • m') :=
    exists_of_eq (S := S) (f := f) <| by
      rw [Submonoid.smul_def, Submonoid.smul_def, map_smul, map_smul, ← h, ← h',
        Submonoid.smul_def, Submonoid.smul_def, smul_smul, smul_smul, mul_comm]
  have e := congrArg (fun z => f (D z)) hc
  simp only [Submonoid.smul_def, smul_smul, hD, map_add, map_smul, Derivation.leibniz,
    smul_eq_mul, ← h, ← h'] at e
  apply IsLocalizedModule.smul_injective (S := S) f c
  simp only [Submonoid.smul_def, smul_sub, smul_smul]
  linear_combination (norm := module) e

include S hD in
/-- An operator obeying the Leibniz rule extends uniquely to a localisation. -/
theorem exists_leibniz_extension :
    ∃! D' : M' →+ M', (∀ m, D' (f m) = f (D m)) ∧
      ∀ (a : R) (y : M'), D' (a • y) = a • D' y + δ a • y := by
  have hval : ∀ y, ∃ z, ∀ (m : M) (s : S), s • y = f m → s • z = f (D m) - δ s • y := by
    intro y
    obtain ⟨⟨m, s⟩, h⟩ := surj S f y
    obtain ⟨z, hz⟩ := ((Module.End.isUnit_iff _).1 (map_units f s)).2 (f (D m) - δ s • y)
    refine ⟨z, fun m' s' h' => IsLocalizedModule.smul_injective (S := S) f s ?_⟩
    change s • s' • z = s • (f (D m') - δ s' • y)
    rw [← smul_sub_smul_eq f S δ D hD h h', smul_comm]
    exact congrArg (s' • ·) hz
  choose F hF using hval
  have hFf : ∀ m, F (f m) = f (D m) := fun m => by
    simpa using hF (f m) m 1 (one_smul _ _)
  have hadd : ∀ y₁ y₂, F (y₁ + y₂) = F y₁ + F y₂ := fun y₁ y₂ => by
    obtain ⟨⟨m₁, s₁⟩, h₁⟩ := surj S f y₁
    obtain ⟨⟨m₂, s₂⟩, h₂⟩ := surj S f y₂
    apply IsLocalizedModule.smul_injective (S := S) f (s₁ * s₂)
    simp only [Submonoid.smul_def] at h₁ h₂
    have h := hF (y₁ + y₂) ((s₂ : R) • m₁ + (s₁ : R) • m₂) (s₁ * s₂) <| by
      simp only [Submonoid.smul_def, Submonoid.coe_mul, map_add, map_smul, ← h₁, ← h₂]
      module
    have e₁ := hF y₁ m₁ s₁ h₁
    have e₂ := hF y₂ m₂ s₂ h₂
    simp only [Submonoid.smul_def, Submonoid.coe_mul, hD, map_add, map_smul, Derivation.leibniz,
      smul_eq_mul, ← h₁, ← h₂] at h e₁ e₂ ⊢
    linear_combination (norm := module) h - (s₂ : R) • e₁ - (s₁ : R) • e₂
  have hleib : ∀ (a : R) y, F (a • y) = a • F y + δ a • y := fun a y => by
    obtain ⟨⟨m, s⟩, h₁⟩ := surj S f y
    apply IsLocalizedModule.smul_injective (S := S) f s
    have h := hF (a • y) (a • m) s <| by rw [map_smul, ← h₁, smul_comm]
    have e₁ := hF y m s h₁
    simp only [Submonoid.smul_def] at h₁ h e₁ ⊢
    simp only [hD, map_add, map_smul, ← h₁] at h
    linear_combination (norm := module) h - a • e₁
  refine ⟨AddMonoidHom.mk' F hadd, ⟨hFf, hleib⟩, fun D₂ hD₂ => AddMonoidHom.ext fun y => ?_⟩
  obtain ⟨⟨m, s⟩, h⟩ := surj S f y
  apply IsLocalizedModule.smul_injective (S := S) f s
  change s • D₂ y = s • F y
  simp only [Submonoid.smul_def] at h
  rw [hF y m s h, ← hD₂.1, ← h, Submonoid.smul_def, hD₂.2, add_sub_cancel_right]

/-- An operator extending one of the module acts on the localisation modulo the module. -/
theorem exists_leibniz_quotient (D' : M' →+ M') (hf : ∀ m, D' (f m) = f (D m))
    (hleib : ∀ (a : R) (y : M'), D' (a • y) = a • D' y + δ a • y) :
    ∃ D'' : (M' ⧸ LinearMap.range f) →+ (M' ⧸ LinearMap.range f),
      (∀ y, D'' (Submodule.Quotient.mk y) = Submodule.Quotient.mk (D' y)) ∧
      ∀ (a : R) l, D'' (a • l) = a • D'' l + δ a • l := by
  refine ⟨QuotientAddGroup.map (LinearMap.range f).toAddSubgroup
    (LinearMap.range f).toAddSubgroup D' (by rintro _ ⟨m, rfl⟩; exact ⟨D m, (hf m).symm⟩),
    fun _ => rfl, fun a l => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ l
  exact congrArg Submodule.Quotient.mk (hleib a y)

end Leibniz

variable (x : R) [IsLocalizedModule (Submonoid.powers x) f]

/-- Every class of the localisation modulo the module is killed by a power of `x`. -/
theorem exists_pow_smul_quotient_eq_zero (l : M' ⧸ LinearMap.range f) : ∃ a : ℕ, x ^ a • l = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ l
  obtain ⟨⟨m, ⟨_, a, rfl⟩⟩, h⟩ := surj (Submonoid.powers x) f y
  exact ⟨a, (Submodule.Quotient.mk_eq_zero _).2 ⟨m, h.symm⟩⟩

/-- The class of `m / x` in the localisation modulo the module. -/
noncomputable def classDiv : M →ₗ[R] M' ⧸ LinearMap.range f :=
  (LinearMap.range f).mkQ ∘ₗ
    { toFun m := mk' f m (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x)
      map_add' m n := mk'_add f m n _
      map_smul' a m := mk'_smul f a m _ }

/-- The classes killed by `x` are the classes `m / x`. -/
theorem range_classDiv :
    LinearMap.range (classDiv f x) =
      LinearMap.ker (LinearMap.lsmul R (M' ⧸ LinearMap.range f) x) := by
  ext l
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ l
  simp only [LinearMap.mem_ker, LinearMap.lsmul_apply, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨m, hm⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, ← hm]
    change Submodule.Quotient.mk (x • _) = (0 : M' ⧸ LinearMap.range f)
    exact (Submodule.Quotient.mk_eq_zero _).2
      ⟨m, (mk'_cancel' f m (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x)).symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, congrArg Submodule.Quotient.mk (mk'_eq_iff.2 hm)⟩

variable {x} (hx : IsSMulRegular M x)

include hx in
/-- The localisation map at a regular element is injective. -/
theorem injective_of_isSMulRegular : Function.Injective f :=
  (injective_iff_isRegular (S := Submonoid.powers x) f).2 fun ⟨_, a, ha⟩ => by
    subst ha; exact hx.pow a

include hx in
/-- The class of `m / x` vanishes exactly for `m` divisible by `x`. -/
theorem ker_classDiv : LinearMap.ker (classDiv f x) = x • (⊤ : Submodule R M) := by
  ext m
  simp only [LinearMap.mem_ker, classDiv, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top,
    true_and, LinearMap.mem_range]
  refine exists_congr fun n => ?_
  change f n = mk' f m _ ↔ _
  rw [eq_comm, mk'_eq_iff, Submonoid.smul_def, ← map_smul,
    (injective_of_isSMulRegular f hx).eq_iff, eq_comm]

include hx in
/-- An element regular on the module modulo `x` is regular on the localisation modulo the
module. -/
theorem isSMulRegular_quotient {y : R}
    (hy : IsSMulRegular (M ⧸ x • (⊤ : Submodule R M)) y) :
    IsSMulRegular (M' ⧸ LinearMap.range f) y := by
  refine IsSMulRegular.of_right_eq_zero_of_smul fun l hl => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ l
  obtain ⟨⟨m, ⟨_, a, rfl⟩⟩, h⟩ := surj (Submonoid.powers x) f z
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hl
  obtain ⟨n, hn⟩ := hl
  rw [Submodule.Quotient.mk_eq_zero]
  simp only [Submonoid.smul_def] at h
  have hym : y • m = x ^ a • n := injective_of_isSMulRegular f hx <| by
    rw [map_smul, map_smul, ← h, hn, smul_comm]
  clear hn
  induction a generalizing z m n with
  | zero => exact ⟨m, by simpa using h.symm⟩
  | succ a ih =>
    obtain ⟨m', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
      ((Submodule.Quotient.mk_eq_zero (x • (⊤ : Submodule R M))).1
        (hy.right_eq_zero_of_smul (by
          rw [← Submodule.Quotient.mk_smul, hym, Submodule.Quotient.mk_eq_zero]
          exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
            ⟨x ^ a • n, Submodule.mem_top, by rw [smul_smul, ← pow_succ']⟩)))
    refine ih z m' ?_ n (hx ?_)
    · apply IsLocalizedModule.smul_injective (S := Submonoid.powers x) f
        ⟨x, Submonoid.mem_powers x⟩
      change x • x ^ a • z = x • f m'
      rw [smul_smul, ← pow_succ', h, map_smul]
    · change x • y • m' = x • x ^ a • n
      rw [smul_comm, hym, smul_smul, ← pow_succ']

end Semipurity
