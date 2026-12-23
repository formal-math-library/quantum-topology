/-
The localised homology sequence of a cone whose outer map vanishes after localisation.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Sequence
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Basic

/-!
# An exact sequence at a homology that localises to one tower

Let `A → A → L → A → A` be exact, the outer maps being `1 + T` for an involution `T`, and let `A`
localise at `U` to one copy of `F[U, U⁻¹]`.  Then `1 + T` vanishes after localisation, as this
ring is a domain of characteristic two, so `L` localises to two towers.

## Main results

* `HeegaardFloer.InvolutiveCone.localized_rank`: the ranks of `L`, `Q L` and `L / Q L`.
* `HeegaardFloer.InvolutiveCone.mem_qRange_iff`: membership in `Q L` is read in `A`.
* `HeegaardFloer.InvolutiveCone.mk_map_eq_zero_iff`: the inclusion of the second tower is
  injective after localisation.
-/

open scoped Polynomial
open Polynomial

namespace HeegaardFloer.InvolutiveCone

/-- A class vanishes at `U⁻¹` exactly when a power of the variable kills it. -/
theorem mk_eq_zero_iff {A : Type*} [AddCommGroup A] [Module (ZMod 2)[X] A] (a : A) :
    LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod
        2)[X])) A a = 0 ↔ ∃ n : ℕ, (X ^ n : (ZMod 2)[X]) • a = 0 := by
  rw [IsLocalizedModule.eq_zero_iff (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))]
  exact ⟨fun ⟨⟨_, n, rfl⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨⟨_, n, rfl⟩, h⟩⟩

/-- Localisation at the variable is exact. -/
theorem exact_map {A L N : Type*} [AddCommGroup A] [Module (ZMod 2)[X] A] [AddCommGroup L]
    [Module (ZMod 2)[X] L] [AddCommGroup N] [Module (ZMod 2)[X] N] {f : A →ₗ[(ZMod 2)[X]] L}
    {g : L →ₗ[(ZMod 2)[X]] N} (h : Function.Exact f g) :
    Function.Exact (LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))
        f) (LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) g) :=
  LocalizedModule.map_exact (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) f g h

variable {A L : Type*} [AddCommGroup A] [Module (ZMod 2)[X] A] [AddCommGroup L]
  [Module (ZMod 2)[X] L] {T : A →ₗ[(ZMod 2)[X]] A} {i : A →ₗ[(ZMod 2)[X]] L}
  {p : L →ₗ[(ZMod 2)[X]] A}

/-- An involution of a module localising to one tower is congruent to the identity there. -/
theorem localized_id_add_eq_zero (hT : ∀ a, T (T a) = a)
    (e : LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) A ≃ₗ[(Localization
        (Submonoid.powers (Polynomial.X : (ZMod
            2)[X])))] (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))) :
    LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) (LinearMap.id + T) = 0 := by
  have : _root_.IsDomain (Localization (Submonoid.powers (Polynomial.X : (ZMod
      2)[X]))) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)
  set T' := LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) T with hT'
  have hsq : ∀ b, T' (T' b) = b := fun b => by
    induction b using LocalizedModule.induction_on with
    | h a s => rw [hT', LocalizedModule.map_mk, LocalizedModule.map_mk, hT]
  set r := e (T' (e.symm 1)) with hr
  have hr' : ∀ b, T' b = r • b := fun b => e.injective <| by
    conv_lhs => rw [← e.symm_apply_apply b, ← mul_one (e b), ← smul_eq_mul, map_smul, map_smul,
      map_smul, ← hr, smul_eq_mul, mul_comm]
    rw [map_smul, smul_eq_mul]
  have hchar : (2 : (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))) = 0 := by
    rw [show (2 : (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))) = algebraMap
        (ZMod 2)[X] (Localization (Submonoid.powers (Polynomial.X : (ZMod
            2)[X]))) 2 from (map_ofNat _ 2).symm,
      show (2 : (ZMod 2)[X]) = C 2 from (map_ofNat C 2).symm, show (2 : ZMod 2) = 0 from rfl]
    simp
  have hone : r * r = 1 := by
    have := congrArg e (hsq (e.symm 1))
    rw [hr', hr', smul_smul, map_smul, e.apply_symm_apply, smul_eq_mul, mul_one] at this
    exact this
  have hr1 : r = 1 := by
    have : (r - 1) * (r - 1) = 0 := by linear_combination hone + (1 - r) * hchar
    exact sub_eq_zero.1 (mul_self_eq_zero.1 this)
  refine LinearMap.ext fun b => ?_
  rw [map_add, LinearMap.add_apply, ← hT', hr', hr1, one_smul, LinearMap.zero_apply,
    LocalizedModule.map_id, LinearMap.id_apply]
  rw [← two_smul (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) b, hchar, zero_smul]

section Sequence

variable (hT : ∀ a, T (T a) = a) (h₁ : Function.Exact (LinearMap.id + T :) i)
  (h₂ : Function.Exact i p) (h₃ : Function.Exact p (LinearMap.id + T :))
  (e : LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) A ≃ₗ[(Localization
      (Submonoid.powers (Polynomial.X : (ZMod
          2)[X])))] (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))))

include hT h₁ e in
/-- The inclusion of the second tower is injective after localisation. -/
theorem localized_injective : Function.Injective (LocalizedModule.map (Submonoid.powers
    (Polynomial.X : (ZMod 2)[X])) i) := by
  rw [← LinearMap.ker_eq_bot,
    LinearMap.exact_iff.1 (exact_map h₁), localized_id_add_eq_zero hT e,
    LinearMap.range_zero]

include hT h₃ e in
/-- The projection to the first tower is surjective after localisation. -/
theorem localized_surjective : Function.Surjective (LocalizedModule.map (Submonoid.powers
    (Polynomial.X : (ZMod 2)[X])) p) := by
  rw [← LinearMap.range_eq_top,
    ← LinearMap.exact_iff.1 (exact_map h₃), localized_id_add_eq_zero hT e,
    LinearMap.ker_zero]

include hT h₂ h₃ e in
/-- `Q L` is the kernel of the projection to the first tower. -/
theorem range_map_comp :
    LinearMap.range (LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) (i ∘ₗ p)) =
      LinearMap.ker (LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) p) := by
  have hc : LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) (i ∘ₗ p) =
      LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod
          2)[X])) i ∘ₗ LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) p := LinearMap.ext fun b => by
    induction b using LocalizedModule.induction_on with
    | h a s => simp [LocalizedModule.map_mk]
  rw [hc, LinearMap.range_comp, LinearMap.range_eq_top.2 (localized_surjective hT h₃ e),
    Submodule.map_top, LinearMap.exact_iff.1 (exact_map h₂)]

include hT h₂ h₃ e in
/-- A class is in `Q L` exactly when its projection dies after localisation. -/
theorem mem_qRange_iff (v : L) :
    LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod
        2)[X])) L v ∈ LinearMap.range (LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod
            2)[X])) (i ∘ₗ p)) ↔
      LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) A (p v) = 0 := by
  rw [range_map_comp hT h₂ h₃ e, LinearMap.mem_ker, LocalizedModule.mkLinearMap_apply,
    LocalizedModule.map_mk, LocalizedModule.mkLinearMap_apply]

include hT h₁ e in
/-- A class of `A` that survives localisation survives in the second tower. -/
theorem mk_map_eq_zero_iff (a : A) :
    LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) L (i
        a) = 0 ↔ LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod
            2)[X])) A a = 0 := by
  have : LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) L (i a) =
      LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod
          2)[X])) i (LocalizedModule.mkLinearMap (Submonoid.powers (Polynomial.X : (ZMod
              2)[X])) A a) := by
    simp [LocalizedModule.map_mk]
  rw [this, map_eq_zero_iff _ (localized_injective hT h₁ e)]

include hT h₁ h₂ h₃ e in
/-- **The two towers.**  `L` localises to a free module of rank two, in which `Q L` and the
quotient by it are free of rank one. -/
theorem localized_rank :
    (Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) (LocalizedModule
        (Submonoid.powers (Polynomial.X : (ZMod
            2)[X])) L) ∧ Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) (LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) L) = 2) ∧
      (Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) ↥(LinearMap.range
          (LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) (i ∘ₗ p))) ∧
        Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod
            2)[X]))) ↥(LinearMap.range (LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod
                2)[X])) (i ∘ₗ p))) = 1) ∧
      Module.Free (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))
        (LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) L ⧸ LinearMap.range
            (LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) (i ∘ₗ p))) ∧
      Module.finrank (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))
        (LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) L ⧸ LinearMap.range
            (LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) (i ∘ₗ
                p))) = 1 := by
  have : _root_.IsDomain (Localization (Submonoid.powers (Polynomial.X : (ZMod
      2)[X]))) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)
  have hi := localized_injective hT h₁ e
  have hp := localized_surjective hT h₃ e
  have hx := exact_map h₂
  have hR := range_map_comp hT h₂ h₃ e
  have eQ : ↥(LinearMap.range (LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))
      (i ∘ₗ p))) ≃ₗ[(Localization (Submonoid.powers (Polynomial.X : (ZMod
          2)[X])))] (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) :=
    (LinearEquiv.ofEq _ _ (hR.trans (LinearMap.exact_iff.1 hx))).trans
      ((LinearEquiv.ofInjective _ hi).symm.trans e)
  have eP : (LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) L ⧸ LinearMap.range
      (LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) (i ∘ₗ
          p))) ≃ₗ[(Localization (Submonoid.powers (Polynomial.X : (ZMod
              2)[X])))] (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) :=
    (Submodule.quotEquivOfEq _ _ hR).trans
      ((LinearMap.quotKerEquivOfSurjective _ hp).trans e)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (e.toLinearMap ∘ₗ LocalizedModule.map
      (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) p)
    LinearMap.id (e.surjective.comp hp)
  have hs' : LocalizedModule.map (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) p ∘ₗ (s ∘ₗ
      e.toLinearMap) = LinearMap.id :=
    LinearMap.ext fun b => e.injective (by simpa using LinearMap.congr_fun hs (e b))
  have eL : LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) L ≃ₗ[(Localization
      (Submonoid.powers (Polynomial.X : (ZMod
          2)[X])))] (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) × (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X]))) :=
    (hx.splitSurjectiveEquiv hi ⟨_, hs'⟩).1.trans (e.prodCongr e)
  refine ⟨⟨Module.Free.of_equiv eL.symm, ?_⟩, ⟨Module.Free.of_equiv eQ.symm, ?_⟩,
    Module.Free.of_equiv eP.symm, ?_⟩
  · rw [eL.finrank_eq, Module.finrank_prod, Module.finrank_self]
  · rw [eQ.finrank_eq, Module.finrank_self]
  · rw [eP.finrank_eq, Module.finrank_self]

end Sequence

end HeegaardFloer.InvolutiveCone
