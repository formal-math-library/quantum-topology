/-
Extension of tangent vectors to the points over them.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Smooth.Field

/-!
# Extension of tangent vectors

In characteristic zero a field extension of finite type is formally smooth, so a derivation of
the field of a point of `Spec B` with values in a field extends to the field of every point over
it.  Hence a tangent vector along the closure of a point of `Spec B` lifts to one along the closure
of any point of `Spec A` over it.

## Main results

* `GarsideBaxter.MooreTachikawa.IsTangentAt.exists_extension`: the lift.
-/

noncomputable section

namespace GarsideBaxter.MooreTachikawa

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- A tangent vector along the closure of `φ` lifts along the closure of any point `ψ` over it. -/
theorem IsTangentAt.exists_extension [Algebra.FiniteType ℂ A] {K : Type} [Field K]
    [Algebra ℂ K] (f : B →ₐ[ℂ] A) (ψ : A →ₐ[ℂ] K) {φ : B →ₐ[ℂ] K} (hφ : ψ.comp f = φ)
    {δ : B →ₗ[ℂ] K} (hδ : IsTangentAt φ δ) (hker : ∀ b, φ b = 0 → δ b = 0) :
    ∃ δ' : A →ₗ[ℂ] K, IsTangentAt ψ δ' ∧ (∀ a, ψ a = 0 → δ' a = 0) ∧ ∀ b, δ' (f b) = δ b := by
  classical
  let τ : B →ₐ[ℂ] DualNumber K := dualPoint φ δ hδ
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let R := B ⧸ RingHom.ker φ
  let τ' : R →ₐ[ℂ] DualNumber K := Ideal.Quotient.liftₐ _ τ fun b hb ↦
    TrivSqZeroExt.ext (by simpa [τ, dualPoint_apply] using hb)
      (by simpa [τ, dualPoint_apply] using hker b hb)
  let φ' : R →ₐ[ℂ] K := Ideal.Quotient.liftₐ _ φ fun b hb ↦ hb
  have hφ' : Function.Injective φ' := RingHom.kerLift_injective φ.toRingHom
  have hunit : ∀ x : nonZeroDivisors R, IsUnit (τ' x) := fun ⟨x, hx⟩ ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    refine isUnit_iff_ne_zero.mpr fun h ↦ nonZeroDivisors.ne_zero hx (hφ' ?_)
    rw [map_zero]
    change φ b = 0
    change (τ b).fst = 0 at h
    simpa [τ, dualPoint_apply] using h
  let F := FractionRing R
  let D : F →ₐ[ℂ] DualNumber K := IsLocalization.liftAlgHom (f := τ') hunit
  let j : F →ₐ[ℂ] K := (TrivSqZeroExt.fstHom ℂ K K).comp D
  let : Algebra F K := j.toRingHom.toAlgebra
  have : IsScalarTower ℂ F K := .of_algebraMap_eq fun t ↦ (j.commutes t).symm
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  let E := IntermediateField.adjoin F ((s.image ψ : Finset K) : Set K)
  have : Algebra.EssFiniteType F E :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_finset _)
  have hmem : ∀ a, ψ a ∈ E := fun a ↦ by
    induction hs.ge (Algebra.mem_top (x := a)) using Algebra.adjoin_induction with
    | mem x hx =>
      exact IntermediateField.subset_adjoin F _ (by simpa using ⟨x, hx, rfl⟩)
    | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ F K]
      exact E.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let : Algebra F (DualNumber K) := D.toRingHom.toAlgebra
  let g : DualNumber K →ₐ[F] K :=
    { toRingHom := (TrivSqZeroExt.fstHom K K K).toRingHom, commutes' := fun _ ↦ rfl }
  have hg : Function.Surjective g := fun k ↦ ⟨TrivSqZeroExt.inl k, rfl⟩
  have hnil : IsNilpotent (RingHom.ker (g : DualNumber K →+* K)) := by
    refine ⟨2, ?_⟩
    rw [Submodule.pow_succ, Submodule.pow_one, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    rw [Ideal.mem_bot]
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    exact TrivSqZeroExt.ext (by simp [hx']) (by simp [hx', hy'])
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  let lift := Algebra.FormallySmooth.liftOfSurjective E.val g hg hnil
  let e : A → E := fun a ↦ ⟨ψ a, hmem a⟩
  have hlift : ∀ a, (lift (e a)).fst = ψ a := fun a ↦
    Algebra.FormallySmooth.liftOfSurjective_apply E.val g hg hnil (e a)
  refine ⟨
    { toFun := fun a ↦ (lift (e a)).snd
      map_add' := fun x y ↦ ?_
      map_smul' := fun t x ↦ ?_ },
    fun x y ↦ ?_, fun a ha ↦ ?_, fun b ↦ ?_⟩
  · rw [show e (x + y) = e x + e y from Subtype.ext (map_add ψ x y), map_add,
      TrivSqZeroExt.snd_add]
  · have : e (t • x) = algebraMap F E (algebraMap ℂ F t) * e x := Subtype.ext <| by
      show ψ (t • x) = algebraMap F K (algebraMap ℂ F t) * ψ x
      rw [← IsScalarTower.algebraMap_apply, map_smul, Algebra.smul_def]
    rw [this, map_mul, lift.commutes, show algebraMap F (DualNumber K) (algebraMap ℂ F t) =
      algebraMap ℂ (DualNumber K) t from D.commutes t, ← Algebra.smul_def]
    rfl
  · change (lift (e (x * y))).snd = ψ x * (lift (e y)).snd + (lift (e x)).snd * ψ y
    rw [show e (x * y) = e x * e y from Subtype.ext (map_mul ψ x y), map_mul,
      TrivSqZeroExt.snd_mul, hlift, hlift]
    simp [mul_comm]
  · change (lift (e a)).snd = 0
    rw [show e a = 0 from Subtype.ext ha, map_zero, TrivSqZeroExt.snd_zero]
  · change (lift (e (f b))).snd = δ b
    have hDb : D (algebraMap R F (Ideal.Quotient.mk _ b)) = τ b :=
      IsLocalization.lift_eq hunit _
    have : e (f b) = algebraMap F E (algebraMap R F (Ideal.Quotient.mk _ b)) := Subtype.ext <| by
      show ψ (f b) = (D (algebraMap R F (Ideal.Quotient.mk _ b))).fst
      rw [hDb, ← AlgHom.comp_apply, hφ]
      simp [τ, dualPoint_apply]
    rw [this, lift.commutes]
    show (D _).snd = _
    rw [hDb]
    simp [τ, dualPoint_apply]

end GarsideBaxter.MooreTachikawa
