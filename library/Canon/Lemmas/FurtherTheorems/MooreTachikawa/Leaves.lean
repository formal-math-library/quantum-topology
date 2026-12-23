/-
Points of holonomic Poisson algebras at which the bracket vanishes.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Unramified.Field

/-!
# Points that are symplectic leaves

A point at which all brackets vanish is a symplectic leaf of its own.  A holonomic algebra of finite
type has finitely many of them.

## Main results

* `FurtherTheorems.MooreTachikawa.finite_setOf_bracket_mem`: there are finitely many such points.
-/

noncomputable section

open scoped KaehlerDifferential

namespace FurtherTheorems.MooreTachikawa

open GarsideBaxter.MooreTachikawa

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- An irreducible closed subvariety of a holonomic variety on which all brackets vanish is a point. -/
theorem isMaximal_of_bracket_mem [Algebra.FiniteType ℂ A] (hP : IsHolonomic P) (p : Ideal A)
    [p.IsPrime] (hp : ∀ a b, P.bracket a b ∈ p) : p.IsMaximal := by
  let L := FractionRing (A ⧸ p)
  let K := AlgebraicClosure L
  let φ : A →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ (A ⧸ p) L).comp (Ideal.Quotient.mkₐ ℂ p)
  have hφ : ∀ a, φ a = 0 ↔ a ∈ p := fun a ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff (algebraMap (A ⧸ p) L) (IsFractionRing.injective _ _)
  let ι : L →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ L K
  have hD : ∀ (D : Derivation ℂ L L) a, D (φ a) = 0 := fun D a ↦ by
    have h := hP.sum_mul_eq_zero (ι := Unit) (φ := ι.comp φ)
      (δ := ι.toLinearMap ∘ₗ D.toLinearMap ∘ₗ φ.toLinearMap) (c := fun _ ↦ 1) (x := fun _ ↦ a)
      (fun a b ↦ by simp [mul_comm]) (fun a ha ↦ ?_) fun h ↦ ?_
    · exact ι.injective (by simpa using h)
    · have : φ a = 0 := ι.injective (by simpa using ha)
      simp [this]
    · simp [(hφ _).mpr (hp h a)]
  have hD0 : ∀ (D : Derivation ℂ L L) x, D x = 0 := fun D x ↦ by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ p) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb' : φ b ≠ 0 := fun h ↦
      nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.mpr ((hφ b).mp h))
    have h := D.leibniz (φ b) (φ a / φ b)
    rw [mul_div_cancel₀ _ hb', hD, hD, smul_zero, add_zero, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hb'
  have : Subsingleton Ω[L⁄ℂ] := by
    refine ⟨fun x y ↦ ?_⟩
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff L]
    intro f
    rw [Derivation.liftKaehlerDifferential_unique f 0
      (Derivation.ext fun x ↦ hD0 (f.compDer (KaehlerDifferential.D ℂ L)) x), LinearMap.zero_apply]
  have : Algebra.FormallyUnramified ℂ L := ⟨this⟩
  have : Algebra.EssFiniteType ℂ L := Algebra.EssFiniteType.comp ℂ (A ⧸ p) L
  have : Algebra.IsSeparable ℂ L := Algebra.FormallyUnramified.isSeparable ℂ L
  rw [show p = RingHom.ker φ from Ideal.ext fun a ↦ (hφ a).symm]
  exact RingHom.ker_isMaximal_of_surjective _ fun x ↦
    have ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := L)).2 x
    ⟨algebraMap ℂ A c, (φ.commutes c).trans hc⟩

/-- A holonomic variety has finitely many points at which all brackets vanish. -/
theorem finite_setOf_bracket_mem [Algebra.FiniteType ℂ A] (hP : IsHolonomic P) :
    {m : Ideal A | m.IsMaximal ∧ ∀ a b, P.bracket a b ∈ m}.Finite := by
  have := Algebra.FiniteType.isNoetherianRing ℂ A
  let I : Ideal A := Ideal.span {x | ∃ a b, P.bracket a b = x}
  refine (I.finite_minimalPrimes_of_isNoetherianRing A).subset fun m ⟨hm, h⟩ ↦ ?_
  have hI : I ≤ m := Ideal.span_le.mpr fun x ⟨a, b, hx⟩ ↦ hx ▸ h a b
  obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le hI
  have := hp.1.1
  have hmax := isMaximal_of_bracket_mem hP p fun a b ↦ hp.1.2 (Ideal.subset_span ⟨a, b, rfl⟩)
  rwa [← hmax.eq_of_le hm.ne_top hpm]

end FurtherTheorems.MooreTachikawa
