/-
The universal property of the coefficient ring of the Homfly skein theory.
-/
import Canon.Homfly.CoefficientRing
import Mathlib.RingTheory.Localization.Basic

/-!
# The universal property of the coefficient ring

The coefficient ring of the Homfly skein theory is the initial ring with three units `x`, `v`, `s`
for which every `s ^ r - s ^ (-r)`, `r ≥ 1`, is invertible.

## Main results

* `Homfly.isCoefficientRing_iff_existsUnique`.
-/

open MvPolynomial

namespace Homfly

universe u

/-- For units `a`, `b`, `c` of a ring, the elements that the coefficient ring inverts have
invertible values exactly if every `c ^ r - c ^ (-r)` is invertible. -/
theorem forall_isUnit_eval₂Hom_iff {S : Type*} [CommRing S] (a b c : Sˣ) :
    (∀ p ∈ Submonoid.closure (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℤ) ∪
        Set.range fun r : ℕ => (X 2 : MvPolynomial (Fin 3) ℤ) ^ (2 * (r + 1)) - 1),
      IsUnit (eval₂Hom (Int.castRingHom S) ![(a : S), b, c] p)) ↔
    ∀ r : ℕ, IsUnit (((c ^ (r + 1) : Sˣ) : S) - (c⁻¹ ^ (r + 1) : Sˣ)) := by
  have h (r : ℕ) : eval₂Hom (Int.castRingHom S) ![(a : S), b, c] (X 2 ^ (2 * (r + 1)) - 1) =
      (((c ^ (r + 1) : Sˣ) : S) - (c⁻¹ ^ (r + 1) : Sˣ)) * (c ^ (r + 1) : Sˣ) := by
    rw [sub_mul, ← Units.val_mul, ← Units.val_mul, ← mul_pow c⁻¹, inv_mul_cancel, one_pow,
      ← pow_add, ← two_mul]
    rw [map_sub, map_pow, map_one, coe_eval₂Hom, eval₂_X]
    simp
  refine ⟨fun H r => ?_, fun H p hp => ?_⟩
  · have := H _ (Submonoid.subset_closure (.inr ⟨r, rfl⟩))
    rwa [h, Units.isUnit_mul_units] at this
  · refine (Submonoid.closure_le (S := (IsUnit.submonoid S).comap
      (eval₂Hom (Int.castRingHom S) ![(a : S), b, c]))).2 ?_ hp
    rintro _ (⟨i, rfl⟩ | ⟨r, rfl⟩)
    · fin_cases i <;> simp [IsUnit.mem_submonoid_iff]
    · exact (congrArg IsUnit (h r)).mpr ((H r).mul (Units.isUnit _))

/-- **The coefficient ring is the initial ring of its kind.**  A ring with three units `x`, `v`, `s`
is the coefficient ring exactly if every `s ^ r - s ^ (-r)`, `r ≥ 1`, is invertible and three units
`a`, `b`, `c` of any other ring with this property are the images of `x`, `v`, `s` under exactly one
ring homomorphism. -/
theorem isCoefficientRing_iff_existsUnique {R : Type u} [CommRing R] {x v s : Rˣ} :
    IsCoefficientRing x v s ↔
      (∀ r : ℕ, IsUnit (((s ^ (r + 1) : Rˣ) : R) - (s⁻¹ ^ (r + 1) : Rˣ))) ∧
      ∀ (S : Type u) [CommRing S] (a b c : Sˣ),
        (∀ r : ℕ, IsUnit (((c ^ (r + 1) : Sˣ) : S) - (c⁻¹ ^ (r + 1) : Sˣ))) →
          ∃! φ : R →+* S, φ x = a ∧ φ v = b ∧ φ s = c := by
  let D := Submonoid.closure (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℤ) ∪
    Set.range fun r : ℕ => (X 2 : MvPolynomial (Fin 3) ℤ) ^ (2 * (r + 1)) - 1)
  let : Algebra (MvPolynomial (Fin 3) ℤ) R :=
    (eval₂Hom (Int.castRingHom R) ![(x : R), (v : R), (s : R)]).toAlgebra
  have hX {S : Type u} [CommRing S] (φ : R →+* S) (a b c : Sˣ) :
      φ.comp (algebraMap (MvPolynomial (Fin 3) ℤ) R) =
        eval₂Hom (Int.castRingHom S) ![(a : S), b, c] ↔ φ x = a ∧ φ v = b ∧ φ s = c := by
    refine ⟨fun h => ?_, fun ⟨h₀, h₁, h₂⟩ =>
      MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_⟩
    · have h (i : Fin 3) : φ (![(x : R), v, s] i) = ![(a : S), b, c] i := by
        simpa [RingHom.algebraMap_toAlgebra] using RingHom.congr_fun h (X i)
      exact ⟨h 0, h 1, h 2⟩
    · fin_cases i <;> simpa [RingHom.algebraMap_toAlgebra]
  refine ⟨fun h => ?_, fun ⟨h, H⟩ => ?_⟩
  · have : IsLocalization D R := h
    refine ⟨(forall_isUnit_eval₂Hom_iff x v s).1 fun p hp => IsLocalization.map_units R ⟨p, hp⟩,
      fun S _ a b c hc => ?_⟩
    have hD := (forall_isUnit_eval₂Hom_iff a b c).2 hc
    simp only [← hX]
    exact ⟨IsLocalization.lift fun p : D => hD p p.2, IsLocalization.lift_comp _,
      fun φ hφ => IsLocalization.ringHom_ext D (hφ.trans (IsLocalization.lift_comp _).symm)⟩
  · let L := ULift.{u} (Localization D)
    have hL : IsLocalization D L := IsLocalization.isLocalization_of_algEquiv D
      (ULift.algEquiv.symm : Localization D ≃ₐ[MvPolynomial (Fin 3) ℤ] L)
    let U (i : Fin 3) : Lˣ :=
      (IsLocalization.map_units L (⟨X i, Submonoid.subset_closure (.inl ⟨i, rfl⟩)⟩ : D)).unit
    have hU : algebraMap (MvPolynomial (Fin 3) ℤ) L =
        eval₂Hom (Int.castRingHom L) ![(U 0 : L), U 1, U 2] :=
      MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by fin_cases i <;> simp [U]
    obtain ⟨φ, hφ, -⟩ := H L (U 0) (U 1) (U 2)
      ((forall_isUnit_eval₂Hom_iff _ _ _).1 fun p hp =>
        hU ▸ IsLocalization.map_units L (⟨p, hp⟩ : D))
    rw [← hX, ← hU] at hφ
    have hR := (forall_isUnit_eval₂Hom_iff x v s).2 h
    let ψ : L →+* R := IsLocalization.lift fun p : D => hR p p.2
    have hψ : ψ.comp (algebraMap _ L) = algebraMap _ R := IsLocalization.lift_comp _
    refine IsLocalization.isLocalization_of_algEquiv D (AlgEquiv.ofRingEquiv
      (f := .ofRingHom ψ φ ((H R x v s h).unique ((hX _ _ _ _).1 ?_) ⟨rfl, rfl, rfl⟩)
        (IsLocalization.ringHom_ext D ?_)) (RingHom.congr_fun hψ) : L ≃ₐ[_] R)
    · exact (congrArg ψ.comp hφ).trans hψ
    · exact (congrArg φ.comp hψ).trans hφ

end Homfly
