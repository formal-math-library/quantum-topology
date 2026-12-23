import Canon.Other.Proofs.Category.BasedRing.Basic
import Canon.RingTheory.ZPlusRing
import Mathlib.Algebra.Algebra.Bilinear

/-!
# `ℤ₊`-bases, `ℤ₊`-rings and based rings

A `ℤ₊`-ring and a based ring are defined twice, as structures in the namespace `Canon` and as
conjunctions outside it, in both cases as properties of a basis of a ring over `ℤ`.  The two
versions hold for the same bases.

## Main results

* `Published.Links.ZPlusRing.isZPlusBasis_iff`, `Published.Links.ZPlusRing.isZPlusRing_iff`.
* `Published.Links.ZPlusRing.isBasedInvolution_iff`: the two descriptions of the involution of a
  based ring agree.
* `Published.Links.ZPlusRing.isBasedRing_iff`.
-/

open Module

namespace Published.Links.ZPlusRing

variable {ι A : Type*} [Ring A] {b : Basis ι ℤ A}

/-- **`ℤ₊`-bases agree**: `Canon.IsZPlusBasis` and `IsZPlusBasis` hold for the same bases of a ring
over `ℤ`. -/
theorem isZPlusBasis_iff : Canon.IsZPlusBasis b ↔ IsZPlusBasis b :=
  Iff.rfl

/-- **`ℤ₊`-rings agree**: `Canon.IsZPlusRing` and `IsZPlusRing` hold for the same rings with a
basis over `ℤ`. -/
theorem isZPlusRing_iff : Canon.IsZPlusRing b ↔ IsZPlusRing b :=
  ⟨fun h => ⟨h.isZPlusBasis, h.repr_one_nonneg⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The functional `Canon.unitTrace`, which adds up the coefficients at the basis elements that
occur in `1`, is the additive map `ZPlusRingB.tau`. -/
theorem unitTrace_eq_tau (x : A) : Canon.unitTrace b x = ZPlusRingB.tau b x := by
  classical
  suffices h : Canon.unitTrace b = (ZPlusRingB.tau b).toIntLinearMap from LinearMap.congr_fun h x
  refine b.ext fun i => ?_
  simp [Canon.unitTrace_apply, ZPlusRingB.tau, ZPlusRingB.unitIndices, Set.indicator_apply]

/-- The involutions of `Canon.IsBasedRing` are those of `IsBasedRing`: it is enough to ask of basis
elements that the linear extension reverses products. -/
theorem isBasedInvolution_iff {σ : ι → ι} :
    Canon.IsBasedInvolution b σ ↔ Function.Involutive σ ∧
      (∀ x y : A, b.constr ℤ (fun i => b (σ i)) (x * y) =
        b.constr ℤ (fun i => b (σ i)) y * b.constr ℤ (fun i => b (σ i)) x) ∧
      (∀ j, ZPlusRingB.tau b (b (σ j) * b j) = 1) ∧
      ∀ i j, i ≠ σ j → ZPlusRingB.tau b (b i * b j) = 0 := by
  classical
  refine ⟨fun h => ⟨h.involutive, fun x y => ?_, fun j => ?_, fun i j hij => ?_⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, fun i j => by simp [h₂], fun i j => ?_⟩⟩
  · set s : A →ₗ[ℤ] A := b.constr ℤ fun i => b (σ i)
    suffices h' : (LinearMap.mul ℤ A).compr₂ s = (LinearMap.mul ℤ A).flip.compl₁₂ s s from
      LinearMap.congr_fun₂ h' x y
    refine b.ext fun i => b.ext fun j => ?_
    simpa [s] using h.constr_mul i j
  · simp [← unitTrace_eq_tau, h.unitTrace_mul]
  · simp [← unitTrace_eq_tau, h.unitTrace_mul, hij]
  · rw [unitTrace_eq_tau]
    split_ifs with hij
    · rw [hij, h₃]
    · exact h₄ i j hij

/-- **Based rings agree**: `Canon.IsBasedRing` and `IsBasedRing` hold for the same rings with a
basis over `ℤ`. -/
theorem isBasedRing_iff : Canon.IsBasedRing b ↔ IsBasedRing b := by
  refine ⟨fun h => ⟨isZPlusRing_iff.1 h.toIsZPlusRing, ?_⟩, fun h => ⟨isZPlusRing_iff.2 h.1, ?_⟩⟩
  · exact h.exists_involution.imp fun _ => isBasedInvolution_iff.1
  · exact h.2.imp fun _ => isBasedInvolution_iff.2

end Published.Links.ZPlusRing
