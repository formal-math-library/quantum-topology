import Canon.Lemmas.ClassicalLanglands.LocalFrame.Slice
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Coordinates of a smooth algebra are étale

A formally smooth algebra with a coordinate system is formally étale over the polynomial ring in
the coordinates.

## Main results

* `DerivedGeometry.CoordinateSystem.exists_formallyEtale`: the étale map of the coordinates.
-/

noncomputable section

open KaehlerDifferential Algebra

namespace DerivedGeometry.CoordinateSystem

universe u v

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {ι : Type v}

/-- A formally smooth algebra is formally étale over a polynomial ring whose variables go to
coordinates. -/
theorem formallyEtale_mvPolynomial [FormallySmooth k A] {σ : Type u}
    (c : CoordinateSystem k A σ) [Algebra (MvPolynomial σ k) A]
    [IsScalarTower k (MvPolynomial σ k) A]
    (h : ∀ i, algebraMap (MvPolynomial σ k) A (MvPolynomial.X i) = c.coord i) :
    FormallyEtale (MvPolynomial σ k) A := by
  let b := (mvPolynomialBasis k σ).baseChange A
  have hb : mapBaseChange k (MvPolynomial σ k) A = (b.equiv c.basis (Equiv.refl σ)).toLinearMap :=
    b.ext fun i => by
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, c.basis_apply, ← h]
      simp [b, mapBaseChange_tmul]
  have hbij : Function.Bijective (mapBaseChange k (MvPolynomial σ k) A) := by
    rw [hb]; exact (b.equiv c.basis (Equiv.refl σ)).bijective
  refine ⟨⟨fun x y => ?_⟩, ⟨fun x y => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := KaehlerDifferential.map_surjective k (MvPolynomial σ k) A x
    obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective k (MvPolynomial σ k) A y
    rw [← sub_eq_zero, ← map_sub]
    exact (exact_mapBaseChange_map k (MvPolynomial σ k) A _).2 (hbij.2 _)
  · have hδ (z : H1Cotangent (MvPolynomial σ k) A) :
        H1Cotangent.δ k (MvPolynomial σ k) A z = 0 :=
      hbij.1 (((H1Cotangent.exact_δ_mapBaseChange k (MvPolynomial σ k) A).apply_apply_eq_zero
        z).trans (map_zero _).symm)
    obtain ⟨x', rfl⟩ := (H1Cotangent.exact_map_δ k (MvPolynomial σ k) A x).1 (hδ x)
    obtain ⟨y', rfl⟩ := (H1Cotangent.exact_map_δ k (MvPolynomial σ k) A y).1 (hδ y)
    exact congrArg _ (Subsingleton.elim x' y')

/-- A smooth algebra with coordinates is formally étale over a polynomial ring. -/
theorem exists_formallyEtale [FormallySmooth k A] [Finite ι] (c : CoordinateSystem k A ι) :
    ∃ (σ : Type u) (_ : Finite σ) (_ : Algebra (MvPolynomial σ k) A),
      IsScalarTower k (MvPolynomial σ k) A ∧ FormallyEtale (MvPolynomial σ k) A := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let e' := e.trans Equiv.ulift.{u}.symm
  let c' : CoordinateSystem k A (ULift.{u} (Fin n)) := c.reindex e'
  let φ : MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] A := MvPolynomial.aeval c'.coord
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  exact ⟨_, inferInstance, _, this,
    formallyEtale_mvPolynomial c' fun i => MvPolynomial.aeval_X _ _⟩

end DerivedGeometry.CoordinateSystem

end
