import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeDerivation
import Canon.Lemmas.ClassicalLanglands.LocalFrame.RelativeCoordinates
import Canon.Lemmas.LanglandsStatement.Whittaker.CoordinateEtale
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Coordinates on the functions of a product

Coordinates of `B₁` and `B₂` together are coordinates of `B₁ ⊗ B₂`, and the polynomial map in the
coordinates of two smooth algebras is flat on their tensor product.

## Main results

* `LanglandsSatake.exists_productCoordinates`
* `LanglandsSatake.flat_productCoordinates`
-/

noncomputable section

open TensorProduct KaehlerDifferential DerivedGeometry MvPolynomial

universe u

namespace LanglandsSatake

variable {k B₁ B₂ A : Type u} [CommRing k] [CommRing B₁] [Algebra k B₁] [CommRing B₂]
  [Algebra k B₂] [CommRing A] [Algebra k A] [Algebra B₁ A] [Algebra B₂ A] [IsScalarTower k B₁ A]
  [IsScalarTower k B₂ A] [Algebra.IsPushout k B₁ B₂ A] {m n : ℕ}

/-- Coordinates of the factors are coordinates of the pushout. -/
theorem exists_productCoordinates [Algebra.FormallySmooth k B₂]
    (c₁ : CoordinateSystem k B₁ (Fin m)) (c₂ : CoordinateSystem k B₂ (Fin n)) :
    ∃ c : CoordinateSystem k A (Fin (m + n)),
      c.coord = Fin.append (fun i => algebraMap B₁ A (c₁.coord i))
        fun j => algebraMap B₂ A (c₂.coord j) := by
  let r := c₂.baseChange B₁ A
  have : Algebra.FormallySmooth B₁ A :=
    Algebra.FormallySmooth.of_equiv (Algebra.IsPushout.equiv k B₁ B₂ A)
  let g : Ω[A⁄B₁] →ₗ[A] Ω[A⁄k] := r.basis.constr ℕ fun j => D k A (r.coord j)
  have hg : KaehlerDifferential.map k B₁ A A ∘ₗ g = LinearMap.id := r.basis.ext fun j => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.id_apply, map_D, r.basis_apply]
    rfl
  have hinj : Function.Injective (mapBaseChange k B₁ A) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k B₁ A x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  let E := ((exact_mapBaseChange_map k B₁ A).splitSurjectiveEquiv hinj ⟨g, hg⟩).1.symm
  let b := (((c₁.basis.baseChange A).prod r.basis).map E).reindex finSumFinEquiv
  refine ⟨⟨Fin.append (fun i => algebraMap B₁ A (c₁.coord i)) r.coord, b, fun i => ?_⟩, rfl⟩
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · refine Eq.trans (b := E (c₁.basis.baseChange A i, 0)) (by simp [b]) ?_
    change (mapBaseChange k B₁ A ∘ₗ LinearMap.fst A (A ⊗[B₁] Ω[B₁⁄k]) Ω[A⁄B₁] +
      g ∘ₗ LinearMap.snd A (A ⊗[B₁] Ω[B₁⁄k]) Ω[A⁄B₁])
      (c₁.basis.baseChange A i, 0) = _
    simp [c₁.basis_apply]
  · refine Eq.trans (b := E (0, r.basis j)) (by simp [b]) ?_
    change (mapBaseChange k B₁ A ∘ₗ LinearMap.fst A (A ⊗[B₁] Ω[B₁⁄k]) Ω[A⁄B₁] +
      g ∘ₗ LinearMap.snd A (A ⊗[B₁] Ω[B₁⁄k]) Ω[A⁄B₁]) (0, r.basis j) = _
    simp [g]

/-- The polynomial map in the coordinates of a smooth algebra is flat. -/
theorem flat_aeval_coord [Algebra.Smooth k B₁] (c : CoordinateSystem k B₁ (Fin m)) :
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin m) k →ₐ[k] B₁).Flat := by
  let e : Fin m ≃ ULift.{u} (Fin m) := Equiv.ulift.{u}.symm
  let c' := c.reindex e
  let φ : MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] B₁ := MvPolynomial.aeval c'.coord
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) B₁ :=
    IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have := CoordinateSystem.formallyEtale_mvPolynomial c' fun i => MvPolynomial.aeval_X _ _
  have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m)) k) B₁ :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation k _ _
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) B₁ := { }
  have hφ : φ.toRingHom.Flat :=
    RingHom.flat_algebraMap_iff.2 (inferInstance : Module.Flat _ B₁)
  have he : (MvPolynomial.aeval c.coord : MvPolynomial (Fin m) k →ₐ[k] B₁) =
      φ.comp (MvPolynomial.renameEquiv k e).toAlgHom := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [φ, c', e]
  rw [he]
  exact RingHom.Flat.comp (.of_bijective (MvPolynomial.renameEquiv k e).bijective) hφ

/-- **The polynomial map in the coordinates of both factors is flat.** -/
theorem flat_productCoordinates [Algebra.Smooth k B₁] [Algebra.Smooth k B₂]
    (c₁ : CoordinateSystem k B₁ (Fin m)) (c₂ : CoordinateSystem k B₂ (Fin n)) :
    (MvPolynomial.aeval (Fin.append (fun i => algebraMap B₁ A (c₁.coord i))
      fun j => algebraMap B₂ A (c₂.coord j)) : MvPolynomial (Fin (m + n)) k →ₐ[k] A).Flat := by
  let eA : B₁ ⊗[k] B₂ ≃ₐ[k] A := (Algebra.IsPushout.equiv k B₁ B₂ A).restrictScalars k
  let e : MvPolynomial (Fin (m + n)) k ≃ₐ[k] MvPolynomial (Fin m) k ⊗[k] MvPolynomial (Fin n) k :=
    (MvPolynomial.renameEquiv k finSumFinEquiv.symm).trans
      (MvPolynomial.tensorEquivSum k (Fin m) (Fin n) k).symm
  let F := Algebra.TensorProduct.map
    (MvPolynomial.aeval c₁.coord : MvPolynomial (Fin m) k →ₐ[k] B₁)
    (MvPolynomial.aeval c₂.coord : MvPolynomial (Fin n) k →ₐ[k] B₂)
  have h : (MvPolynomial.aeval (Fin.append (fun i => algebraMap B₁ A (c₁.coord i))
      fun j => algebraMap B₂ A (c₂.coord j)) : MvPolynomial (Fin (m + n)) k →ₐ[k] A) =
      eA.toAlgHom.comp (F.comp e.toAlgHom) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    have hl : ∀ i, (MvPolynomial.tensorEquivSum k (Fin m) (Fin n) k).symm (X (.inl i)) =
        X i ⊗ₜ 1 := fun i => (AlgEquiv.symm_apply_eq _).2 (by simp)
    have hr : ∀ i, (MvPolynomial.tensorEquivSum k (Fin m) (Fin n) k).symm (X (.inr i)) =
        1 ⊗ₜ X i := fun i => (AlgEquiv.symm_apply_eq _).2 (by simp)
    induction i using Fin.addCases with
    | left i => simp [eA, e, F, hl, Algebra.IsPushout.equiv_tmul]
    | right j => simp [eA, e, F, hr, Algebra.IsPushout.equiv_tmul]
  rw [h]
  exact RingHom.Flat.comp (RingHom.Flat.comp (.of_bijective e.bijective)
    (RingHom.Flat.tensorProductMap (flat_aeval_coord c₁) (flat_aeval_coord c₂)))
      (.of_bijective eA.bijective)

end LanglandsSatake

end
