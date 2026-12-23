import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerFrame.Coordinates
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Slice
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# Smooth maps as composites of projections and étale maps, with coordinates

Coordinates of an algebra `A` extend to `A[X]` by the variable, and along étale maps. Near each
prime, a smooth algebra over `A` is reached from `A` by steps of these two kinds, so a property of
algebras with coordinates that passes to both holds near each prime of a smooth algebra.

## Main definitions and results

* `DerivedGeometry.CoordinateSystem.adjoinVariable`: the coordinates of `A[X]`.
* `DerivedGeometry.CoordinateSystem.exists_pushout_adjoinVariable`: those of a pushout of
  `A → A[X]`, with its basis of powers.
* `DerivedGeometry.CoordinateSystem.smooth_induction`: the induction principle.
-/

noncomputable section

open KaehlerDifferential TensorProduct Polynomial

universe u

namespace DerivedGeometry.CoordinateSystem

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {ι : Type*}
  (c : CoordinateSystem k A ι)

theorem injective_mapBaseChange_polynomial :
    Function.Injective (mapBaseChange k A A[X]) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A A[X] x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

theorem map_comp_lsmul_polynomial :
    KaehlerDifferential.map k A A[X] A[X] ∘ₗ
      (LinearMap.toSpanSingleton A[X] Ω[A[X]⁄k] (D k A[X] X) ∘ₗ
        (polynomialEquiv A).toLinearMap) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul,
    map_D, LinearMap.id_apply]
  exact (polynomialEquiv A).symm_apply_apply x

/-- The coordinates of `A[X]`: those of `A` and the variable. -/
def adjoinVariable : CoordinateSystem k A[X] (ι ⊕ Unit) where
  coord := Sum.elim (fun i => C (c.coord i)) fun _ => X
  basis :=
    ((c.basis.baseChange A[X]).prod ((Module.Basis.singleton Unit A[X]).map
      (polynomialEquiv A).symm)).map
        ((exact_mapBaseChange_map k A A[X]).splitSurjectiveEquiv injective_mapBaseChange_polynomial
          ⟨_, map_comp_lsmul_polynomial⟩).1.symm
  basis_apply i := by
    rw [Module.Basis.map_apply]
    rcases i with i | i
    · rw [Module.Basis.prod_apply, Sum.elim_inl]
      change (mapBaseChange k A A[X] ∘ₗ LinearMap.fst A[X] (A[X] ⊗[A] Ω[A⁄k]) Ω[A[X]⁄A] +
        (LinearMap.toSpanSingleton A[X] Ω[A[X]⁄k] (D k A[X] X) ∘ₗ
          (polynomialEquiv A).toLinearMap) ∘ₗ LinearMap.snd A[X] (A[X] ⊗[A] Ω[A⁄k]) Ω[A[X]⁄A])
        (c.basis.baseChange A[X] i, 0) = _
      simp [c.basis_apply, Polynomial.algebraMap_eq]
    · rw [Module.Basis.prod_apply, Sum.elim_inr]
      change (mapBaseChange k A A[X] ∘ₗ LinearMap.fst A[X] (A[X] ⊗[A] Ω[A⁄k]) Ω[A[X]⁄A] +
        (LinearMap.toSpanSingleton A[X] Ω[A[X]⁄k] (D k A[X] X) ∘ₗ
          (polynomialEquiv A).toLinearMap) ∘ₗ LinearMap.snd A[X] (A[X] ⊗[A] Ω[A⁄k]) Ω[A[X]⁄A])
        (0, (polynomialEquiv A).symm (Module.Basis.singleton Unit A[X] i)) = _
      simp

@[simp]
theorem adjoinVariable_coord_inl (i : ι) :
    c.adjoinVariable.coord (.inl i) = algebraMap A A[X] (c.coord i) :=
  rfl

@[simp]
theorem adjoinVariable_coord_inr : c.adjoinVariable.coord (.inr ()) = X :=
  rfl

/-- The powers of the variable are a basis of `A[X]`. -/
theorem basisMonomials_eq_pow (i : ℕ) :
    Polynomial.basisMonomials A i = c.adjoinVariable.coord (.inr ()) ^ i := by
  rw [Polynomial.coe_basisMonomials, adjoinVariable_coord_inr, X_pow_eq_monomial]

/-- Along a pushout `B → B'` of `A → A[X]` the coordinates of `B` and the variable are coordinates,
and the powers of the variable a basis. -/
theorem exists_pushout_adjoinVariable {A B B' : Type*} [CommRing A] [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] [Algebra A B] [Algebra A[X] B'] [Algebra B B']
    [IsScalarTower k B B'] [Algebra A B'] [IsScalarTower A A[X] B'] [IsScalarTower A B B']
    [Algebra.IsPushout A A[X] B B'] (cB : CoordinateSystem k B ι) :
    ∃ (cB' : CoordinateSystem k B' (ι ⊕ Unit)) (bB : Module.Basis ℕ B B'),
      (∀ i, cB'.coord (.inl i) = algebraMap B B' (cB.coord i)) ∧
        cB'.coord (.inr ()) = algebraMap A[X] B' X ∧
          ∀ i, bB i = algebraMap A[X] B' (X ^ i) := by
  have : Algebra.IsPushout A B A[X] B' := Algebra.IsPushout.symm inferInstance
  let e : B[X] ≃ₐ[B] B' := (polyEquivTensor' A B).trans (Algebra.IsPushout.equiv A B A[X] B')
  let _ := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k B[X] B' := IsScalarTower.of_algebraMap_eq fun r =>
    ((e.restrictScalars k).commutes r).symm
  have : Algebra.Etale B[X] B' :=
    RingHom.etale_algebraMap.1 (RingHom.Etale.of_bijective e.bijective)
  have hX : e X = algebraMap A[X] B' X := by
    simp [e, Algebra.IsPushout.equiv_tmul]
  refine ⟨cB.adjoinVariable.ofFormallyEtale B', (Polynomial.basisMonomials B).map e.toLinearEquiv,
    fun i => ?_, hX, fun i => ?_⟩
  · exact (congrArg e (cB.adjoinVariable_coord_inl i)).trans (e.commutes (cB.coord i))
  · rw [Module.Basis.map_apply, cB.basisMonomials_eq_pow, adjoinVariable_coord_inr,
      AlgEquiv.toLinearEquiv_apply, map_pow, map_pow, hX]

end DerivedGeometry.CoordinateSystem

namespace DerivedGeometry.CoordinateSystem

/-- **Induction along a smooth map.** A property of algebras over `A` with coordinates that holds
of `A` and passes to `A'[X]` and along étale maps holds of a basic open near each prime of a
smooth algebra over `A`. -/
theorem smooth_induction {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {m : ℕ}
    (c : CoordinateSystem k A (Fin m))
    (P : ∀ (A' : Type u) [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A'],
      {n : ℕ} → CoordinateSystem k A' (Fin n) → Prop)
    (h₀ : P A c)
    (hpoly : ∀ (A' : Type u) [CommRing A'] [Algebra k A'] [Algebra A A'] [IsScalarTower k A A']
      {n : ℕ} (c' : CoordinateSystem k A' (Fin n)), P A' c' →
      P A'[X] (c'.adjoinVariable.reindex
        ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)))
    (hetale : ∀ (A' A'' : Type u) [CommRing A'] [Algebra k A'] [Algebra A A']
      [IsScalarTower k A A'] [CommRing A''] [Algebra k A''] [Algebra A A'']
      [IsScalarTower k A A''] [Algebra A' A''] [IsScalarTower k A' A''] [IsScalarTower A A' A'']
      [Algebra.Etale A' A''] {n : ℕ} (c' : CoordinateSystem k A' (Fin n)),
      P A' c' → P A'' (c'.ofFormallyEtale A''))
    (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.Smooth A B] (p : Ideal B) [p.IsPrime] :
    ∃ f ∉ p, ∃ (n : ℕ) (c' : CoordinateSystem k (Localization.Away f) (Fin n)),
      P (Localization.Away f) c' := by
  have hmv : ∀ d : ℕ, ∃ (n : ℕ) (c' : CoordinateSystem k (MvPolynomial (Fin d) A) (Fin n)),
      P (MvPolynomial (Fin d) A) c' := by
    intro d
    induction d with
    | zero =>
      have : Algebra.Etale A (MvPolynomial (Fin 0) A) :=
        Algebra.Etale.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm
      exact ⟨_, _, hetale A (MvPolynomial (Fin 0) A) c h₀⟩
    | succ d ih =>
      obtain ⟨n, c', hc'⟩ := ih
      let e := (MvPolynomial.finSuccEquiv A d).symm
      let _ := e.toAlgHom.toRingHom.toAlgebra
      have : IsScalarTower A (MvPolynomial (Fin d) A)[X] (MvPolynomial (Fin (d + 1)) A) :=
        IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
      have : IsScalarTower k (MvPolynomial (Fin d) A)[X] (MvPolynomial (Fin (d + 1)) A) :=
        IsScalarTower.of_algebraMap_eq fun a => by
          rw [IsScalarTower.algebraMap_apply k A (MvPolynomial (Fin (d + 1)) A),
            IsScalarTower.algebraMap_apply k A (MvPolynomial (Fin d) A)[X]]
          exact (e.commutes _).symm
      have : Algebra.Etale (MvPolynomial (Fin d) A)[X] (MvPolynomial (Fin (d + 1)) A) :=
        RingHom.etale_algebraMap.1 (RingHom.Etale.of_bijective e.bijective)
      exact ⟨_, _, hetale (MvPolynomial (Fin d) A)[X] (MvPolynomial (Fin (d + 1)) A) _
        (hpoly _ c' hc')⟩
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth A p
  obtain ⟨d, g, hg, hget⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (f := algebraMap A (Localization.Away f)) (RingHom.isStandardSmooth_algebraMap.2 hstd)
  obtain ⟨n, c', hc'⟩ := hmv d
  let _ := g.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) (Localization.Away f) :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun hg a).symm
  have : IsScalarTower k (MvPolynomial (Fin d) A) (Localization.Away f) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply k A (Localization.Away f),
        IsScalarTower.algebraMap_apply k A (MvPolynomial (Fin d) A)]
      exact (RingHom.congr_fun hg _).symm
  have : Algebra.Etale (MvPolynomial (Fin d) A) (Localization.Away f) := hget
  exact ⟨f, hf, n, _, hetale (MvPolynomial (Fin d) A) (Localization.Away f) c' hc'⟩

end DerivedGeometry.CoordinateSystem

end
