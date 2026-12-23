/-
Quantized universal enveloping algebras by coefficients are topological Hopf algebras.
-/
import Canon.Lemmas.SharedLemmasB.TwinsTopologicallyFree
import Canon.Lemmas.Hadic.Coordinates.Hopf
import Canon.Lemmas.Hadic.QUEAlgebra
import Canon.Lemmas.Hadic.QUECoefficients.Algebra
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.QUEModel
import Canon.Lemmas.StandardForms.LieQuantization.Limit

/-!
# Quantized universal enveloping algebras from their coefficients

Let the coefficients of the structure maps of a topological Hopf algebra `A` over `k⟦X⟧`, `h = X`,
form a `QUEAlgebra`.  The laws of the latter are the axioms for `A`, and its terms of index `0` are
the structure maps of the reduction of `A` modulo `h`.

* `QUEAlgebra.IsCoefficients.isAntipode`: the axioms of a topological Hopf algebra.
* `QUEAlgebra.IsCoefficients.reduction`: the reduction modulo `h`, with values in `U(g)`.
* `QUEAlgebra.IsCoefficients.isQUEAlgebra`: over a field, `A` is a quantized universal enveloping
  algebra.
* `QUEAlgebra.exists_isQUEAlgebra`: every `QUEAlgebra` over a field comes from such an algebra.
-/

open PowerSeries FormalHom FormalHom.Series Hadic
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)

universe u v

/-- The constant term of the value of a series of linear maps. -/
theorem FormalHom.Series.coeff_zero_ofHom {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (a : ℕ → V →ₗ[k] W) (x : Series V) :
    (ofHom a x).coeff 0 = a 0 (x.coeff 0) := by
  rw [coeff_ofHom, applySeries_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

namespace QUEAlgebra

/-- The antipode of a QUE algebra is bijective. -/
theorem bijective_ofHom_antipode {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
    (Q : QUEAlgebra k g) : Function.Bijective (ofHom Q.antipode) := by
  obtain ⟨f, h₁, h₂⟩ := exists_inverse_of_bijective Q.antipode (by
    rw [StandardForms.LieQuantization.antipode_zero]
    exact FurtherTheorems.EtingofKazhdan.antipode_involutive.bijective)
  have h₁ := congrArg ofHom h₁
  have h₂ := congrArg ofHom h₂
  rw [Series.ofHom_comp, Series.ofHom_const_id] at h₁ h₂
  exact Function.bijective_iff_has_inverse.2
    ⟨ofHom f, LinearMap.congr_fun h₁, LinearMap.congr_fun h₂⟩

namespace IsCoefficients

section Ring

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {A : Type*} [Ring A]
  [Algebra k⟦X⟧ A] {Q : QUEAlgebra k g} {e : Coordinates k (UniversalEnvelopingAlgebra k g) A}
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- The structure maps of the algebra satisfy the axioms of a topological Hopf algebra. -/
theorem isAntipode [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (h : Q.IsCoefficients e Δ ε S) :
    IsAntipode k Δ ε S where
  isBialgebra := ⟨(isCoassociative_iff h.comul).2 Q.coassoc,
    (counit_comul_iff h.comul h.counit).2 Q.counit_comul,
    (comul_counit_iff h.comul h.counit).2 Q.comul_counit⟩
  mul_comul x :=
    ⟨(mul_comul_iff h.mul h.unit h.comul h.counit h.antipode (id_apply_coordinates e)).2
        Q.antipode_left x,
      (mul_comul_iff h.mul h.unit h.comul h.counit (id_apply_coordinates e) h.antipode).2
        Q.antipode_right x⟩
  bijective := by
    have h₁ : ⇑S = e ∘ ofHom Q.antipode ∘ e.symm := funext fun a => by
      rw [Function.comp_apply, Function.comp_apply, ← h.antipode, e.apply_symm_apply]
    rw [h₁]
    exact e.bijective.comp (Q.bijective_ofHom_antipode.comp e.symm.bijective)

/-- The constant term of the unit. -/
theorem coeff_zero_symm_one (h : Q.IsCoefficients e Δ ε S) : (e.symm 1).coeff 0 = 1 := by
  rw [h.unit, LinearEquiv.symm_apply_apply, coeff_zero_ofHom, Q.unit_zero, coeff_mk,
    Pi.single_eq_same]
  exact map_one (algebraMap k (UniversalEnvelopingAlgebra k g))

/-- The reduction modulo `h` of the algebra, with values in `U(g)`. -/
noncomputable def reduction (h : Q.IsCoefficients e Δ ε S) :
    A →+* UniversalEnvelopingAlgebra k g where
  toFun a := (e.symm a).coeff 0
  map_one' := h.coeff_zero_symm_one
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    rw [h.mul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, coeff_zero_ofHom, Q.mul_zero, coeff_tmul]
    simp
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl

/-- The reduction modulo `h` is the constant term. -/
theorem reduction_apply (h : Q.IsCoefficients e Δ ε S)
    (x : Series (UniversalEnvelopingAlgebra k g)) : h.reduction (e x) = x.coeff 0 :=
  congrArg (fun x : Series _ => x.coeff 0) (e.symm_apply_apply x)

/-- The reduction modulo `h` of the coproduct, the counit and the antipode on elements of `g`. -/
theorem exists_eq_add_X_smul (h : Q.IsCoefficients e Δ ε S) {x : g} {a : A}
    (ha : h.reduction a = UniversalEnvelopingAlgebra.ι k x) :
    (∃ c : completedTensor k A A, Δ a = Hadic.tmul k a 1 + Hadic.tmul k 1 a + (X : k⟦X⟧) • c) ∧
      (∃ r : k⟦X⟧, ε a = X * r) ∧ ∃ b : A, S a = -a + (X : k⟦X⟧) • b := by
  obtain ⟨x', rfl⟩ := e.surjective a
  rw [h.reduction_apply] at ha
  refine ⟨?_, ?_, ?_⟩
  · have h₁ := (exists_eq_add_X_smul_iff (tensorEquiv e e) (ofHom Q.comul x')
      (FormalHom.Series.tmul k x' (e.symm 1) + FormalHom.Series.tmul k (e.symm 1) x')).2 (by
        rw [coeff_zero_ofHom, ha, Q.comul_zero, coeff_add, Pi.add_apply, coeff_tmul, coeff_tmul]
        simp [h.coeff_zero_symm_one, ha, UniversalEnvelopingAlgebra.primitiveLieHom])
    rwa [map_add, tensorEquiv_tmul, tensorEquiv_tmul, LinearEquiv.apply_symm_apply, ← h.comul]
      at h₁
  · rw [h.counit]
    refine X_dvd_iff.2 ?_
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_scalarCoordinates, coeff_zero_ofHom, ha,
      Q.counit_zero]
    simp
  · have h₁ := (exists_eq_add_X_smul_iff e (ofHom Q.antipode x') (-x')).2 (by
      rw [coeff_zero_ofHom, ha, StandardForms.LieQuantization.antipode_zero, coeff_neg,
        Pi.neg_apply, ha]
      change UniversalEnvelopingAlgebra.antipode k g _ = _
      simp [UniversalEnvelopingAlgebra.antipode, UniversalEnvelopingAlgebra.antipodeLieHom])
    rwa [map_neg, ← h.antipode] at h₁

end Ring

section Field

variable {k : Type*} [Field k] {g A : Type u} [LieRing g] [LieAlgebra k g] [Ring A]
  [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Q : QUEAlgebra k g}
  {e : Coordinates k (UniversalEnvelopingAlgebra k g) A} {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- **QUE algebras from their coefficients.**  An algebra with a coproduct, a counit and an antipode
whose coefficients form a `QUEAlgebra` is a quantized universal enveloping algebra. -/
theorem isQUEAlgebra (h : Q.IsCoefficients e Δ ε S) : IsQUEAlgebra k Δ ε S where
  isAntipode := h.isAntipode
  exists_classicalLimit := by
    refine ⟨g, inferInstance, inferInstance, h.reduction, fun c => ?_, fun v => ?_, ?_,
      fun x a ha => h.exists_eq_add_X_smul ha⟩
    · refine e.surjective.forall.2 fun x => ?_
      rw [← map_smul, h.reduction_apply, h.reduction_apply, coeff_C_smul]
      rfl
    · exact ⟨e (Series.mk (Pi.single 0 v)), by rw [h.reduction_apply]; simp⟩
    · refine e.surjective.forall.2 fun x => ?_
      rw [h.reduction_apply]
      have h₁ := exists_eq_add_X_smul_iff e x 0
      simp only [map_zero, zero_add] at h₁
      exact h₁.symm
  isTopologicallyFree := (SharedLemmasB.TopologicallyFree.isTopologicalBasis_map
    (SharedLemmasB.TopologicallyFree.isTopologicalBasis_const
      (Module.Basis.ofVectorSpace k (UniversalEnvelopingAlgebra k g))) e).isTopologicallyFree

end Field

end IsCoefficients

instance {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] (Q : QUEAlgebra k g) :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) Q.Total :=
  inferInstanceAs (IsAdicComplete _ (Series (UniversalEnvelopingAlgebra k g)))

/-- Every `QUEAlgebra` over a field consists of the coefficients of the structure maps of a
quantized universal enveloping algebra. -/
theorem exists_isQUEAlgebra {k : Type u} [Field k] {g : Type (max u v)} [LieRing g]
    [LieAlgebra k g] (Q : QUEAlgebra k g) :
    ∃ Δ ε S, Q.IsCoefficients (Total.coordinates Q) Δ ε S ∧ IsQUEAlgebra k Δ ε S := by
  obtain ⟨Δ, ε, S, h⟩ := Q.exists_isCoefficients
  exact ⟨Δ, ε, S, h, h.isQUEAlgebra⟩

end QUEAlgebra
