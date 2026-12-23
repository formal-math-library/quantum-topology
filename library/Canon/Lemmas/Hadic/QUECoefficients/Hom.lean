/-
The morphisms of quantized universal enveloping algebras and their coefficients.
-/
import Canon.Algebra.Lie.Bialgebra.Quantization.Hom
import Canon.Lemmas.Hadic.QUECoefficients

/-!
# Morphisms of quantized universal enveloping algebras and their coefficients

Let the coefficients of two topological Hopf algebras over `k⟦X⟧` be two `QUEAlgebra`s.  The
morphisms of these are the homomorphisms of topological bialgebras.

* `QUEAlgebra.IsCoefficients.isHom_iff`: a series of linear maps is a morphism if and only if it
  consists of the coefficients of a homomorphism of algebras that respects the coproducts and the
  counits.
-/

open PowerSeries FormalHom FormalHom.Series Hadic
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor)

namespace QUEAlgebra.IsCoefficients

variable {k : Type*} [CommRing k] {g g' : Type*} [LieRing g] [LieAlgebra k g] [LieRing g']
  [LieAlgebra k g'] {Q : QUEAlgebra k g} {Q' : QUEAlgebra k g'} {A A' : Type*} [Ring A]
  [Algebra k⟦X⟧ A] [Ring A'] [Algebra k⟦X⟧ A']
  {e : Coordinates k (UniversalEnvelopingAlgebra k g) A}
  {e' : Coordinates k (UniversalEnvelopingAlgebra k g') A'}
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
  {Δ' : A' →ₐ[k⟦X⟧] completedTensor k A' A'} {ε' : A' →ₐ[k⟦X⟧] k⟦X⟧} {S' : A' →ₗ[k⟦X⟧] A'}
  {F : ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g'}

/-- The coefficients of a homomorphism of algebras respect the multiplications and the units, and
every series of linear maps that does so comes from a homomorphism of algebras. -/
theorem exists_algHom_iff (hQ : Q.IsCoefficients e Δ ε S) (hQ' : Q'.IsCoefficients e' Δ' ε' S') :
    (∃ φ : A →ₐ[k⟦X⟧] A', ∀ x, φ (e x) = e' (ofHom F x)) ↔
      seriesComp F Q.mul = seriesComp Q'.mul (seriesTensor F F) ∧
        seriesComp F Q.unit = Q'.unit := by
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨ofHom_injective (linearMap_ext_tensor fun x y => e'.injective ?_),
      eq_iff_ofHom_oneSeries.2 (e'.injective ?_)⟩
    · rw [ofHom_seriesComp, ofHom_seriesComp, ofHom_seriesTensor_tmul, ← hφ, ← hQ.mul, map_mul,
        hφ, hφ, hQ'.mul]
    · rw [ofHom_seriesComp, ← hφ, ← hQ.unit, map_one, hQ'.unit]
  · rintro ⟨h₁, h₂⟩
    refine ⟨AlgHom.ofLinearMap (e'.toLinearMap ∘ₗ ofHom F ∘ₗ e.symm.toLinearMap) ?_ fun a b => ?_,
      fun x => congrArg (fun x => e' (ofHom F x)) (e.symm_apply_apply x)⟩
    · change e' (ofHom F (e.symm 1)) = 1
      rw [hQ.unit, LinearEquiv.symm_apply_apply, ← ofHom_seriesComp, h₂, hQ'.unit]
    · obtain ⟨x, rfl⟩ := e.surjective a
      obtain ⟨y, rfl⟩ := e.surjective b
      change e' (ofHom F (e.symm (e x * e y))) =
        e' (ofHom F (e.symm (e x))) * e' (ofHom F (e.symm (e y)))
      rw [hQ.mul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, ← ofHom_seriesComp, h₁, ofHom_seriesComp,
        ofHom_seriesTensor_tmul, hQ'.mul]

/-- The morphisms of QUE algebras given by coefficients are the homomorphisms of topological
bialgebras. -/
theorem isHom_iff (hQ : Q.IsCoefficients e Δ ε S) (hQ' : Q'.IsCoefficients e' Δ' ε' S') :
    Q.IsHom Q' F ↔ ∃ φ : A →ₐ[k⟦X⟧] A', (∀ x, φ (e x) = e' (ofHom F x)) ∧
      (∀ a, completedTensorMap k φ φ (Δ a) = Δ' (φ a)) ∧ ∀ a, ε' (φ a) = ε a := by
  have h₁ {φ : A →ₐ[k⟦X⟧] A'} (hφ : ∀ x, φ (e x) = e' (ofHom F x)) :
      (∀ a, completedTensorMap k φ φ (Δ a) = Δ' (φ a)) ↔
        seriesComp (seriesTensor F F) Q.comul = seriesComp Q'.comul F := by
    have h (x : Series (UniversalEnvelopingAlgebra k g)) :
        completedTensorMap k φ φ (Δ (e x)) = Δ' (φ (e x)) ↔
          ofHom (seriesComp (seriesTensor F F) Q.comul) x = ofHom (seriesComp Q'.comul F) x := by
      rw [hφ, hQ.comul, hQ'.comul, completedTensorMap_tensorEquiv e e e' e' hφ hφ,
        ofHom_seriesComp, ofHom_seriesComp, (tensorEquiv e' e').injective.eq_iff]
    exact ⟨fun H => eq_of_forall_ofHom fun x => (h x).1 (H (e x)),
      fun H => e.surjective.forall.2 fun x => (h x).2 (by rw [H])⟩
  have h₂ {φ : A →ₐ[k⟦X⟧] A'} (hφ : ∀ x, φ (e x) = e' (ofHom F x)) :
      (∀ a, ε' (φ a) = ε a) ↔ seriesComp Q'.counit F = Q.counit := by
    have h (x : Series (UniversalEnvelopingAlgebra k g)) :
        ε' (φ (e x)) = ε (e x) ↔ ofHom (seriesComp Q'.counit F) x = ofHom Q.counit x := by
      rw [hφ, hQ.counit, hQ'.counit, ofHom_seriesComp, (scalarCoordinates k).injective.eq_iff]
    exact ⟨fun H => eq_of_forall_ofHom fun x => (h x).1 (H (e x)),
      fun H => e.surjective.forall.2 fun x => (h x).2 (by rw [H])⟩
  constructor
  · intro H
    obtain ⟨φ, hφ⟩ := (exists_algHom_iff hQ hQ').2 ⟨H.map_mul, H.map_unit⟩
    exact ⟨φ, hφ, (h₁ hφ).2 H.map_comul, (h₂ hφ).2 H.map_counit⟩
  · rintro ⟨φ, hφ, H₁, H₂⟩
    obtain ⟨H₃, H₄⟩ := (exists_algHom_iff hQ hQ').1 ⟨φ, hφ⟩
    exact ⟨H₃, H₄, (h₁ hφ).1 H₁, (h₂ hφ).1 H₂⟩

end QUEAlgebra.IsCoefficients
