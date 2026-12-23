import Canon.Lemmas.FurtherTheory.Cluster.MiddleLattices
import Canon.Lemmas.FurtherTheory.MiddleProduct.Existence
import Canon.Lemmas.FurtherTheorems.ThetaBases.BilinearAlgebra
import Canon.FurtherTheorems.ThetaBases.MiddleAlgebra

/-!
# The middle cluster algebra of `A_prin`

A commutative algebra with a basis is the middle cluster algebra of `A_prin` exactly when the basis
is labelled by `Θ` and its structure constants are those of theta functions. The algebra exists for
every seed, and it is unique.

## Main results

* `FurtherTheorems.ThetaBases.isMiddleAlgebraPrin_iff`
* `FurtherTheorems.ThetaBases.exists_isMiddleAlgebraPrin`
* `FurtherTheorems.ThetaBases.IsMiddleAlgebraPrin.existsUnique_algEquiv`
-/

noncomputable section

open Cluster ScatteringDiagram FurtherTheory.MiddleProduct

namespace FurtherTheorems.ThetaBases

universe u v

section Coordinates

variable {k M M' Θ : Type*} [Field k] [CommRing M] [Algebra k M] [CommRing M'] [Algebra k M']

/-- The product in the coordinates of a basis, on two basis vectors. -/
theorem coordinateProduct_single_one (ϑ : Module.Basis Θ k M) (p q : Θ) :
    coordinateProduct ϑ (Finsupp.single p 1) (Finsupp.single q 1) = ϑ.repr (ϑ p * ϑ q) := by
  simp [coordinateProduct]

/-- A bilinear product with the structure constants of a basis is the product of the algebra in its
coordinates. -/
theorem coordinateProduct_eq_of_repr_mul {ϑ : Module.Basis Θ k M}
    {mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)}
    (h : ∀ p q r, ϑ.repr (ϑ p * ϑ q) r = mul (Finsupp.single p 1) (Finsupp.single q 1) r) :
    coordinateProduct ϑ = mul := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.lhom_ext' fun q =>
    LinearMap.ext_ring (Finsupp.ext fun r => ?_))
  simpa [← coordinateProduct_single_one] using h p q r

/-- If two algebras have bases with the same structure constants, then exactly one isomorphism of
algebras carries one basis to the other. -/
theorem existsUnique_algEquiv_of_repr_mul {ϑ : Module.Basis Θ k M} {ϑ' : Module.Basis Θ k M'}
    (h : ∀ p q r, ϑ.repr (ϑ p * ϑ q) r = ϑ'.repr (ϑ' p * ϑ' q) r) :
    ∃! e : M ≃ₐ[k] M', ∀ p, e (ϑ p) = ϑ' p := by
  let e : M ≃ₗ[k] M' := ϑ.equiv ϑ' (Equiv.refl Θ)
  have he (p : Θ) : e (ϑ p) = ϑ' p := ϑ.equiv_apply p ϑ' (Equiv.refl Θ)
  have hmul (x y : M) : e (x * y) = e x * e y := by
    have h2 : (LinearMap.mul k M).compr₂ e.toLinearMap =
        (LinearMap.mul k M').compl₁₂ e.toLinearMap e.toLinearMap :=
      ϑ.ext fun p => ϑ.ext fun q => ϑ'.repr.injective (Finsupp.ext fun r => by
        have h3 : ϑ'.repr (e (ϑ p * ϑ q)) = ϑ.repr (ϑ p * ϑ q) := by
          simp [e, Module.Basis.equiv]
        simpa [he, h3] using h p q r)
    exact LinearMap.congr_fun (LinearMap.congr_fun h2 x) y
  have hone : e 1 = 1 := by
    obtain ⟨x, hx⟩ := e.surjective 1
    have h1 := hmul 1 x
    rwa [one_mul, hx, mul_one, eq_comm] at h1
  refine ⟨AlgEquiv.ofLinearEquiv e hone hmul, he, fun f hf => ?_⟩
  exact AlgEquiv.toLinearEquiv_injective (ϑ.ext' fun p => (hf p).trans (he p).symm)

end Coordinates

section Prin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {d : ι → ℕ+}
  {𝔇 𝔇' : ScatteringDiagram (principalCoefficientMatrix B d) k}
  {h : 𝔇.IsClusterDiagram (Sum.elim d d)} {h' : 𝔇'.IsClusterDiagram (Sum.elim d d)}
  {M M' : Type*} [CommRing M] [Algebra k M] [CommRing M'] [Algebra k M']

/-- **The middle cluster algebra of `A_prin`.** An algebra with the basis `ϑ` is this algebra
exactly when the basis is labelled by the set `Θ` of `A_prin` and the coefficient of `ϑ_r` in the
product of `ϑ_p` and `ϑ_q` is the structure constant of theta functions at `p`, `q`, `r`. -/
theorem isMiddleAlgebraPrin_iff {Θ : Set (ι ⊕ ι → ℤ)} {ϑ : Module.Basis Θ k M} :
    IsMiddleAlgebraPrin 𝔇 h ϑ ↔ Θ = {p | dualBasisPoint (Sum.elim d d) p ∈ 𝔇.thetaIndexSet h} ∧
      ∀ p q r : Θ, 𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p)
        (dualBasisPoint (Sum.elim d d) q) (dualBasisPoint (Sum.elim d d) r)
        (ϑ.repr (ϑ p * ϑ q) r) := by
  refine and_congr_right fun hΘ => ⟨fun H p q r => ?_, fun H => ?_⟩
  · rw [← coordinateProduct_single_one]
    exact H.2.2 p q r
  · obtain ⟨-, mul, hmul, -⟩ := exists_isMiddleProductPrin h hΘ
    have e : coordinateProduct ϑ = mul := coordinateProduct_eq_of_repr_mul fun p q r =>
      (H p q r).unique (hmul.2.2 p q r)
    exact e ▸ hmul

/-- Every seed has a middle cluster algebra of `A_prin`. -/
theorem exists_isMiddleAlgebraPrin {ι : Type v} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
    {B : Matrix ι ex ℤ} {k : Type u} [Field k] [CharZero k] {d : ι → ℕ+}
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) :
    ∃ (M : Type (max u v)) (_ : CommRing M) (_ : Algebra k M) (Θ : Set (ι ⊕ ι → ℤ))
      (ϑ : Module.Basis Θ k M), IsMiddleAlgebraPrin 𝔇 h ϑ := by
  obtain ⟨h₀, mul, hmul, hassoc, hcomm, hone⟩ := exists_isMiddleProductPrin h rfl
  obtain ⟨M, _, _, ϑ, -, hϑ⟩ := exists_algebra_basis mul _ hassoc hcomm hone
  have e : coordinateProduct ϑ = mul := LinearMap.ext₂ hϑ
  exact ⟨M, inferInstance, inferInstance, _, ϑ, rfl, e ▸ hmul⟩

/-- The middle cluster algebra of `A_prin` is unique: exactly one isomorphism of algebras between
two of them preserves the theta functions, also when two diagrams represent the cluster diagram. -/
theorem IsMiddleAlgebraPrin.existsUnique_algEquiv {Θ : Set (ι ⊕ ι → ℤ)} {ϑ : Module.Basis Θ k M}
    {ϑ' : Module.Basis Θ k M'} (hϑ : IsMiddleAlgebraPrin 𝔇 h ϑ)
    (hϑ' : IsMiddleAlgebraPrin 𝔇' h' ϑ') : ∃! e : M ≃ₐ[k] M', ∀ p, e (ϑ p) = ϑ' p :=
  existsUnique_algEquiv_of_repr_mul fun p q r =>
    ((hasStructureConstant_iff_of_isClusterDiagram h h' (wallExponent_principal_injective B d)
      (isMultiplierExponent_dualBasisPoint _ _) (isMultiplierExponent_dualBasisPoint _ _)).1
      ((isMiddleAlgebraPrin_iff.1 hϑ).2 p q r)).unique ((isMiddleAlgebraPrin_iff.1 hϑ').2 p q r)

end Prin

end FurtherTheorems.ThetaBases

end
