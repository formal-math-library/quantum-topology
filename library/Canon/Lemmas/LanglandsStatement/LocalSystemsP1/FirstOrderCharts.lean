/-
First-order classes on the two charts and on the overlap.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartPrimitives
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderReduction

/-!
# Classes of first-order deformations on the charts of the projective line

Let `f : R' → R` be a square-zero surjection of algebras and `G = Spec H` smooth, in
characteristic zero. A torsor with connection over `R'` whose reduction has a horizontal
trivialisation `φ₀` has, on an affine line, a horizontal trivialisation lifting `φ₀`, and on the
punctured line one lifting `φ₀` with form `a dt/t` for exactly one vector `a`, which reduces to
zero; every such `a` occurs. So the classes are zero on the charts and the vectors in the kernel on
the overlap, where they are met by the universal connection.

## Main results

* `LanglandsStatement.ProjectiveLine.exists_lift_isConnectionForm_zero`
* `LanglandsStatement.ProjectiveLine.existsUnique_lift_isConnectionForm_pureForm`
-/

noncomputable section

open TensorProduct HopfAlgebra HopfAlgebra.AffineTorsor WithConv DerivedGeometry
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open scoped LaurentPolynomial Polynomial

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- Two lifts of a trivialisation differ by a point over the unit, and translating by such a
point keeps being a lift. -/
theorem exists_translateLeft_of_lift {C C₀ : Type u} [CommRing C] [Algebra k C] [CommRing C₀]
    [Algebra k C₀] {q : C →ₐ[k] C₀} {T : AffineTorsor k H C} {T₀ : AffineTorsor k H C₀}
    (r : Hom q T T₀) {φ₀ : Hom (Algebra.ofId k C₀) (unit k H) T₀}
    {φ : Hom (Algebra.ofId k C) (unit k H) T} (hφ : r.mapTrivialisation φ = φ₀)
    (ψ : Hom (Algebra.ofId k C) (unit k H) T) :
    r.mapTrivialisation ψ = φ₀ ↔
      ∃ g : Points k H C, pointsMap k H q g = 1 ∧ translateLeft g φ = ψ := by
  constructor
  · intro hψ
    obtain ⟨g, hg, -⟩ := existsUnique_translateLeft_eq φ ψ
    refine ⟨g, (existsUnique_translateLeft_eq φ₀ φ₀).unique ?_ (translateLeft_one φ₀), hg⟩
    rw [← hg, Hom.mapTrivialisation_translateLeft, hφ] at hψ
    exact hψ
  · rintro ⟨g, hg, rfl⟩
    rw [Hom.mapTrivialisation_translateLeft, hg, translateLeft_one, hφ]

variable [CharZero k] [Algebra.Smooth k H] {f : R' →ₐ[k] R}

/-- **On an affine line there are no classes.** A connection with trivial reduction has a
horizontal trivialisation lifting that of the reduction. -/
theorem exists_lift_isConnectionForm_zero (hsurj : Function.Surjective f)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) (P : ChartConnection H R' (taut k))
    {T₀ : AffineTorsor k H (R ⊗[k] (taut k).alg)}
    (r : Hom (chartReduction (taut k).alg f) P.torsor T₀) {δ₀ : Derivation k T₀.A T₀.A}
    (hr : ∀ x, r.toAlgHom (P.deriv x) = δ₀ (r.toAlgHom x))
    {φ₀ : Hom (Algebra.ofId k (R ⊗[k] (taut k).alg)) (unit k H) T₀}
    (hφ₀ : IsConnectionForm δ₀.toLinearMap φ₀ 0) :
    ∃ φ : Hom (Algebra.ofId k (R' ⊗[k] (taut k).alg)) (unit k H) P.torsor,
      r.mapTrivialisation φ = φ₀ ∧ IsConnectionForm P.deriv.toLinearMap φ 0 := by
  obtain ⟨D, hD⟩ := (isChartPoint_taut : IsChartPoint (finitePoints k) (taut k)).exists_derivation
  obtain ⟨Pr, c₀, h⟩ : ∃ (P : (taut k).alg →ₗ[k] (taut k).alg) (c₀ : (taut k).alg →ₗ[k] k),
      IsPrimitive D 0 P 0 c₀ := exists_isPrimitive_polynomial (D : Derivation k k[X] k[X]) hD
  obtain ⟨φ, ξ, hrφ, hξ, hξ₀⟩ := exists_isConnectionForm_of_reduction (A := (taut k).alg)
    hsurj hf r P.equivariant hr hφ₀
  obtain ⟨g, hg, hφ⟩ := exists_translateLeft_isConnectionForm_pureForm (A := (taut k).alg) h hf
    (P.deriv_algebraMap isChartPoint_taut hD) hξ hξ₀
  refine ⟨translateLeft g φ,
    (exists_translateLeft_of_lift r (Hom.ext hrφ) _).2 ⟨g, hg, rfl⟩, ?_⟩
  exact Eq.mp (congrArg (IsConnectionForm P.deriv.toLinearMap (translateLeft g φ))
    (WithConv.ofConv_injective (LinearMap.ext fun _ ↦ TensorProduct.tmul_zero _ _))) hφ

/-- **On the overlap the classes are the vectors in the kernel.** A connection with trivial
reduction is `d + a dt/t` in a trivialisation lifting that of the reduction for exactly one
vector `a`, and `a` reduces to zero. -/
theorem existsUnique_lift_isConnectionForm_pureForm (hsurj : Function.Surjective f)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) (P : ChartConnection H R' (puncturedTaut k))
    {T₀ : AffineTorsor k H (R ⊗[k] (puncturedTaut k).alg)}
    (r : Hom (chartReduction (puncturedTaut k).alg f) P.torsor T₀)
    {δ₀ : Derivation k T₀.A T₀.A} (hr : ∀ x, r.toAlgHom (P.deriv x) = δ₀ (r.toAlgHom x))
    {φ₀ : Hom (Algebra.ofId k (R ⊗[k] (puncturedTaut k).alg)) (unit k H) T₀}
    (hφ₀ : IsConnectionForm δ₀.toLinearMap φ₀ 0) :
    ∃! a : WithConv (H →ₗ[k] R'), AlgHom.convMap H f a = 0 ∧
      ∃ φ : Hom (Algebra.ofId k (R' ⊗[k] (puncturedTaut k).alg)) (unit k H) P.torsor,
        r.mapTrivialisation φ = φ₀ ∧ IsConnectionForm P.deriv.toLinearMap φ
          (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a) := by
  obtain ⟨D, hD⟩ :=
    (isChartPoint_puncturedTaut : IsChartPoint puncturedFinitePoints (puncturedTaut k)).exists_derivation
  obtain ⟨Pr, res, c₀, h, hres⟩ : ∃ (P : (puncturedTaut k).alg →ₗ[k] (puncturedTaut k).alg)
      (res c₀ : (puncturedTaut k).alg →ₗ[k] k),
      IsPrimitive D (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) P res c₀ ∧
        res (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) = 1 :=
    exists_isPrimitive_laurent (D : Derivation k k[T;T⁻¹] k[T;T⁻¹]) hD
  obtain ⟨φ, ξ, hrφ, hξ, hξ₀⟩ := exists_isConnectionForm_of_reduction (A := (puncturedTaut k).alg)
    hsurj hf r P.equivariant hr hφ₀
  have hd := P.deriv_algebraMap isChartPoint_puncturedTaut hD
  obtain ⟨g, hg, hφ⟩ := exists_translateLeft_isConnectionForm_pureForm (A := (puncturedTaut k).alg)
    h hf hd hξ hξ₀
  refine ⟨residueForm res ξ.form, ⟨convMap_residueForm_eq_zero hξ₀, translateLeft g φ,
    (exists_translateLeft_of_lift r (Hom.ext hrφ) _).2 ⟨g, hg, rfl⟩, hφ⟩, ?_⟩
  rintro a ⟨ha, ψ, hψ, hψa⟩
  obtain ⟨g', hg', he⟩ := (exists_translateLeft_of_lift r hψ φ).1 (Hom.ext hrφ)
  have hle : (Hom.id P.torsor).mapTrivialisation φ = translateLeft g' ψ :=
    (AffineTorsor.Hom.ext (AlgHom.id_comp _)).trans he.symm
  obtain ⟨ξ', hξ'⟩ := exists_tangentVector_isConnectionForm P.deriv P.equivariant ψ
  have hξ'' : ξ'.form = pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a :=
    hξ'.unique hψa
  have key := (exists_horizontal_iff_residueForm_eq (A := (puncturedTaut k).alg) h hf hd hd hξ hξ₀
    hξ' (by rw [hξ'']; exact convMap_pureForm_eq_zero ha)).1
      ⟨Hom.id P.torsor, g', fun _ ↦ rfl, hg', hle⟩
  rw [key, hξ'']
  exact (residueForm_pureForm hres a).symm

end LanglandsStatement.ProjectiveLine

end
