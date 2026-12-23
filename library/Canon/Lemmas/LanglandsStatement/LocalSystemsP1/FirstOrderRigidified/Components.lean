/-
Families of torsors near the constant family.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Overlap
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderRigidified.Automorphisms
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderRigidified.Classes

/-!
# Families with constant reduction

Let `f : R' → R` be a surjection with kernel of square zero and `G` smooth, in characteristic
zero.  A family over `R'` with compatible maps over `f` to the constant family is constant over
the points of the line, and has the form `a dt/t` with `a` in the kernel over the points of the
punctured line.  Its maps to another such family are the constant points `g` of the group with
`a g = g a'`.  For `R = R'` these are the automorphisms of the constant family.

## Main results

* `LanglandsStatement.ProjectiveLine.TorsorFamily.existsUnique_hom_of_constant`
* `LanglandsStatement.ProjectiveLine.TorsorFamily.existsUnique_constant_of_hom`
* `LanglandsStatement.ProjectiveLine.TorsorFamily.nonempty_iso_constant_line`
* `LanglandsStatement.ProjectiveLine.TorsorFamily.exists_isConnectionForm_punctured`
* `LanglandsStatement.ProjectiveLine.TorsorFamily.exists_family_pureForm`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open HopfAlgebra HopfAlgebra.AffineTorsor WithConv
open scoped TensorProduct

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] {R' : Type u} [CommRing R'] [Algebra k R']

/-- The zero vector has the form zero. -/
theorem pureForm_zero_right (ω : A) : pureForm ω (0 : WithConv (H →ₗ[k] R')) = 0 :=
  WithConv.ofConv_injective (LinearMap.ext fun _ ↦ TensorProduct.zero_tmul _ _)

/-- A form with residue one determines its vector. -/
theorem pureForm_injective_of_residue {ω : A} {res : A →ₗ[k] k} (hω : res ω = 1) :
    Function.Injective (pureForm ω : WithConv (H →ₗ[k] R') → WithConv (H →ₗ[k] R' ⊗[k] A)) :=
  fun a b hab ↦ WithConv.ofConv_injective (LinearMap.ext fun x ↦ by
    have e : a.ofConv x ⊗ₜ[k] ω = b.ofConv x ⊗ₜ[k] ω :=
      LinearMap.congr_fun (congrArg WithConv.ofConv hab) x
    simpa only [baseFunctional_tmul, hω, one_smul] using congrArg (baseFunctional R' res) e)

/-- Constant points are their values. -/
theorem pointsMap_includeLeft_injective (χ : A →ₐ[k] k) :
    Function.Injective (pointsMap k H (Algebra.TensorProduct.includeLeft : R' →ₐ[k] R' ⊗[k] A)) :=
  Function.LeftInverse.injective (g := pointsMap k H (valuesAt R' χ)) fun g ↦ by
    rw [pointsMap_pointsMap_apply, valuesAt_comp_includeLeft]
    rfl

namespace TorsorFamily

variable [CharZero k] [Algebra ℚ R'] {R : Type u} [CommRing R] [Algebra k R]
  {E : ObjectProperty (LinePoint k)} {τ : LinePoint k} (hτ : IsChartPoint E τ)
  {S S' : TorsorFamily H R' E} {f : R' →ₐ[k] R}
  {D : Derivation k τ.alg τ.alg} {ω₀ : τ.alg} {P₀ : τ.alg →ₗ[k] τ.alg}
  {res c₀ : τ.alg →ₗ[k] k}
  {φ : AffineTorsor.Hom (Algebra.ofId k (R' ⊗[k] τ.alg)) (unit k H) (S.torsor (chartPt hτ))}
  {ψ : AffineTorsor.Hom (Algebra.ofId k (R' ⊗[k] τ.alg)) (unit k H) (S'.torsor (chartPt hτ))}
  {a a' : WithConv (H →ₗ[k] R')}

/-- **A constant intertwining the vectors gives exactly one map of families.** -/
theorem existsUnique_hom_of_constant (h : IsPrimitive D ω₀ P₀ res c₀) (hD : D τ.pt = 1)
    (hω : res ω₀ = 1 ∨ ω₀ = 0) (χ : τ.alg →ₐ[k] k) (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (ha : AlgHom.convMap H f a = 0) (ha' : AlgHom.convMap H f a' = 0)
    (hφ : IsConnectionForm (S.chartDeriv hτ).toLinearMap φ (pureForm ω₀ a))
    (hψ : IsConnectionForm (S'.chartDeriv hτ).toLinearMap ψ (pureForm ω₀ a'))
    (g : Points k H R')
    (hg : pureForm ω₀ (a * pointForm (g : WithConv (H →ₐ[k] R'))) =
      pureForm ω₀ (pointForm (g : WithConv (H →ₐ[k] R')) * a')) :
    ∃! α : S ⟶ S', (α.app (chartPt hτ)).mapTrivialisation φ =
      translateLeft (pointsMap k H Algebra.TensorProduct.includeLeft g) ψ := by
  obtain ⟨m, hm, hmu⟩ := φ.existsUnique_extend (χ := AlgHom.id k (R' ⊗[k] τ.alg))
    (χ' := Algebra.ofId k _) (fun _ ↦ rfl)
    (translateLeft (pointsMap k H Algebra.TensorProduct.includeLeft g) ψ)
  have hmd := (horizontal_iff_exists_constant h hω χ hf
    ((S.chartConnection hτ).deriv_algebraMap hτ hD)
    ((S'.chartConnection hτ).deriv_algebraMap hτ hD) ha ha' hφ hψ m).2
    ⟨g, AffineTorsor.Hom.ext hm, hg⟩
  obtain ⟨α, hα⟩ := (ChartConnection.familyEquivalence hτ).inverse.map_surjective
    (X := S) (Y := S') ⟨m, hmd⟩
  have hαm : α.app (chartPt hτ) = m := congrArg ChartConnection.Hom.map hα
  refine ⟨α, (congrArg (fun n : AffineTorsor.Hom (AlgHom.id k (R' ⊗[k] τ.alg))
    (S.torsor (chartPt hτ)) (S'.torsor (chartPt hτ)) ↦ n.mapTrivialisation φ) hαm).trans
      (AffineTorsor.Hom.ext hm), fun β hβ ↦ ?_⟩
  refine (ChartConnection.familyEquivalence hτ).inverse.map_injective (hα.symm ▸ ?_)
  exact ChartConnection.Hom.ext (hmu _ (congrArg AffineTorsor.Hom.toAlgHom hβ))

omit [CharZero k] [Algebra ℚ R'] in
/-- **A map of families is exactly one constant intertwining the vectors.** -/
theorem existsUnique_constant_of_hom (h : IsPrimitive D ω₀ P₀ res c₀) (hD : D τ.pt = 1)
    (hω : res ω₀ = 1 ∨ ω₀ = 0) (χ : τ.alg →ₐ[k] k) (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (ha : AlgHom.convMap H f a = 0) (ha' : AlgHom.convMap H f a' = 0)
    (hφ : IsConnectionForm (S.chartDeriv hτ).toLinearMap φ (pureForm ω₀ a))
    (hψ : IsConnectionForm (S'.chartDeriv hτ).toLinearMap ψ (pureForm ω₀ a')) (α : S ⟶ S') :
    ∃! g : Points k H R', (α.app (chartPt hτ)).mapTrivialisation φ =
        translateLeft (pointsMap k H Algebra.TensorProduct.includeLeft g) ψ ∧
      pureForm ω₀ (a * pointForm (g : WithConv (H →ₐ[k] R'))) =
        pureForm ω₀ (pointForm (g : WithConv (H →ₐ[k] R')) * a') := by
  obtain ⟨g, hg⟩ := (horizontal_iff_exists_constant h hω χ hf
    ((S.chartConnection hτ).deriv_algebraMap hτ hD)
    ((S'.chartConnection hτ).deriv_algebraMap hτ hD) ha ha' hφ hψ (α.app (chartPt hτ))).1
    ((fromFamily hτ).map α).map_deriv
  exact ⟨g, hg, fun g' hg' ↦ pointsMap_includeLeft_injective χ
    ((existsUnique_translateLeft_eq ψ _).unique hg'.1.symm hg.1.symm)⟩

section Line

variable [Algebra.Smooth k H]

/-- **On the line a family with constant reduction is constant.** -/
theorem nonempty_iso_constant_line (hsurj : Function.Surjective f)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) {S : TorsorFamily H R' (finitePoints k)}
    (r : BaseMap f S (constant H R (finitePoints k))) :
    Nonempty (S ≅ constant H R' (finitePoints k)) := by
  obtain ⟨φ, -, hφ⟩ := exists_lift_isConnectionForm_zero hsurj hf
    (S.chartConnection isChartPoint_taut) (r.app (chartPt isChartPoint_taut))
    (r.map_chartDeriv isChartPoint_taut)
    (isConnectionForm_constant H R (finitePoints k) isChartPoint_taut)
  obtain ⟨D, hD⟩ := (isChartPoint_taut : IsChartPoint (finitePoints k) (taut k)).exists_derivation
  obtain ⟨P, c₀, h⟩ : ∃ (P : (taut k).alg →ₗ[k] (taut k).alg) (c₀ : (taut k).alg →ₗ[k] k),
      IsPrimitive D 0 P 0 c₀ :=
    exists_isPrimitive_polynomial (D : Derivation k (Polynomial k) (Polynomial k)) hD
  have e0 : pureForm (0 : (taut k).alg) (0 : WithConv (H →ₗ[k] R')) = 0 := pureForm_zero_right _
  obtain ⟨α, -⟩ := existsUnique_hom_of_constant (S' := constant H R' (finitePoints k))
    isChartPoint_taut h hD (Or.inr rfl) (Polynomial.aeval (0 : k)) hf (map_zero _) (map_zero _)
    (Eq.mp (congrArg (IsConnectionForm _ _) e0.symm) hφ)
    (Eq.mp (congrArg (IsConnectionForm _ _) e0.symm)
      (isConnectionForm_constant H R' (finitePoints k) isChartPoint_taut)) 1
    (by rw [zero_mul, mul_zero])
  exact ⟨isoOfHom α⟩

omit [Algebra ℚ R'] [Algebra.Smooth k H] in
/-- **The automorphisms of the constant family on the line are the points of the group.** -/
theorem existsUnique_constant_of_hom_line
    (α : constant H R' (finitePoints k) ⟶ constant H R' (finitePoints k)) :
    ∃! g : Points k H R', (α.app (chartPt isChartPoint_taut)).mapTrivialisation
        (trivialisation k H (R' ⊗[k] (taut k).alg)) =
      translateLeft (pointsMap k H Algebra.TensorProduct.includeLeft g)
        (trivialisation k H (R' ⊗[k] (taut k).alg)) := by
  obtain ⟨D, hD⟩ := (isChartPoint_taut : IsChartPoint (finitePoints k) (taut k)).exists_derivation
  obtain ⟨P, c₀, h⟩ : ∃ (P : (taut k).alg →ₗ[k] (taut k).alg) (c₀ : (taut k).alg →ₗ[k] k),
      IsPrimitive D 0 P 0 c₀ :=
    exists_isPrimitive_polynomial (D : Derivation k (Polynomial k) (Polynomial k)) hD
  have hc := Eq.mp (congrArg (IsConnectionForm _ _)
      (pureForm_zero_right (H := H) (R' := R') (0 : (taut k).alg)).symm)
    (isConnectionForm_constant H R' (finitePoints k) isChartPoint_taut)
  obtain ⟨g, hg, hu⟩ := existsUnique_constant_of_hom (f := AlgHom.id k R') isChartPoint_taut h hD
    (Or.inr rfl) (Polynomial.aeval (0 : k)) (fun x y hx _ ↦ by rw [show x = 0 from hx, zero_mul])
    (map_zero _) (map_zero _) hc hc α
  exact ⟨g, hg.1, fun g' hg' ↦ hu g' ⟨hg', by rw [zero_mul, mul_zero]⟩⟩

omit [Algebra.Smooth k H] in
/-- Every point of the group is the map of exactly one automorphism of the constant family. -/
theorem existsUnique_hom_line_of_constant (g : Points k H R') :
    ∃! α : constant H R' (finitePoints k) ⟶ constant H R' (finitePoints k),
      (α.app (chartPt isChartPoint_taut)).mapTrivialisation
        (trivialisation k H (R' ⊗[k] (taut k).alg)) =
      translateLeft (pointsMap k H Algebra.TensorProduct.includeLeft g)
        (trivialisation k H (R' ⊗[k] (taut k).alg)) := by
  obtain ⟨D, hD⟩ := (isChartPoint_taut : IsChartPoint (finitePoints k) (taut k)).exists_derivation
  obtain ⟨P, c₀, h⟩ : ∃ (P : (taut k).alg →ₗ[k] (taut k).alg) (c₀ : (taut k).alg →ₗ[k] k),
      IsPrimitive D 0 P 0 c₀ :=
    exists_isPrimitive_polynomial (D : Derivation k (Polynomial k) (Polynomial k)) hD
  have hc := Eq.mp (congrArg (IsConnectionForm _ _)
      (pureForm_zero_right (H := H) (R' := R') (0 : (taut k).alg)).symm)
    (isConnectionForm_constant H R' (finitePoints k) isChartPoint_taut)
  exact existsUnique_hom_of_constant (f := AlgHom.id k R') isChartPoint_taut h hD
    (Or.inr rfl) (Polynomial.aeval (0 : k)) (fun x y hx _ ↦ by rw [show x = 0 from hx, zero_mul])
    (map_zero _) (map_zero _) hc hc g (by rw [zero_mul, mul_zero])

end Line

section Punctured

omit [Algebra ℚ R'] in
/-- The overlap has a derivation with primitives away from `dt/t`. -/
theorem exists_derivation_isPrimitive_punctured :
    ∃ (D : Derivation k (puncturedTaut k).alg (puncturedTaut k).alg)
      (P : (puncturedTaut k).alg →ₗ[k] (puncturedTaut k).alg)
      (res c₀ : (puncturedTaut k).alg →ₗ[k] k),
      D (puncturedTaut k).pt = 1 ∧
        IsPrimitive D (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) P res c₀ ∧
        res (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) = 1 := by
  obtain ⟨D, hD⟩ := (isChartPoint_puncturedTaut :
    IsChartPoint puncturedFinitePoints (puncturedTaut k)).exists_derivation
  obtain ⟨P, res, c₀, h, hres⟩ : ∃ (P : (puncturedTaut k).alg →ₗ[k] (puncturedTaut k).alg)
      (res c₀ : (puncturedTaut k).alg →ₗ[k] k),
      IsPrimitive D (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) P res c₀ ∧
        res (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) = 1 :=
    exists_isPrimitive_laurent (D : Derivation k (LaurentPolynomial k) (LaurentPolynomial k)) hD
  exact ⟨D, P, res, c₀, hD, h, hres⟩

omit [Algebra ℚ R'] in
/-- **On the punctured line a family with constant reduction has a form `a dt/t`.** -/
theorem exists_isConnectionForm_punctured [Algebra.Smooth k H] (hsurj : Function.Surjective f)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    {S : TorsorFamily H R' (puncturedFinitePoints (k := k))}
    (r : BaseMap f S (constant H R puncturedFinitePoints)) :
    ∃ v : TangentVector k H R', AlgHom.convMap H f v.form = 0 ∧
      ∃ φ, IsConnectionForm (S.chartDeriv isChartPoint_puncturedTaut).toLinearMap φ
        (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) v.form) := by
  obtain ⟨a, ⟨ha, φ, -, hφ⟩, -⟩ := existsUnique_lift_isConnectionForm_pureForm hsurj hf
    (S.chartConnection isChartPoint_puncturedTaut) (r.app (chartPt isChartPoint_puncturedTaut))
    (r.map_chartDeriv isChartPoint_puncturedTaut)
    (isConnectionForm_constant H R puncturedFinitePoints isChartPoint_puncturedTaut)
  obtain ⟨D, P, res, c₀, -, -, hres⟩ := exists_derivation_isPrimitive_punctured (k := k)
  obtain ⟨ξ, hξ⟩ := exists_tangentVector_isConnectionForm
    (S.chartDeriv isChartPoint_puncturedTaut)
    (S.chartConnection isChartPoint_puncturedTaut).equivariant φ
  obtain ⟨v, hv⟩ := exists_tangentVector_comp
    ((baseFunctional R' res).restrictScalars k) ξ
  have hva : v.form = a := by
    rw [hv, hξ.unique hφ]
    refine WithConv.ofConv_injective (LinearMap.ext fun x ↦ ?_)
    show baseFunctional R' res (a.ofConv x ⊗ₜ _) = _
    exact (baseFunctional_tmul _ _ _ _).trans ((congrArg (· • _) hres).trans (one_smul _ _))
  exact ⟨v, hva ▸ ha, φ, hva ▸ hφ⟩

/-- **Every vector in the kernel occurs.** -/
theorem exists_family_pureForm (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (v : TangentVector k H R') (hv : AlgHom.convMap H f v.form = 0) :
    ∃ (S : TorsorFamily H R' (puncturedFinitePoints (k := k)))
      (φ : AffineTorsor.Hom (Algebra.ofId k (R' ⊗[k] (puncturedTaut k).alg)) (unit k H)
        (S.torsor (chartPt isChartPoint_puncturedTaut))),
      Nonempty (BaseMap f S (constant H R puncturedFinitePoints)) ∧
        IsConnectionForm (S.chartDeriv isChartPoint_puncturedTaut).toLinearMap φ
          (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) v.form) := by
  obtain ⟨D, P, res, c₀, hD, h, -⟩ := exists_derivation_isPrimitive_punctured (k := k)
  obtain ⟨X, φ, hφ, -⟩ := PointedDeformation.exists_hasForm_pureForm
    (p := chartPt isChartPoint_puncturedTaut) (ε := evalAtOne k) isChartPoint_puncturedTaut h hD
    hf v hv
  exact ⟨X.family, φ, ⟨X.reduction⟩, hφ.2.1⟩

omit [Algebra ℚ R'] in
/-- **Maps of families on the punctured line are the constants intertwining the vectors.** -/
theorem existsUnique_constant_of_hom_punctured (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    {S S' : TorsorFamily H R' (puncturedFinitePoints (k := k))}
    {φ : AffineTorsor.Hom (Algebra.ofId k (R' ⊗[k] (puncturedTaut k).alg)) (unit k H)
      (S.torsor (chartPt isChartPoint_puncturedTaut))}
    {ψ : AffineTorsor.Hom (Algebra.ofId k (R' ⊗[k] (puncturedTaut k).alg)) (unit k H)
      (S'.torsor (chartPt isChartPoint_puncturedTaut))}
    {a a' : WithConv (H →ₗ[k] R')} (ha : AlgHom.convMap H f a = 0)
    (ha' : AlgHom.convMap H f a' = 0)
    (hφ : IsConnectionForm (S.chartDeriv isChartPoint_puncturedTaut).toLinearMap φ
      (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a))
    (hψ : IsConnectionForm (S'.chartDeriv isChartPoint_puncturedTaut).toLinearMap ψ
      (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a'))
    (α : S ⟶ S') :
    ∃! g : Points k H R', (α.app (chartPt isChartPoint_puncturedTaut)).mapTrivialisation φ =
        translateLeft (pointsMap k H Algebra.TensorProduct.includeLeft g) ψ ∧
      a * pointForm (g : WithConv (H →ₐ[k] R')) =
        pointForm (g : WithConv (H →ₐ[k] R')) * a' := by
  obtain ⟨D, P, res, c₀, hD, h, hres⟩ := exists_derivation_isPrimitive_punctured (k := k)
  obtain ⟨g, hg, hu⟩ := existsUnique_constant_of_hom isChartPoint_puncturedTaut h hD (Or.inl hres)
    (evalAtOne k) hf ha ha' hφ hψ α
  exact ⟨g, ⟨hg.1, pureForm_injective_of_residue hres hg.2⟩,
    fun g' hg' ↦ hu g' ⟨hg'.1, congrArg _ hg'.2⟩⟩

/-- Every such constant is the map of exactly one map of families. -/
theorem existsUnique_hom_punctured_of_constant (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    {S S' : TorsorFamily H R' (puncturedFinitePoints (k := k))}
    {φ : AffineTorsor.Hom (Algebra.ofId k (R' ⊗[k] (puncturedTaut k).alg)) (unit k H)
      (S.torsor (chartPt isChartPoint_puncturedTaut))}
    {ψ : AffineTorsor.Hom (Algebra.ofId k (R' ⊗[k] (puncturedTaut k).alg)) (unit k H)
      (S'.torsor (chartPt isChartPoint_puncturedTaut))}
    {a a' : WithConv (H →ₗ[k] R')} (ha : AlgHom.convMap H f a = 0)
    (ha' : AlgHom.convMap H f a' = 0)
    (hφ : IsConnectionForm (S.chartDeriv isChartPoint_puncturedTaut).toLinearMap φ
      (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a))
    (hψ : IsConnectionForm (S'.chartDeriv isChartPoint_puncturedTaut).toLinearMap ψ
      (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a'))
    (g : Points k H R')
    (hg : a * pointForm (g : WithConv (H →ₐ[k] R')) =
      pointForm (g : WithConv (H →ₐ[k] R')) * a') :
    ∃! α : S ⟶ S', (α.app (chartPt isChartPoint_puncturedTaut)).mapTrivialisation φ =
      translateLeft (pointsMap k H Algebra.TensorProduct.includeLeft g) ψ := by
  obtain ⟨D, P, res, c₀, hD, h, hres⟩ := exists_derivation_isPrimitive_punctured (k := k)
  exact existsUnique_hom_of_constant isChartPoint_puncturedTaut h hD (Or.inl hres) (evalAtOne k)
    hf ha ha' hφ hψ g (congrArg _ hg)

end Punctured

end TorsorFamily

end LanglandsStatement.ProjectiveLine

end
