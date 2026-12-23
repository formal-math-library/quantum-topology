/-
The classes of rigidified first-order deformations of the trivial family.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderRigidified.Families
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.UniversalTransport

/-!
# Classes of rigidified deformations

Let `f : R' → R` be a surjection with kernel of square zero and `G` smooth, in characteristic zero.
Rigidified deformations of the trivial family over the points of an affine line have exactly one
map between any two; over the points of the punctured line each has the form `a dt/t` for exactly
one vector `a` in the kernel, every such vector occurs, and two have a map exactly when their
vectors agree, and then one map.

## Main results

* `LanglandsStatement.ProjectiveLine.PointedDeformation.exists_hasForm_pureForm`
* `LanglandsStatement.ProjectiveLine.PointedDeformation.existsUnique_hom_line`
* `LanglandsStatement.ProjectiveLine.PointedDeformation.existsUnique_hasForm_punctured`
* `LanglandsStatement.ProjectiveLine.PointedDeformation.existsUnique_hom_punctured`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open HopfAlgebra HopfAlgebra.AffineTorsor WithConv
open scoped TensorProduct

universe u

namespace LanglandsStatement.ProjectiveLine.PointedDeformation

open TorsorFamily

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {E : ObjectProperty (LinePoint k)} {τ : LinePoint k} (hτ : IsChartPoint E τ)
  {f : R' →ₐ[k] R} {p : E.FullSubcategory} {ε : p.obj.alg →ₐ[k] k}
  {D : Derivation k τ.alg τ.alg} {ω₀ : τ.alg} {P₀ : τ.alg →ₗ[k] τ.alg}
  {res c₀ : τ.alg →ₗ[k] k}

/-- A trivialisation lifting that of the constant family with form reducing to zero gives the
form of a deformation. -/
theorem hasForm_of_isConnectionForm (h : IsPrimitive D ω₀ P₀ res c₀) (hD : D τ.pt = 1)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) (X : PointedDeformation H f p ε)
    {φ : AffineTorsor.Hom (Algebra.ofId k (R' ⊗[k] τ.alg)) (unit k H)
      (X.family.torsor (chartPt hτ))}
    (hφ : (X.reduction.app (chartPt hτ)).mapTrivialisation φ = trivialisation k H (R ⊗[k] τ.alg))
    {ξ : TangentVector k H (R' ⊗[k] τ.alg)}
    (hξ : IsConnectionForm (X.family.chartDeriv hτ).toLinearMap φ ξ.form)
    (hξ₀ : AlgHom.convMap H (chartReduction τ.alg f) ξ.form = 0) : X.HasForm hτ ξ.form :=
  existsUnique_pointed_isConnectionForm h hf
    ((X.family.chartConnection hτ).deriv_algebraMap hτ hD) (X.reduction.app (chartPt hτ))
    (pointEval hτ p ε) (X.chartPoint hτ)
    ((trivialMap H (valuesAt R ε)).comp ((constant H R E).map (toPoint hτ p))
      (valuesAt_pointEval hτ R))
    (trivialMap H f) (X.chartPoint_comm hτ)
    ((trivialMap_comp_constant_map hτ).trans (trivialMap_mapTrivialisation f).symm) hφ hξ hξ₀

variable [CharZero k] [Algebra ℚ R']

/-- **Every vector in the kernel occurs.** -/
theorem exists_hasForm_pureForm (h : IsPrimitive D ω₀ P₀ res c₀) (hD : D τ.pt = 1)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) (a : TangentVector k H R')
    (ha : AlgHom.convMap H f a.form = 0) :
    ∃ X : PointedDeformation H f p ε, X.HasForm hτ (pureForm ω₀ a.form) := by
  obtain ⟨P, φ, ξ, hξa, hξ⟩ := exists_chartConnection_pureForm hD ω₀ a
  have hsq : a.form * a.form = 0 := convMul_eq_zero hf ha ha
  let φz : ∀ z : E.FullSubcategory, AffineTorsor.Hom (Algebra.ofId k (R' ⊗[k] z.obj.alg))
      (unit k H) ((P.familyObj hτ).torsor z) := fun z ↦
    (P.torsor.baseChangeHom (valuesMap R' (ChartConnection.pointHom hτ z))).mapTrivialisation φ
  choose r hr using fun z : E.FullSubcategory ↦ ((φz z).existsUnique_extend
    (χ := chartReduction z.obj.alg f) (χ' := Algebra.ofId k (R ⊗[k] z.obj.alg))
    (fun c ↦ ((chartReduction z.obj.alg f).commutes c).symm)
    (trivialisation k H (R ⊗[k] z.obj.alg))).exists
  obtain ⟨e, he, -⟩ := (φz p).existsUnique_extend (χ := valuesAt R' ε)
    (χ' := Algebra.ofId k R') (fun c ↦ ((valuesAt R' ε).commutes c).symm)
    (trivialisation k H R')
  have hnat : ∀ {z w : E.FullSubcategory} (g : z ⟶ w),
      ((constant H R E).map g).toAlgHom.comp (r z).toAlgHom =
        (r w).toAlgHom.comp ((P.familyObj hτ).map g).toAlgHom := fun {z w} g ↦ by
    obtain ⟨n, hn⟩ := isNilpotent_pt g.hom
    set c : w.obj.alg := ∑ i ∈ Finset.range n,
      dividedPow (g.hom.toAlgHom z.obj.pt - w.obj.pt) (i + 1) *
        (ChartConnection.pointHom hτ w).toAlgHom
          (((ChartConnection.coordDeriv hτ : τ.alg →ₗ[k] τ.alg) ^ i) ω₀)
    obtain ⟨η, hη⟩ := exists_tangentVector_comp ((TensorProduct.mk k R' w.obj.alg).flip c) a
    have hη₀ : AlgHom.convMap H (chartReduction w.obj.alg f) η.form = 0 := by
      rw [hη]
      exact convMap_pureForm_eq_zero ha
    obtain ⟨g₀, hg₀, hgη⟩ := (exists_point_iff_exists_tangentVector
      (fun x y ↦ mul_eq_zero_of_chartReduction_eq_zero (A := w.obj.alg) f hf (x := x) (y := y))
      η.form).2 ⟨η, hη₀, rfl⟩
    rw [hη] at hgη
    have key : ((P.familyObj hτ).map g).mapTrivialisation (φz z) = translateLeft g₀ (φz w) :=
      familyObj_map_mapTrivialisation_pureForm hτ P hsq (hξa ▸ hξ) g
        (pow_eq_zero_of_le n.le_succ hn) hgη
    have h₁ : (r w).mapTrivialisation (translateLeft g₀ (φz w)) =
        trivialisation k H (R ⊗[k] w.obj.alg) := by
      rw [AffineTorsor.Hom.mapTrivialisation_translateLeft, hg₀, translateLeft_one]
      exact AffineTorsor.Hom.ext (hr w)
    refine congrArg AffineTorsor.Hom.toAlgHom ((φz z).extend_unique
      (e := ((constant H R E).map g).comp (r z)
        (χ := (chartReduction w.obj.alg f).comp (valuesMap R' g.hom))
        fun b ↦ (DFunLike.congr_fun (?_ : (valuesMap R g.hom).comp (chartReduction z.obj.alg f) =
          (chartReduction w.obj.alg f).comp (valuesMap R' g.hom)) b).symm)
      (e' := (r w).comp ((P.familyObj hτ).map g) fun _ ↦ rfl) ?_)
    · exact Algebra.TensorProduct.ext' fun x y ↦ by simp
    · exact ((AlgHom.comp_assoc _ _ _).trans ((congrArg _ (hr z)).trans (congrArg
        AffineTorsor.Hom.toAlgHom (constant_map_mapTrivialisation H R E g)))).trans
          (((AlgHom.comp_assoc _ _ _).trans
            (congrArg AffineTorsor.Hom.toAlgHom
              ((congrArg (AffineTorsor.Hom.mapTrivialisation (r w)) key).trans h₁))).symm)
  have hpt : (trivialMap H f).toAlgHom.comp e.toAlgHom =
      (trivialMap H (valuesAt R ε)).toAlgHom.comp (r p).toAlgHom := by
    refine congrArg AffineTorsor.Hom.toAlgHom ((φz p).extend_unique
      (e := (trivialMap H f).comp e (χ := f.comp (valuesAt R' ε)) fun _ ↦ rfl)
      (e' := (trivialMap H (valuesAt R ε)).comp (r p) fun b ↦ DFunLike.congr_fun
        (?_ : f.comp (valuesAt R' ε) = (valuesAt R ε).comp (chartReduction p.obj.alg f)) b) ?_)
    · exact Algebra.TensorProduct.ext' fun x y ↦ by simp
    · exact ((AlgHom.comp_assoc _ _ _).trans ((congrArg _ he).trans (congrArg
        AffineTorsor.Hom.toAlgHom (trivialMap_mapTrivialisation f)))).trans
          (((AlgHom.comp_assoc _ _ _).trans ((congrArg _ (hr p)).trans (congrArg
            AffineTorsor.Hom.toAlgHom (trivialMap_mapTrivialisation (valuesAt R ε))))).symm)
  let X : PointedDeformation H f p ε := ⟨P.familyObj hτ, ⟨r, hnat⟩, e, hpt⟩
  refine ⟨X, hξa ▸ hasForm_of_isConnectionForm hτ h hD hf X (φ := φz (chartPt hτ))
    (AffineTorsor.Hom.ext (hr _)) ?_ (hξa ▸ convMap_pureForm_eq_zero ha)⟩
  exact (map_deriv_iff_isConnectionForm (P.deriv_algebraMap hτ hD)
    ((X.family.chartConnection hτ).deriv_algebraMap hτ hD) hξ (P.toChartValue hτ)).1
      (P.toChartValue_deriv hτ)

end LanglandsStatement.ProjectiveLine.PointedDeformation

namespace LanglandsStatement.ProjectiveLine.PointedDeformation

open TorsorFamily

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [Algebra ℚ R']
  {f : R' →ₐ[k] R}

section Line

variable {p : (finitePoints k).FullSubcategory} {ε : p.obj.alg →ₐ[k] k}

omit [Algebra ℚ R'] in
/-- On an affine line every deformation has the form zero. -/
theorem hasForm_zero (hsurj : Function.Surjective f)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) (X : PointedDeformation H f p ε) :
    X.HasForm isChartPoint_taut 0 :=
  existsUnique_pointed_lift_zero hsurj hf (X.family.chartConnection isChartPoint_taut)
    (X.reduction.app (chartPt isChartPoint_taut)) (X.reduction.map_chartDeriv isChartPoint_taut)
    (isConnectionForm_constant H R (finitePoints k) isChartPoint_taut)
    (pointEval isChartPoint_taut p ε) (X.chartPoint isChartPoint_taut)
    ((trivialMap H (valuesAt R ε)).comp
      ((constant H R (finitePoints k)).map (toPoint isChartPoint_taut p))
      (valuesAt_pointEval isChartPoint_taut R))
    (trivialMap H f) (X.chartPoint_comm isChartPoint_taut)
    ((trivialMap_comp_constant_map isChartPoint_taut).trans (trivialMap_mapTrivialisation f).symm)

/-- **On an affine line any two deformations have exactly one map.** -/
theorem existsUnique_hom_line (hsurj : Function.Surjective f)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) (X Y : PointedDeformation H f p ε) :
    ∃! _α : X ⟶ Y, True :=
  existsUnique_hom isChartPoint_taut (hasForm_zero hsurj hf X) (hasForm_zero hsurj hf Y)

end Line

section Punctured

variable {p : (puncturedFinitePoints (k := k)).FullSubcategory} {ε : p.obj.alg →ₐ[k] k}

omit [Algebra ℚ R'] in
/-- **On the punctured line every deformation has exactly one class.** -/
theorem existsUnique_hasForm_punctured (hsurj : Function.Surjective f)
    (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) (X : PointedDeformation H f p ε) :
    ∃! a : WithConv (H →ₗ[k] R'), AlgHom.convMap H f a = 0 ∧
      X.HasForm isChartPoint_puncturedTaut
        (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a) :=
  existsUnique_pointed_lift_pureForm hsurj hf
    (X.family.chartConnection isChartPoint_puncturedTaut)
    (X.reduction.app (chartPt isChartPoint_puncturedTaut))
    (X.reduction.map_chartDeriv isChartPoint_puncturedTaut)
    (isConnectionForm_constant H R puncturedFinitePoints isChartPoint_puncturedTaut)
    (pointEval isChartPoint_puncturedTaut p ε) (X.chartPoint isChartPoint_puncturedTaut)
    ((trivialMap H (valuesAt R ε)).comp
      ((constant H R puncturedFinitePoints).map (toPoint isChartPoint_puncturedTaut p))
      (valuesAt_pointEval isChartPoint_puncturedTaut R))
    (trivialMap H f) (X.chartPoint_comm isChartPoint_puncturedTaut)
    ((trivialMap_comp_constant_map isChartPoint_puncturedTaut).trans
      (trivialMap_mapTrivialisation f).symm)

omit [Algebra.Smooth k H] in
/-- Deformations with the same class have exactly one map. -/
theorem existsUnique_hom_punctured {X Y : PointedDeformation H f p ε}
    {a : WithConv (H →ₗ[k] R')}
    (hX : X.HasForm isChartPoint_puncturedTaut
      (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a))
    (hY : Y.HasForm isChartPoint_puncturedTaut
      (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a)) :
    ∃! _α : X ⟶ Y, True :=
  existsUnique_hom isChartPoint_puncturedTaut hX hY

omit [Algebra ℚ R'] [Algebra.Smooth k H] in
/-- Deformations with a map have the same class. -/
theorem hasForm_of_hom (hf : ∀ x y, f x = 0 → f y = 0 → x * y = 0) {X Y : PointedDeformation H f p ε} (α : X ⟶ Y)
    {a : WithConv (H →ₗ[k] R')} (ha : AlgHom.convMap H f a = 0)
    (hX : X.HasForm isChartPoint_puncturedTaut
      (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a)) :
    Y.HasForm isChartPoint_puncturedTaut
      (pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a) := by
  obtain ⟨φ, hφ, -⟩ := hX
  obtain ⟨D, hD⟩ := (isChartPoint_puncturedTaut :
    IsChartPoint puncturedFinitePoints (puncturedTaut k)).exists_derivation
  obtain ⟨Pr, res, c₀, h, -⟩ : ∃ (P : (puncturedTaut k).alg →ₗ[k] (puncturedTaut k).alg)
      (res c₀ : (puncturedTaut k).alg →ₗ[k] k),
      IsPrimitive D (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) P res c₀ ∧
        res (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) = 1 :=
    exists_isPrimitive_laurent (D : Derivation k (LaurentPolynomial k) (LaurentPolynomial k)) hD
  have hψ := hφ.map isChartPoint_puncturedTaut α
  obtain ⟨ξ, hξ⟩ := exists_tangentVector_isConnectionForm
    (Y.family.chartDeriv isChartPoint_puncturedTaut)
    (Y.family.chartConnection isChartPoint_puncturedTaut).equivariant
    ((α.map.app (chartPt isChartPoint_puncturedTaut)).mapTrivialisation φ)
  have he : ξ.form = pureForm (LaurentPolynomial.T (-1) : (puncturedTaut k).alg) a :=
    hξ.unique hψ.2.1
  exact Eq.mp (congrArg (Y.HasForm isChartPoint_puncturedTaut) he)
    (hasForm_of_isConnectionForm isChartPoint_puncturedTaut h hD hf Y hψ.1 hξ
      ((congrArg _ he).trans (convMap_pureForm_eq_zero ha)))

end Punctured

end LanglandsStatement.ProjectiveLine.PointedDeformation

end
