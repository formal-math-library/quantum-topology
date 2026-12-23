import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.LocalSystemsZeroLocus
import Canon.Lemmas.LanglandsSpectral.LS.CurveGluing
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.Cover
import Canon.Lemmas.LanglandsStatement.LocalSystems.Proofs.PostnikovLocal

/-!
# Connected deformations of local systems on a curve

On a chart with an étale coordinate the deformations of local systems over `T ⊕ N[n]` are
connected for positive `n`.  A smooth projective curve has two such charts meeting in a third, so
on the curve they are connected for `n` at least two.

## Main results

* `LanglandsSpectral.finiteType_of_isCoordinateChart`,
  `LanglandsSpectral.locallyOfFiniteType_of_isCoordinateChart`.
* `LanglandsSpectral.injectiveOnShift_localSystems_of_isCoordinateChart`.
* `LanglandsSpectral.injectiveOnShift_localSystems_curve`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement ClassicalLanglands.Picard DeRhamCrystal

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

omit [CharZero k] [IsAlgClosed k] in
/-- The functions on a coordinate chart are of finite type. -/
theorem finiteType_of_isCoordinateChart {A : Type u} [CommRing A] [Algebra k A]
    {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} (hj : IsCoordinateChart j) :
    Algebra.FiniteType k A := by
  obtain ⟨-, φ, hφ⟩ := hj
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) A := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have : Algebra.Etale (Polynomial k) A := hφ
  exact Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance

omit [CharZero k] [IsAlgClosed k] in
/-- A coordinate chart is locally of finite type. -/
theorem locallyOfFiniteType_of_isCoordinateChart {A : Type u} [CommRing A] [Algebra k A]
    {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} (hj : IsCoordinateChart j) :
    LocallyOfFiniteType ((Spec (.of A)).asOver (Spec (.of k))).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 (finiteType_of_isCoordinateChart hj))

/-- **Deformations on a coordinate chart are connected.** -/
theorem injectiveOnShift_localSystems_of_isCoordinateChart (hη : IsClassifyingStack k H η)
    {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} (hj : IsCoordinateChart j) {n : ℤ}
    (hn : 1 ≤ n) :
    InjectiveOnShift (localSystems ((Spec (.of A)).asOver (Spec (.of k))) Z).obj n := by
  have := finiteType_of_isCoordinateChart hj
  obtain ⟨-, φ, hφ⟩ := hj
  exact injectiveOnShift_localSystems_of_etale hη φ hφ hn

/-- **Deformations on a curve are connected from degree two on.** -/
theorem injectiveOnShift_localSystems_curve [IsSmoothProjectiveCurve X.hom]
    (hη : IsClassifyingStack k H η) {n : ℤ} (hn : 2 ≤ n) :
    InjectiveOnShift (localSystems X Z).obj n := by
  obtain ⟨C, h₀, h₁, h₀₁⟩ := exists_coordinateChartCover (X := X)
  have := h₀.1
  have := h₁.1
  have := locallyOfFiniteType_of_isCoordinateChart h₀₁
  have : IsSeparated ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k C.toTwoChartCurve.A))))
  exact injectiveOnShift_localSystems_of_charts C.isPullback_ι C.range_ι_union Z
    (restricts_unitArrows_of_isDerivedStack (isEquivalence_toAnimated k) hη.2.1)
    (fun m hm => injectiveOnShift_localSystems_of_isCoordinateChart hη h₀ hm)
    (fun m hm => injectiveOnShift_localSystems_of_isCoordinateChart hη h₁ hm)
    (fun m hm => injectiveOnShift_localSystems_of_isCoordinateChart hη h₀₁ hm)
    (isPostnikovLocal_localSystems _ hη) hn

end LanglandsSpectral
