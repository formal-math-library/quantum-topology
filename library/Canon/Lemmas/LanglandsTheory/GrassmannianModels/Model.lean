import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.ChartDetect.PointEqualizer
import Canon.Lemmas.LanglandsTheory.GrassmannianModels.PointModel
import Canon.Lemmas.LanglandsTheory.UnitLocus.CutOut

/-!
# Field points of the Grassmannian have models of finite type

Every field point of the Beilinson–Drinfeld Grassmannian with roots, and of its fibre at a
rational point, has after an extension to an algebraically closed field a model over an algebra
of finite type that reaches it injectively.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Theorem 3.1.3.

## Main results

* `LanglandsTheory.exists_model_grassmannianRoots`
* `LanglandsTheory.exists_model_grassmannianFibre`: the same at a rational point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat DerivedGeometry
  LanglandsStatement FactorisationOperation

namespace LanglandsTheory

/-- Points that agree after an injective map agree. -/
theorem eq_of_testHom_comp_eq_of_injective {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))}
    [IsSeparated X.hom] {R S : CommAlgCat.{u} k} (h : R ⟶ S) (hinj : Function.Injective h.hom)
    {p p' : testScheme R ⟶ X} (e : testHom h ≫ p = testHom h ≫ p') : p = p' := by
  obtain ⟨J, hJ⟩ := exists_ideal_testHom_comp_eq_iff p p'
  have h0 := (hJ R (𝟙 R)).2 fun a ha => RingHom.mem_ker.2 (hinj
    ((RingHom.mem_ker.1 ((hJ S h).1 e ha)).trans (map_zero h.hom).symm))
  simpa [PuncturedDiscData.testHom_id] using h0

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [IsAlgClosed k] [CharZero k] in
/-- A point extends to an algebraically closed field. -/
theorem exists_squareRoot_extension {Y : ClassicalPrestack k} (y : Y.obj)
    (hy : IsField (Y.p.obj y)) :
    ∃ (x : Y.obj) (_ : y ⟶ x),
      IsField (Y.p.obj x) ∧ ∀ c : Y.p.obj x, IsUnit c → IsSquare c := by
  let _ := hy.toField
  obtain ⟨x, χ, hχ⟩ := Y.exists_lift y (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k (Y.p.obj y) (AlgebraicClosure (Y.p.obj y))))
  have key : ∀ A : CommAlgCat.{u} k, A = CommAlgCat.of k (AlgebraicClosure (Y.p.obj y)) →
      IsField A ∧ ∀ c : A, IsUnit c → IsSquare c := by
    rintro _ rfl
    exact ⟨Field.toIsField (AlgebraicClosure (Y.p.obj y)),
      fun c _ => IsAlgClosed.exists_eq_mul_self (c : AlgebraicClosure (Y.p.obj y))⟩
  exact ⟨x, χ, key _ (@IsHomLift.codomain_eq _ _ _ _ Y.p _ _ _ _ _ χ hχ)⟩

variable {n : ℕ} (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Field points of the Grassmannian have models of finite type**, after an extension. -/
theorem exists_model_grassmannianRoots (y : (grassmannianGerbe k H X n).obj)
    (hy : IsField ((grassmannianGerbe k H X n).p.obj y)) :
    ∃ (a x : (grassmannianGerbe k H X n).obj) (φ : a ⟶ x) (_ : y ⟶ x),
      Algebra.FiniteType k ((grassmannianGerbe k H X n).p.obj a) ∧
        IsField ((grassmannianGerbe k H X n).p.obj x) ∧
          Function.Injective ((grassmannianGerbe k H X n).p.map φ).hom := by
  obtain ⟨x, χ, hx, hsq⟩ := exists_squareRoot_extension y hy
  obtain ⟨a, φ, ha, hφ⟩ := GrassmannianModels.exists_point_model hH x.obj hx hsq
  exact ⟨⟨a, Grassmannian.hasBaseChanges_point hH a⟩, x, ObjectProperty.homMk φ, χ, ha, hx, hφ⟩

include hH in
/-- **Field points of the affine Grassmannian at a rational point have models of finite type**,
after an extension. -/
theorem exists_model_grassmannianFibre (x₀ : testScheme (CommAlgCat.of k k) ⟶ X)
    (y : (grassmannianGerbeAt (H := H) x₀).obj)
    (hy : IsField ((grassmannianGerbeAt (H := H) x₀).p.obj y)) :
    ∃ (a x : (grassmannianGerbeAt (H := H) x₀).obj) (φ : a ⟶ x) (_ : y ⟶ x),
      Algebra.FiniteType k ((grassmannianGerbeAt (H := H) x₀).p.obj a) ∧
        IsField ((grassmannianGerbeAt (H := H) x₀).p.obj x) ∧
          Function.Injective ((grassmannianGerbeAt (H := H) x₀).p.map φ).hom := by
  obtain ⟨x, χ, hx, hsq⟩ := exists_squareRoot_extension y hy
  obtain ⟨a, φ, ha, hφ⟩ := GrassmannianModels.exists_point_model hH x.obj.obj hx hsq
  let a₀ : (grassmannianGerbe k H X 0).obj := ⟨a, Grassmannian.hasBaseChanges_point hH a⟩
  have hat : RootedGrassmannianPoint.IsAt x₀ a₀ := fun j => by
    obtain ⟨i, -, rfl⟩ := (UnitLocus.le_lift_eqToHom _ φ.operation_eq a.isHecke
      x.obj.obj.isHecke).2.2.2 (Set.mem_univ j)
    refine eq_of_testHom_comp_eq_of_injective φ.hom.chain.map hφ
      ((φ.hom.chain.points_eq i).symm.trans ((x.property i).trans ?_))
    rw [← Category.assoc, ← PuncturedDiscData.testHom_comp]
    exact congrArg (fun f => testHom f ≫ x₀) (CommAlgCat.hom_ext (Subsingleton.elim _ _))
  exact ⟨⟨a₀, hat⟩, x, ObjectProperty.homMk (ObjectProperty.homMk φ), χ, ha, hx, hφ⟩

end LanglandsTheory

end
