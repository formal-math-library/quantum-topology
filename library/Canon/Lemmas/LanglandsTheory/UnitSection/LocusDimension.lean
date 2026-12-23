import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitPoint
import Canon.Lemmas.LanglandsTheory.GrassmannianModels.Model
import Canon.Lemmas.LanglandsTheory.PushAmplitude.CurveFibre
import Canon.Lemmas.LanglandsTheory.UnitSection.Reach
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue

/-!
# Models in the unit locus have dimension at most one

The points of the unit locus of the Grassmannian of one point over a rational point of the curve
are all one point.  So a point of the unit locus over a domain of finite type with finite rational
fibres has finitely many rational points over each rational point of the curve: its dimension is at
most one, and zero where its label is constant.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.UnitSection.finite_rationalPoints_over`;
* `LanglandsTheory.UnitSection.ringKrullDim_le_one_of_mem_unitLocus`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat DerivedGeometry
  LanglandsStatement LanglandsStatement.FactorisationOperation

namespace LanglandsTheory.UnitSection

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

include hH in
/-- **Over one rational point of the curve** a point of the unit locus with finite rational fibres
has finitely many rational points. -/
theorem finite_rationalPoints_over {a : (grassmannianGerbe k H X 0).obj}
    (ha : a ∈ UnitLocus.unitLocus k H X 0) (hfin : HasFiniteRationalFibres _ a)
    (i : Label a.obj.point.chain.operation) (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    Finite {g : a.obj.point.chain.algebra →ₐ[k] k //
      testHom (CommAlgCat.ofHom g) ≫ a.obj.point.chain.points i = x} := by
  let Y := grassmannianGerbe k H X 0
  let b : Y.obj := ⟨unitPoint hH fun _ => x, Grassmannian.hasBaseChanges_point hH _⟩
  have := hfin b ⟨Iso.refl _⟩
  refine Finite.of_injective
    (β := {f : Y.p.obj a ⟶ Y.p.obj b // ∃ φ : a ⟶ b, Y.p.map φ = f})
    (fun g => ⟨(CommAlgCat.ofHom g.1 : Y.p.obj a ⟶ CommAlgCat.of k k), ?_⟩)
    fun g g' h => Subtype.ext (congrArg CommAlgCat.Hom.hom (congrArg Subtype.val h))
  obtain ⟨c, φ, hφ⟩ := Y.exists_lift a (CommAlgCat.ofHom g.1 : Y.p.obj a ⟶ CommAlgCat.of k k)
  have hc : Y.p.obj c = CommAlgCat.of k k :=
    @IsHomLift.codomain_eq _ _ _ _ Y.p _ _ _ _ (CommAlgCat.ofHom g.1) φ hφ
  have hmap : Y.p.map φ = CommAlgCat.ofHom g.1 ≫ eqToHom hc.symm := by
    exact (@IsHomLift.fac' _ _ _ _ Y.p _ _ _ _
      (CommAlgCat.ofHom g.1 : Y.p.obj a ⟶ CommAlgCat.of k k) φ hφ).trans (Category.id_comp _)
  have hsub : Subsingleton (Label a.obj.point.chain.operation) := by
    rw [a.obj.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  have hat : ∀ j, x = testHom (eqToHom hc) ≫ c.obj.point.chain.points j := fun j => by
    have hpts : c.obj.point.chain.points j =
        testHom (CommAlgCat.ofHom g.1 ≫ eqToHom hc.symm) ≫ a.obj.point.chain.points i :=
      (φ.hom.hom.chain.points_eq j).trans (congrArg₂ (fun m l => testHom m ≫
        a.obj.point.chain.points l) hmap (Subsingleton.elim _ i))
    refine g.2.symm.trans (Eq.symm ((congrArg (testHom (eqToHom hc) ≫ ·) hpts).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((PuncturedDiscData.testHom_comp _ _).symm.trans (congrArg testHom ?_))))))
    exact (Category.assoc _ _ _).trans ((congrArg (CommAlgCat.ofHom g.1 ≫ ·)
      (eqToHom_trans hc.symm hc)).trans (Category.comp_id _))
  have : IsLocalRing c.obj.point.chain.algebra :=
    (CommAlgCat.algEquivOfIso (eqToIso hc)).symm.toRingEquiv.isLocalRing
  have : IsLocalRing b.obj.point.chain.algebra := inferInstanceAs (IsLocalRing k)
  obtain ⟨ψ, hψ⟩ := Grassmannian.exists_hom_of_isTrivialModification hH
    (A := c.obj) (B := b.obj) (UnitLocus.IsTrivialModification.of_hom ha φ.hom)
    (isTrivialModification_unitPoint hH _)
    (fun t _ => IsAlgClosed.exists_eq_mul_self (k := k) t)
    (eqToHom hc) fun _ => hat _
  refine ⟨φ ≫ ObjectProperty.homMk ψ, ?_⟩
  refine (Y.p.map_comp φ _).trans ((congrArg₂ (· ≫ ·) hmap
    (show Y.p.map (ObjectProperty.homMk ψ : c ⟶ b) = eqToHom hc from hψ)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (CommAlgCat.ofHom g.1 ≫ ·)
    (eqToHom_trans hc.symm hc)).trans (Category.comp_id _))

include hH in
/-- A point of the unit locus over a domain of finite type with finite rational fibres and a
constant label has dimension zero. -/
theorem ringKrullDim_eq_zero_of_mem_unitLocus {a : (grassmannianGerbe k H X 0).obj}
    [IsDomain ((grassmannianGerbe k H X 0).p.obj a)]
    [Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a)]
    (ha : a ∈ UnitLocus.unitLocus k H X 0) (hfin : HasFiniteRationalFibres _ a)
    {x : testScheme (CommAlgCat.of k k) ⟶ X} (hx : RootedGrassmannianPoint.IsAt x a) :
    ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) = 0 := by
  have hlab : Nonempty (Label a.obj.point.chain.operation) := by
    rw [a.obj.operation_eq]
    exact ⟨(0 : Fin 1)⟩
  obtain ⟨i⟩ := hlab
  let A := a.obj.point.chain.algebra
  have : IsDomain A := ‹IsDomain ((grassmannianGerbe k H X 0).p.obj a)›
  have : Algebra.FiniteType k A :=
    ‹Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a)›
  have : Finite (A →ₐ[k] k) := by
    have := finite_rationalPoints_over hH ha hfin i x
    refine Finite.of_injective
      (β := {g : A →ₐ[k] k // testHom (CommAlgCat.ofHom g) ≫ a.obj.point.chain.points i = x})
      (fun g => ⟨g, ?_⟩) fun g g' h => congrArg Subtype.val h
    rw [hx i, ← Category.assoc, ← PuncturedDiscData.testHom_comp,
      show CommAlgCat.ofHom (Algebra.ofId k A) ≫ CommAlgCat.ofHom g = 𝟙 (CommAlgCat.of k k) from
        CommAlgCat.hom_ext (Subsingleton.elim _ _), PuncturedDiscData.testHom_id]
    exact Category.id_comp _
  exact ringKrullDim_eq_zero_of_finite (k := k) (R := A)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- A point under an injective map of algebras to one at a rational point is at that point. -/
theorem isAt_of_injective {a b : (grassmannianGerbe k H X 0).obj} (φ : a ⟶ b)
    (hφ : Function.Injective ((grassmannianGerbe k H X 0).p.map φ).hom)
    {x : testScheme (CommAlgCat.of k k) ⟶ X} (hx : RootedGrassmannianPoint.IsAt x b) :
    RootedGrassmannianPoint.IsAt x a := fun i => by
  have hsub : Subsingleton (Label a.obj.point.chain.operation) := by
    rw [a.obj.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  have hlab : Nonempty (Label b.obj.point.chain.operation) := by
    rw [b.obj.operation_eq]
    exact ⟨(0 : Fin 1)⟩
  obtain ⟨j⟩ := hlab
  refine eq_of_testHom_comp_eq_of_injective φ.hom.hom.chain.map hφ ?_
  rw [Subsingleton.elim i (labelMap φ.hom.hom.chain.operation j)]
  refine (φ.hom.hom.chain.points_eq j).symm.trans ((hx j).trans ?_)
  rw [← Category.assoc, ← PuncturedDiscData.testHom_comp]
  exact congrArg (fun f => testHom f ≫ x) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

include hH in
/-- **Models in the unit locus have dimension at most one**: a point of the unit locus over a
domain of finite type with finite rational fibres has dimension at most one. -/
theorem ringKrullDim_le_one_of_mem_unitLocus {a : (grassmannianGerbe k H X 0).obj}
    [IsDomain ((grassmannianGerbe k H X 0).p.obj a)]
    [Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a)]
    (ha : a ∈ UnitLocus.unitLocus k H X 0) (hfin : HasFiniteRationalFibres _ a) {e : ℕ}
    (he : ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) = e) : e ≤ 1 := by
  have hlab : Nonempty (Label a.obj.point.chain.operation) := by
    rw [a.obj.operation_eq]
    exact ⟨(0 : Fin 1)⟩
  obtain ⟨i⟩ := hlab
  have hsub : Subsingleton (Label a.obj.point.chain.operation) := by
    rw [a.obj.operation_eq]
    exact inferInstanceAs (Subsingleton (Fin 1))
  let A := a.obj.point.chain.algebra
  have : IsDomain A := ‹IsDomain ((grassmannianGerbe k H X 0).p.obj a)›
  have : Algebra.FiniteType k A :=
    ‹Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a)›
  let p := a.obj.point.chain.points i
  let ι := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (FractionRing A))
  by_cases hconst : ∃ x : testScheme (CommAlgCat.of k k) ⟶ X,
      testHom ι ≫ p = testHom (CommAlgCat.ofHom (Algebra.ofId k (FractionRing A))) ≫ x
  · obtain ⟨x, hx⟩ := hconst
    have hat : RootedGrassmannianPoint.IsAt x a := fun j => by
      rw [Subsingleton.elim j i]
      refine eq_of_testHom_comp_eq_of_injective ι (IsFractionRing.injective A (FractionRing A))
        (hx.trans ?_)
      rw [← Category.assoc, ← PuncturedDiscData.testHom_comp]
      exact congrArg (fun f => testHom f ≫ x) (CommAlgCat.hom_ext (Subsingleton.elim _ _))
    have := he.symm.trans (ringKrullDim_eq_zero_of_mem_unitLocus hH ha hfin hat)
    exact le_trans (by exact_mod_cast this.le) zero_le_one
  · obtain ⟨B, ι, x, m, _, _, -, hle, hB, hι, hinj⟩ := exists_rational_fibre p
      (fun x hx => hconst ⟨x, hx⟩) one_ne_zero (A := A) he
    have : Finite (B →ₐ[k] k) := by
      have := finite_rationalPoints_over hH ha hfin i x
      refine Finite.of_injective
        (β := {g : A →ₐ[k] k // testHom (CommAlgCat.ofHom g) ≫ p = x})
        (fun z => ⟨z.comp ι.hom, ?_⟩) fun z z' h => congrArg CommAlgCat.Hom.hom
          (hinj (CommAlgCat.ofHom z) (CommAlgCat.ofHom z')
            (CommAlgCat.hom_ext (congrArg Subtype.val h)))
      rw [show CommAlgCat.ofHom (z.comp ι.hom) = ι ≫ CommAlgCat.ofHom z from rfl,
        PuncturedDiscData.testHom_comp, Category.assoc, hι, ← Category.assoc,
        ← PuncturedDiscData.testHom_comp,
        show CommAlgCat.ofHom (Algebra.ofId k B) ≫ CommAlgCat.ofHom z = 𝟙 (CommAlgCat.of k k) from
          CommAlgCat.hom_ext (Subsingleton.elim _ _), PuncturedDiscData.testHom_id]
      exact Category.id_comp _
    have h0 : m = 0 := by exact_mod_cast hB.symm.trans (ringKrullDim_eq_zero_of_finite (k := k))
    omega

end LanglandsTheory.UnitSection

end
