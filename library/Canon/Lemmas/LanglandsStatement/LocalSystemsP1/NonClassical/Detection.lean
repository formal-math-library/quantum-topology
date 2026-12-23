/-
Families of points of the affine line and their images under polynomial maps.
-/
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ClassesProduct
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.NonClassical.AffineLine
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.NonClassical.TorusAlgebra
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.NonClassical.TorusClass

/-!
# Families of maps out of the resolution of the polynomials

A family of cycles of degree zero is a family of maps out of the resolution of `k[X]`, and
composition with the map of a polynomial applies the polynomial to it. So the family of the two
cycles of a torus algebra is not sent to the null class by a nonzero multiple of the square, and
its vertices factor through the origin.

## Main results

* `NonClassicalClause.exists_detectingFamily`
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory DerivedGeometry CoherentNerve
  Polynomial

noncomputable section

namespace LanglandsStatement.LocalSystemsP1.NonClassicalClause

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The map out of the polynomials in degree zero sending the variable to a cycle. -/
abbrev valueHom {T : CommDGAlgCat.{u} k} (z : CommDGAlgCat.zeroCycles T) :
    (degreeZeroAlgebras k).obj (polynomialAlgebra k) ⟶ T :=
  CommDGAlgCat.ofZeroCyclesHom (C := k[X]) (aeval (R := k) z)

omit [Algebra ℚ k] in
/-- Maps out of the polynomials in degree zero agree if they agree on the variable. -/
theorem degreeZero_hom_ext {T : CommDGAlgCat.{u} k}
    {f g : (degreeZeroAlgebras k).obj (polynomialAlgebra k) ⟶ T}
    (h : f.hom.toAlgHom (X : k[X]) = g.hom.toAlgHom (X : k[X])) : f = g :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (Polynomial.algHom_ext h))

omit [Algebra ℚ k] in
/-- The value at the variable. -/
theorem valueHom_X {T : CommDGAlgCat.{u} k} (z : CommDGAlgCat.zeroCycles T) :
    (valueHom z).hom.toAlgHom (X : k[X]) = z.1 :=
  congrArg Subtype.val (aeval_X (R := k) z)

variable {R : (semifreeAlgebras k).Obj} {Y : SSet.{u}}

/-- The family of maps out of the resolution of the polynomials of a family of cycles. -/
def pointFamily (v : Y ⟶ cycleSpace R.1) :
    Y ⟶ sHom (resolvedObj k (polynomialAlgebra k)) R where
  app d := ↾fun y => (mapsUnderFormsEquiv (resolvedObj k (polynomialAlgebra k)).1 R.1 d).symm
    (resolutionProj _ ≫ valueHom (v.app d y : CommDGAlgCat.zeroCycles ((tensorForms R.1).obj d)))
  naturality d d' θ := by
    ext y
    apply (mapsUnderFormsEquiv (resolvedObj k (polynomialAlgebra k)).1 R.1 d').injective
    refine ((mapsUnderFormsEquiv _ R.1 d').apply_symm_apply _).trans (Eq.symm ?_)
    refine (mapsUnderFormsEquiv_map θ _).trans ?_
    refine ((congrArg (· ≫ _) ((mapsUnderFormsEquiv _ R.1 d).apply_symm_apply _)).trans
      (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) (degreeZero_hom_ext ?_))
    refine Eq.trans ?_ (valueHom_X _).symm
    refine (congrArg ((tensorForms R.1).map θ).hom.toAlgHom (valueHom_X _)).trans ?_
    exact congrArg Subtype.val (NatTrans.naturality_apply v θ y).symm

theorem mapsUnderFormsEquiv_pointFamily (v : Y ⟶ cycleSpace R.1) (d : SimplexCategoryᵒᵖ)
    (y : Y.obj d) :
    mapsUnderFormsEquiv (resolvedObj k (polynomialAlgebra k)).1 R.1 d
        ((pointFamily v).app d y) =
      resolutionProj _ ≫
        valueHom (v.app d y : CommDGAlgCat.zeroCycles ((tensorForms R.1).obj d)) :=
  (mapsUnderFormsEquiv _ R.1 d).apply_symm_apply _

/-- Composition with the map of a polynomial applies it to the cycles. -/
theorem pointFamily_sPrecomp (v : Y ⟶ cycleSpace R.1) (p : k[X])
    (v' : Y ⟶ cycleSpace R.1)
    (hv : ∀ d y, (valueHom (T := (tensorForms R.1).obj d) (v.app d y)).hom.toAlgHom p =
      cycleVal R.1 (v'.app d y)) :
    pointFamily v ≫ sPrecomp
        ((resolvedSemifree k).map (evaluationHom (R := polynomialAlgebra k) p)) R =
      pointFamily v' := by
  ext d y
  apply (mapsUnderFormsEquiv (resolvedObj k (polynomialAlgebra k)).1 R.1 d).injective
  let g : (resolvedObj k (polynomialAlgebra k)).1 ⟶ (resolvedObj k (polynomialAlgebra k)).1 :=
    resolutionMap ((degreeZeroAlgebras k).map (evaluationHom (R := polynomialAlgebra k) p))
  refine (congrArg (fun f => mapsUnderFormsEquiv (resolvedObj k (polynomialAlgebra k)).1 R.1 d
    (f.app d ((pointFamily v).app d y))) (sPrecomp_homOfMap g R)).trans ?_
  refine (mapsUnderFormsEquiv_mapsPrecomp R.1 g d _).trans ?_
  refine (congrArg (g ≫ ·) (mapsUnderFormsEquiv_pointFamily v d y)).trans ?_
  refine Eq.trans ?_ (mapsUnderFormsEquiv_pointFamily v' d y).symm
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (resolutionMap_proj _)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (degreeZero_hom_ext ?_))))
  refine Eq.trans ?_ (valueHom_X _).symm
  refine (congrArg (valueHom _).hom.toAlgHom
    ((evaluationHom_apply (R := polynomialAlgebra k) p X).trans (aeval_X (R := k) p))).trans ?_
  exact hv d y

/-- The cycles of a family are recovered from its maps. -/
theorem classOf_eq_of_classOf_pointFamily {v v' : Y ⟶ cycleSpace R.1}
    (h : classOf Y (pointFamily v) = classOf Y (pointFamily v')) :
    classOf Y v = classOf Y v' := by
  let A := (degreeZeroAlgebras k).obj (polynomialAlgebra k)
  obtain ⟨x, hx, hdx, hxp⟩ := exists_cycle_resolutionProj A
    (fun m hm a ha => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k)
      (A := (polynomialAlgebra k : Type u)) hm.ne ha)
    (a := (X : k[X])) (CommDGAlgCat.mem_degreeZeroDeg_zero (X : k[X])) rfl
  let ev : sHom (resolvedObj k (polynomialAlgebra k)) R ⟶ cycleSpace R.1 :=
    { app := fun d => ↾fun φ => mkCycle R.1 (d := d)
        ((mapsUnderFormsEquiv (resolvedObj k (polynomialAlgebra k)).1 R.1 d φ).hom.toAlgHom x)
        ((mapsUnderFormsEquiv _ R.1 d φ).hom.map_mem hx)
        (((mapsUnderFormsEquiv _ R.1 d φ).hom.map_d x).symm.trans
          ((congrArg _ hdx).trans (map_zero _)))
      naturality := fun d d' θ => by
        ext φ
        refine cycle_ext R.1 ?_
        exact congrArg (fun f => f.hom.toAlgHom x) (mapsUnderFormsEquiv_map θ φ) }
  have hev : ∀ w : Y ⟶ cycleSpace R.1, pointFamily w ≫ ev = w := fun w => by
    ext d y
    refine cycle_ext R.1 ?_
    refine (congrArg (fun f => f.hom.toAlgHom x) (mapsUnderFormsEquiv_pointFamily w d y)).trans ?_
    exact (congrArg (valueHom _).hom.toAlgHom hxp).trans (valueHom_X _)
  have := congrArg (classMap Y ev) h
  rwa [classMap_classOf, classMap_classOf, hev, hev] at this

variable (k) in
/-- A family of maps out of the resolution of the polynomials, with vertices through the origin,
on which the nonzero multiples of the square differ from zero. -/
theorem exists_detectingFamily :
    ∃ (R : (semifreeAlgebras k).Obj)
      (a : cocycleSpace (k × k) ⟶ sHom (resolvedObj k (polynomialAlgebra k)) R),
      (∃ ρ : resolvedObj k (CommAlgCat.of k k) ⟶ R, ∀ t : (cocycleSpace (k × k)) _⦋0⦌,
        a.app (op ⦋0⦌) t = homEquiv' _ _
          ((resolvedSemifree k).map (evaluationHom (R := CommAlgCat.of k k) 0) ≫ ρ)) ∧
      ∀ c : k, -2 * c ≠ 0 →
        classOf _ (a ≫ sPrecomp ((resolvedSemifree k).map
            (evaluationHom (R := polynomialAlgebra k) (C c * X ^ 2))) R) ≠
          classOf _ (a ≫ sPrecomp ((resolvedSemifree k).map
            (evaluationHom (R := polynomialAlgebra k) (C (0 : k) * X ^ 2))) R) := by
  obtain ⟨S, e₁, e₂, hS, he₁, hd₁, he₂, hd₂, hne⟩ := exists_torusAlgebra k
  let R : (semifreeAlgebras k).Obj := ⟨S, hS⟩
  let v : cocycleSpace (k × k) ⟶ cycleSpace R.1 := torusFamily he₁ hd₁ he₂ hd₂
  refine ⟨R, pointFamily v, ⟨homOfMap (X := resolvedObj k (CommAlgCat.of k k)) (Y := R)
    (resolutionProj _ ≫ CommDGAlgCat.ofZeroCyclesHom (C := k)
      (Algebra.ofId k (CommDGAlgCat.zeroCycles R.1))), fun t => ?_⟩, fun c hc h => ?_⟩
  · apply (mapsUnderFormsEquiv (resolvedObj k (polynomialAlgebra k)).1 R.1 (op ⦋0⦌)).injective
    refine (mapsUnderFormsEquiv_pointFamily v _ t).trans (Eq.symm ?_)
    refine (congrArg (fun f => mapsUnderFormsEquiv (resolvedObj k (polynomialAlgebra k)).1 R.1
      (op ⦋0⦌) (homEquiv' _ _ f)) (homOfMap_comp (X := resolvedObj k (polynomialAlgebra k))
        (Y := resolvedObj k (CommAlgCat.of k k)) (Z := R) _ _).symm).trans ?_
    refine (mapsUnderFormsEquiv_homOfMap _).trans ?_
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (resolutionMap_proj _)).trans (Category.assoc _ _ _)))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (degreeZero_hom_ext ?_)))
    refine Eq.trans ?_ (valueHom_X _).symm
    have h₀ : cycleVal S (v.app (op ⦋0⦌) t) = 0 := by
      have ht : ∀ j, t.1 0 j = 0 := fun j => by
        rw [show j = 0 from Subsingleton.elim (α := Fin 1) _ _]
        exact left_eq_add.1 (t.2 0 0 0)
      refine (cycleVal_torusFamily he₁ hd₁ he₂ hd₂ t).trans ?_
      simp [ht, vertexForm, formTerm_zero]
    refine Eq.trans ?_ h₀.symm
    let f : k →ₐ[k] ((tensorForms R.1).obj (op ⦋0⦌)).obj.carrier :=
      (constants R.1 (op ⦋0⦌)).hom.toAlgHom.comp
        ((CommDGAlgCat.zeroCycles R.1).val.comp (Algebra.ofId k _))
    exact (congrArg f (aeval_X (R := k) (0 : k))).trans (map_zero f)
  · have hp : ∀ c : k, pointFamily v ≫ sPrecomp ((resolvedSemifree k).map
        (evaluationHom (R := polynomialAlgebra k) (C c * X ^ 2))) R =
          pointFamily (v ≫ scaledSquare c) := fun c =>
      pointFamily_sPrecomp v _ _ fun d y => by
        let z := v.app d y
        let f : k[X] →ₐ[k] ((tensorForms R.1).obj d).obj.carrier :=
          (valueHom (T := (tensorForms R.1).obj d) z).hom.toAlgHom
        have hX : f X = cycleVal R.1 z := valueHom_X _
        refine Eq.trans ?_ (cycleVal_scaledSquare c z).symm
        show f (C c * X ^ 2) = _
        rw [← Polynomial.smul_eq_C_mul, map_smul, pow_two, map_mul, hX]
    exact classOf_torusFamily_scaledSquare_ne he₁ hd₁ he₂ hd₂ (hne _ hc)
      (classOf_eq_of_classOf_pointFamily (R := R) ((congrArg (classOf _) (hp c)).symm.trans
        (h.trans (congrArg (classOf _) (hp 0)))))

end LanglandsStatement.LocalSystemsP1.NonClassicalClause

end
