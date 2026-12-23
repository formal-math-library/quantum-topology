import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# Suspensions in the derived infinity-category

The suspension of an object of the derived infinity-category has the shifted complex.  So an object
whose complex is, in the derived category, the shift by `n` of another one is obtained from it by
`n` suspensions.

See more: Lurie, *Higher algebra*, Section 1.3.2.

## Main results

* `FurtherTheory.DerivedInfinityCategory.exists_isSuspension_derived_iso`
* `FurtherTheory.DerivedInfinityCategory.isShift_of_derived_iso`
-/

universe w' v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory CartesianMonoidalCategory EnrichedDGCategory ZeroObject InfinityCat
  InfinityCat.DerivedHo

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w'} A]

/-- Objects with complexes isomorphic in the derived category are isomorphic. -/
theorem nonempty_hoObj_iso_of_derived_iso {x y : (derivedInfinityCategory A) _⦋0⦌}
    (e : DerivedCategory.Q.obj (complexOf x) ≅ DerivedCategory.Q.obj (complexOf y)) :
    Nonempty (hoObj x ≅ hoObj y) :=
  ⟨(toDerived A).preimageIso (toDerivedObjIso x ≪≫ e ≪≫ (toDerivedObjIso y).symm)⟩

/-- The complex of a zero object is zero in the derived category. -/
theorem isZero_Q_obj_complexOf {o : (derivedInfinityCategory A) _⦋0⦌}
    (ho : IsZeroVertex (derivedInfinityCategory A) o) :
    IsZero (DerivedCategory.Q.obj (complexOf o)) := by
  have := quasicategory_derivedInfinityCategory A
  refine IsZero.of_iso ?_ (toDerivedObjIso o).symm
  rw [IsZero.iff_id_eq_zero]
  obtain ⟨f, hf⟩ := (toDerived A).map_surjective
    (0 : (toDerived A).obj (hoObj o) ⟶ (toDerived A).obj (hoObj o))
  refine ((toDerived A).map_id (hoObj o)).symm.trans (Eq.trans ?_ hf)
  exact congrArg (toDerived A).map ((isZero_hoObj ho).eq_of_src (𝟙 (hoObj o)) f)

/-- **Every object has a suspension whose complex is the shift by one.** -/
theorem exists_isSuspension_derived_iso (x : (derivedInfinityCategory A) _⦋0⦌) :
    ∃ y, InfinityCat.IsSuspension (derivedInfinityCategory A) x y ∧
      Nonempty (DerivedCategory.Q.obj (complexOf y) ≅
        (DerivedCategory.Q.obj (complexOf x))⟦(1 : ℤ)⟧) := by
  have := quasicategory_derivedInfinityCategory A
  obtain ⟨o, ho⟩ := (isStableCategory_derivedInfinityCategory A).exists_zero
  obtain ⟨g⟩ := ((isStronglyFinal_iff_isHomTerminal o).2 ho.2).nonempty_edge x
  obtain ⟨φ, hφ⟩ := exists_eq_chainEdge g
  obtain ⟨z, htop, h₀₁, hpo, -, hcorner⟩ := exists_cofibreSquare g φ hφ
  have hx : z.app _ (unitSquareVertex 0 0) = x :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans
      ((congrArg _ htop).trans g.src_eq)
  have ho' : z.app _ (unitSquareVertex 1 0) = o :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans
      ((congrArg _ htop).trans g.tgt_eq)
  refine ⟨_, hx ▸ isSuspension_of_square z h₀₁ (ho'.symm ▸ ho) hpo, ?_⟩
  let K : CochainComplex A ℤ := reindexUp A (ofUp 0)
  let a := CochainComplex.spanApex.homotopyEquivCone φ (0 : complexOf x ⟶ K)
  have : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A _).map a.hom)) :=
    have : IsIso ((HomotopyCategory.quotient A _).map a.hom) :=
      (HomotopyCategory.isoOfHomotopyEquiv a).isIso_hom
    inferInstance
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ)
  have hT : IsIso T.mor₃ := (Triangle.isZero₂_iff_isIso₃ T
    (DerivedCategory.mappingCone_triangle_distinguished φ)).1 (isZero_Q_obj_complexOf ho)
  exact ⟨DerivedCategory.Q.mapIso (eqToIso (congrArg (reindexUp A) hcorner) ≪≫ upIso _) ≪≫
    ((DerivedCategory.quotientCompQhIso A).app _).symm ≪≫
    (asIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient A _).map a.hom))).symm ≪≫
    (DerivedCategory.quotientCompQhIso A).app _ ≪≫
    DerivedCategory.Q.mapIso (mappingConeLiftIso φ (-0)
      ((isZero_zero (CochainComplex A ℤ)).of_iso (upIso 0))) ≪≫
    @asIso _ _ _ _ T.mor₃ hT⟩

/-- An object whose complex is the iterated shift is an iterated suspension. -/
theorem isIteratedSuspension_of_derived_iso (m : ℕ) {x y : (derivedInfinityCategory A) _⦋0⦌}
    (e : DerivedCategory.Q.obj (complexOf y) ≅
      (DerivedCategory.Q.obj (complexOf x))⟦(m : ℤ)⟧) :
    IsIteratedSuspension (derivedInfinityCategory A) m x y := by
  induction m generalizing x with
  | zero => exact nonempty_hoObj_iso_of_derived_iso (e ≪≫ (shiftFunctorZero _ ℤ).app _).symm
  | succ m ih =>
    obtain ⟨z, hz, ⟨i⟩⟩ := exists_isSuspension_derived_iso x
    exact ⟨z, hz, ih (e ≪≫ (shiftFunctorAdd' (DerivedCategory A) (1 : ℤ) (m : ℤ) _
      (by push_cast; ring)).app _ ≪≫ (shiftFunctor _ (m : ℤ)).mapIso i.symm)⟩

/-- **An object whose complex is the shift by `n` is the shift by `n`.** -/
theorem isShift_of_derived_iso {n : ℤ} {x y : (derivedInfinityCategory A) _⦋0⦌}
    (e : DerivedCategory.Q.obj (complexOf y) ≅ (DerivedCategory.Q.obj (complexOf x))⟦n⟧) :
    IsShift (derivedInfinityCategory A) n x y := by
  match n with
  | .ofNat m => exact isIteratedSuspension_of_derived_iso m e
  | .negSucc m =>
    exact isIteratedSuspension_of_derived_iso (m + 1)
      (((shiftFunctorCompIsoId (DerivedCategory A) (Int.negSucc m) ((m + 1 : ℕ) : ℤ)
        (by omega)).app _).symm ≪≫ (shiftFunctor _ ((m + 1 : ℕ) : ℤ)).mapIso e.symm)

end FurtherTheory.DerivedInfinityCategory

end
