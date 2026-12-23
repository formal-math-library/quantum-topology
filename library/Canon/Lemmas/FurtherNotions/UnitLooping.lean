/-
The looping of a symmetric monoidal higher category at a unit object.
-/
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherCat.LoopToRelNatural
import Canon.FurtherNotions.UnitEndomorphisms

/-!
# The looping at a unit object

The value at `⟨0⟩` of a symmetric monoidal higher category `A` is contractible.  The images of one
of its objects are units of the values `A⟨m⟩`, and the loopings of the `A⟨m⟩` at these units form
the looping of `A`.

## Main results

* `FurtherNotions.exists_loopGamma_hom_closedCellsGamma`: this looping and `HigherCat.closedCellsGamma`,
  which chooses no unit object, are equivalent.
* `FurtherNotions.exists_loopGamma_hom_unitEndomorphisms`: this looping and `unitEndomorphisms` are
  equivalent.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace Opposite

namespace FurtherNotions

/-- The map from the loopings of the values `A⟨m⟩` at the images of an object `e` of `A⟨0⟩` to the
closed cells of these values. -/
noncomputable def loopToClosedCells (k : ℕ) {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) (e : (A.obj (0 : ℕ)).Obj) :
    loopGamma k A e ⟶ closedCellsGamma k A where
  app m := loopToRel k (A.map (SegalGamma.unitHom m)) e
  naturality m m' f := (loopToRel_comp_relLoopingMap k _ _ (𝟙 _) (A.map f)
    (by rw [← A.map_comp, Category.id_comp]; exact congrArg A.map (SegalGamma.hom_zero_ext _ _))
    rfl (objMap_map_gammaBase A e f)).symm

/-- This map is natural in `A`. -/
theorem loopToClosedCells_comp_closedCellsGammaMap (k : ℕ) {n : ℕ}
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (α : A ⟶ A') {e : (A.obj (0 : ℕ)).Obj}
    {e' : (A'.obj (0 : ℕ)).Obj} (h : objMap (α.app (0 : ℕ)) e = e') :
    loopToClosedCells k A e ≫ closedCellsGammaMap k α =
      loopGammaMap k α h ≫ loopToClosedCells k A' e' := by
  ext m : 2
  exact loopToRel_comp_relLoopingMap k _ _ (α.app (0 : ℕ)) (α.app m) (α.naturality _) h _

variable {n k : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + (k + 1))}

/-- For a symmetric monoidal `A` it is a weak equivalence in every level. -/
theorem isWeakEquivalence_loopToClosedCells (hA : IsSymmetricMonoidal A) (e : (A.obj (0 : ℕ)).Obj)
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((loopToClosedCells (k + 1) A e).app m).app K) :=
  have kA (m : SegalGamma) (M) : SSet.KanComplex ((A.obj m).obj M) :=
    (hA.1 m).1.kanComplex_obj (Fin.last _) M.unop
  isWeakEquivalence_loopToRel_app _ _ e (kA _) (kA _)
    (fun M => hA.isWeakEquivalence_toUnit_obj_zero M) K

/-- **No unit object has to be chosen.**  For a symmetric monoidal `A`, the loopings of the values
`A⟨m⟩` at the images of any object `e` of `A⟨0⟩` map to the closed cells of the values, naturally in
`Γ`, by a weak equivalence in every level. -/
theorem exists_loopGamma_hom_closedCellsGamma (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) : ∃ φ : loopGamma (k + 1) A e ⟶ closedCellsGamma (k + 1) A,
      ∀ m K, IsWeakEquivalence ((φ.app m).app K) :=
  ⟨loopToClosedCells (k + 1) A e, isWeakEquivalence_loopToClosedCells hA e⟩

/-- The looping of a symmetric monoidal `A` at its unit is that of its resolution. -/
theorem isWeakEquivalence_closedCellsGammaMap_resolutionUnit (hA : IsSymmetricMonoidal A)
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence
      (((closedCellsGammaMap (k + 1) (symmMonoidalFun.resolutionUnit A)).app m).app K) :=
  have kA (m : SegalGamma) (M) : SSet.KanComplex ((A.obj m).obj M) :=
    (hA.1 m).1.kanComplex_obj (Fin.last _) M.unop
  isWeakEquivalence_relLoopingMap_app (k + 1) _ _
    ((symmMonoidalFun.resolutionUnit A).naturality (SegalGamma.unitHom m)) (kA _) (kA _)
    (fun _ => symmMonoidalFun.kanComplex_resolution_obj_obj A _ _)
    (fun _ => symmMonoidalFun.kanComplex_resolution_obj_obj A _ _)
    (fun _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _)
    (fun _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _) K

/-- **The looping at a unit object.**  For a symmetric monoidal `A`, the loopings of the values
`A⟨m⟩` at the images of any object `e` of `A⟨0⟩` are equivalent to the looping of `A` at its unit,
naturally in `Γ`. -/
theorem exists_loopGamma_hom_unitEndomorphisms (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) : ∃ φ : loopGamma (k + 1) A e ⟶ unitEndomorphisms (k + 1) A,
      ∀ m K, IsWeakEquivalence ((φ.app m).app K) :=
  ⟨loopToClosedCells (k + 1) A e ≫ closedCellsGammaMap (k + 1) (symmMonoidalFun.resolutionUnit A),
    fun m K => (isWeakEquivalence_loopToClosedCells hA e m K).comp
      (isWeakEquivalence_closedCellsGammaMap_resolutionUnit hA m K)⟩

end FurtherNotions
