import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Base change of a split structure sheaf

In a square of monoidal left adjoints whose exchange map at the unit object is invertible, a
splitting of the unit `𝟙 ⟶ R 𝟙` of one side gives a splitting of the unit `𝟙 ⟶ R' 𝟙` of the
other, with quotient the image of the quotient.  So the structure sheaf of a product with a derived
point splits as that of the point does.

## Main results

* `IntegralTransform.map_unit_comp_exchangeMap`: the exchange map carries unit to unit.
* `IntegralTransform.exists_splitting_ε_of_baseChange`: the splitting of the other side.
* `IntegralTransform.tensorLeftEquivalence`: tensoring with an invertible object.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal

noncomputable section

namespace IntegralTransform

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A' : Type u₃} [Category.{v₃} A'] {B' : Type u₄} [Category.{v₄} B']
  {P : A ⥤ B} {Q : A ⥤ A'} {P' : A' ⥤ B'} {Q' : B ⥤ B'} {R : B ⥤ A} {R' : B' ⥤ A'}
  (adjP : P ⊣ R) (adjP' : P' ⊣ R') (e : Q ⋙ P' ⟶ P ⋙ Q')

/-- The exchange map carries the unit of the first adjunction to that of the second. -/
theorem map_unit_comp_exchangeMap (X : A) :
    Q.map (adjP.unit.app X) ≫ Adjunction.exchangeMap adjP adjP' e (P.obj X) =
      adjP'.unit.app (Q.obj X) ≫ R'.map (e.app X) := by
  have h := e.naturality (adjP.unit.app X)
  simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map] at h ⊢
  rw [Adjunction.exchangeMap, adjP'.homEquiv_unit, ← adjP'.unit_naturality_assoc, ← R'.map_comp]
  simp [reassoc_of% h, ← Q'.map_comp]

variable [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  [P.Monoidal] [Q.Monoidal] [P'.Monoidal] [R.LaxMonoidal] [R'.LaxMonoidal]
  [adjP.IsMonoidal] [adjP'.IsMonoidal]

/-- **Base change of a split structure sheaf**: if the square commutes and its exchange map at
the unit object is invertible, the image of a splitting of `𝟙 ⟶ R 𝟙` is one of `𝟙 ⟶ R' 𝟙`. -/
theorem exists_splitting_ε_of_baseChange [Preadditive A] [Preadditive A'] [Q.Additive]
    [IsIso e] [IsIso (Adjunction.exchangeMap adjP adjP' e (𝟙_ B))]
    {L : A} (p : R.obj (𝟙_ B) ⟶ L) (w : ε R ≫ p = 0)
    (S : (ShortComplex.mk _ _ w).Splitting) :
    ∃ (p' : R'.obj (𝟙_ B') ⟶ Q.obj L) (w' : ε R' ≫ p' = 0),
      Nonempty (ShortComplex.mk _ _ w').Splitting := by
  let ex := Adjunction.exchangeMap adjP adjP' e (𝟙_ B)
  let c : 𝟙_ A' ≅ Q.obj (𝟙_ A) := Functor.Monoidal.εIso Q
  let m : 𝟙_ B' ≅ Q'.obj (𝟙_ B) := (Functor.Monoidal.εIso P').trans
    (P'.mapIso c ≪≫ asIso (e.app (𝟙_ A)) ≪≫ Q'.mapIso (Functor.Monoidal.εIso P).symm)
  let φ : R'.obj (𝟙_ B') ≅ Q.obj (R.obj (𝟙_ B)) := R'.mapIso m ≪≫ (asIso ex).symm
  have hε : ε R' ≫ φ.hom = c.hom ≫ Q.map (ε R) := by
    have hP : ε R = adjP.unit.app (𝟙_ A) ≫ R.map (Functor.OplaxMonoidal.η P) :=
      (adjP.unit_app_unit_comp_map_η).symm
    have hP' : ε R' = adjP'.unit.app (𝟙_ A') ≫ R'.map (Functor.OplaxMonoidal.η P') :=
      (adjP'.unit_app_unit_comp_map_η).symm
    have hu : Q.map (ε R) ≫ ex =
        adjP'.unit.app (Q.obj (𝟙_ A)) ≫
          R'.map (e.app (𝟙_ A) ≫ Q'.map (Functor.OplaxMonoidal.η P)) := by
      rw [hP, Q.map_comp, Category.assoc, Adjunction.exchangeMap_naturality,
        reassoc_of% map_unit_comp_exchangeMap adjP adjP' e (𝟙_ A), R'.map_comp]
    rw [show φ.hom = R'.map m.hom ≫ inv ex from rfl, ← Category.assoc, IsIso.comp_inv_eq,
      Category.assoc, hu, ← adjP'.unit_naturality_assoc, hP', Category.assoc, ← R'.map_comp,
      ← R'.map_comp]
    congr 2
    simp [m, c]
  have w' : ε R' ≫ φ.hom ≫ Q.map p = 0 := by
    rw [reassoc_of% hε, ← Q.map_comp, w, Q.map_zero, comp_zero]
  refine ⟨φ.hom ≫ Q.map p, w', ⟨(S.map Q).ofIso
    (ShortComplex.isoMk c.symm φ.symm (Iso.refl _) ?_ ?_)⟩⟩
  · show c.inv ≫ ε R' = Q.map (ε R) ≫ φ.inv
    rw [Iso.eq_comp_inv, Category.assoc, hε, Iso.inv_hom_id_assoc]
  · show φ.inv ≫ φ.hom ≫ Q.map p = Q.map p ≫ 𝟙 _
    rw [Iso.inv_hom_id_assoc, Category.comp_id]

omit [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B'] in
/-- Tensoring on the left with an invertible object, with inverse tensoring with an inverse
object, as an equivalence. -/
def tensorLeftEquivalence {L L' : A} (i : L' ⊗ L ≅ 𝟙_ A) (j : L ⊗ L' ≅ 𝟙_ A) : A ≌ A :=
  CategoryTheory.Equivalence.mk (tensorLeft L) (tensorLeft L')
    ((leftUnitorNatIso A).symm ≪≫ (tensoringLeft A).mapIso i.symm ≪≫ tensorLeftTensor L' L)
    ((tensorLeftTensor L L').symm ≪≫ (tensoringLeft A).mapIso j ≪≫ leftUnitorNatIso A)

end IntegralTransform
