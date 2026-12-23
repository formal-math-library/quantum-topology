import Canon.Lemmas.InfinityCat.CoherentTransformation

/-!
# Transformations to a simplicial endofunctor made stationary

Let `η X : X ⟶ F X` be a natural family of morphisms to a simplicial endofunctor `F`.  Changing
`F` by isomorphisms at the objects where `η` is invertible gives an endofunctor with a natural
family that is the identity there, so its homotopy of coherent nerves is constant on every
simplex all whose vertices are such objects.

## Main definitions and results

* `CoherentNerve.stationaryFunctor`, `CoherentNerve.stationaryUnit`.
* `CoherentNerve.transformation_stationaryUnit_app`: the homotopy is stationary.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Composition with the constant simplex at an equality changes nothing on the left. -/
theorem sigma_eqToHom_sComp {X X' Y : C} (h : X = X') {d : SimplexCategoryᵒᵖ}
    (x : (sHom X' Y).obj d) :
    (⟨X, Y, sComp (constSimplex (eqToHom h) d) x⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X', Y, x⟩ := by
  subst h
  rw [eqToHom_refl, constSimplex_id, sId_comp]

/-- Composition with the constant simplex at an equality changes nothing on the right. -/
theorem sigma_sComp_eqToHom {X Y Y' : C} (h : Y = Y') {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) :
    (⟨X, Y', sComp x (constSimplex (eqToHom h) d)⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X, Y, x⟩ := by
  subst h
  rw [eqToHom_refl, constSimplex_id, sComp_id]

variable {F : EnrichedFunctor SSet.{v} C C}
  (η : ∀ X : C, (EnrichedFunctor.id SSet.{v} C).obj X ⟶ F.obj X)

open Classical in
/-- The object itself where the morphism is invertible, its image elsewhere. -/
def stationaryObj (X : C) : C :=
  if IsIso (η X) then X else F.obj X

open Classical in
/-- The comparison of the image with the stationary object. -/
def stationaryIso (X : C) : F.obj X ≅ stationaryObj η X :=
  if h : IsIso (η X) then (@asIso _ _ _ _ (η X) h).symm ≪≫ eqToIso (if_pos h).symm
  else eqToIso (if_neg h).symm

/-- The endofunctor changed by isomorphisms so as to fix the objects where `η` is invertible. -/
def stationaryFunctor : EnrichedFunctor SSet.{v} C C where
  obj := stationaryObj η
  map X Y :=
    { app := fun d => ↾fun x => sComp (constSimplex (stationaryIso η X).inv d)
        (sComp ((F.map X Y).app d x) (constSimplex (stationaryIso η Y).hom d))
      naturality := fun d d' θ => by
        ext x
        change sComp (constSimplex _ d') (sComp ((F.map X Y).app d' ((sHom X Y).map θ x))
          (constSimplex _ d')) = (sHom _ _).map θ (sComp _ (sComp _ _))
        rw [sComp_map, sComp_map, map_constSimplex, map_constSimplex, NatTrans.naturality_apply] }
  map_id X := by
    ext d ⟨⟩
    change sComp _ (sComp ((F.map X X).app d (sId X d)) _) = sId _ d
    rw [show (F.map X X).app d (sId X d) = sId _ d from
      congrArg (fun φ => φ.app d PUnit.unit) (F.map_id X), sId_comp, sComp_constSimplex,
      Iso.inv_hom_id, constSimplex_id]
  map_comp X Y Z := by
    ext d ⟨x, y⟩
    change sComp _ (sComp ((F.map X Z).app d (sComp x y)) _) = sComp (sComp _ _) (sComp _ _)
    rw [map_app_sComp, sComp_assoc, sComp_assoc, sComp_assoc,
      ← sComp_assoc (constSimplex (stationaryIso η Y).hom d), sComp_constSimplex, Iso.hom_inv_id,
      constSimplex_id, sId_comp]
    rfl

/-- The natural family to the changed endofunctor. -/
def stationaryUnit (X : C) :
    (EnrichedFunctor.id SSet.{v} C).obj X ⟶ (stationaryFunctor η).obj X :=
  η X ≫ (stationaryIso η X).hom

/-- The changed family is natural. -/
theorem isNatural_stationaryUnit (hη : IsNatural η) : IsNatural (stationaryUnit η) := by
  intro X Y d x
  have key : ∀ {A A' B B' : C} (f : X ⟶ A) (φ : A ≅ A') (z : (sHom A B).obj d) (g : B ⟶ B'),
      sComp (constSimplex (f ≫ φ.hom) d)
          (sComp (constSimplex φ.inv d) (sComp z (constSimplex g d))) =
        sComp (sComp (constSimplex f d) z) (constSimplex g d) := fun f φ z g => by
    rw [← sComp_assoc, sComp_constSimplex, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      sComp_assoc]
  exact (key (η X) (stationaryIso η X) _ _).trans
    ((congrArg (fun z => sComp z (constSimplex (stationaryIso η Y).hom d)) (hη X Y d x)).trans
      ((sComp_assoc _ _ _).trans (congrArg (sComp _) (sComp_constSimplex _ _ d))))

/-- The changed family is an equality where `η` is invertible. -/
theorem stationaryUnit_eq {X : C} (h : IsIso (η X)) :
    stationaryUnit η X = eqToHom (show X = stationaryObj η X from (if_pos h).symm) := by
  have e : stationaryIso η X = (@asIso _ _ _ _ (η X) h).symm ≪≫ eqToIso (if_pos h).symm :=
    dif_pos h
  refine (congrArg (fun φ : F.obj X ≅ stationaryObj η X => η X ≫ φ.hom) e).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (IsIso.hom_inv_id (η X))).trans (Category.id_comp _))

/-- The changed family is invertible exactly where it changes nothing. -/
theorem stationaryObj_eq {X : C} (h : IsIso (η X)) : (stationaryFunctor η).obj X = X :=
  if_pos h

/-- The homotopy of the changed family is constant on the simplices all whose vertices are
objects where `η` is invertible. -/
theorem transformation_stationaryUnit_app (hη : IsNatural η) {d : SimplexCategoryᵒᵖ}
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C)
    (τ : (Δ[1] : SSet.{max u v}).obj d) (h : ∀ i, IsIso (η (S.obj i))) :
    (transformation (stationaryUnit η) (isNatural_stationaryUnit η hη)).app d
      ((S : (SimplicialNerve C).obj d), τ) = S := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ e s => ?_
  let x : (sHom (S.obj ⟨i⟩) (S.obj ⟨j⟩)).obj e := (S.map ⟨i⟩ ⟨j⟩).app e s
  suffices key : ∀ (a b : Fin 2) (hab : a ≤ b),
      (⟨endValue (EnrichedFunctor.id SSet.{v} C) (stationaryFunctor η) a (S.obj ⟨i⟩),
        endValue (EnrichedFunctor.id SSet.{v} C) (stationaryFunctor η) b (S.obj ⟨j⟩),
        endApp (stationaryUnit η) a b hab x⟩ : Σ X Y : C, (sHom X Y).obj e) =
      ⟨S.obj ⟨i⟩, S.obj ⟨j⟩, x⟩ from key _ _ _
  have hη' := isNatural_stationaryUnit η hη (S.obj ⟨i⟩) (S.obj ⟨j⟩) e x
  rw [stationaryUnit_eq η (h _), stationaryUnit_eq η (h _)] at hη'
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact (congrArg (fun f => (⟨_, _, sComp x (constSimplex f e)⟩ : Σ X Y : C, (sHom X Y).obj e))
      (stationaryUnit_eq η (h _))).trans (sigma_sComp_eqToHom _ x)
  · exact absurd hab (by decide)
  · exact ((sigma_eqToHom_sComp (stationaryObj_eq η (h _)).symm _).symm.trans
      (congrArg (fun z => (⟨_, _, z⟩ : Σ X Y : C, (sHom X Y).obj e)) hη')).trans
        (sigma_sComp_eqToHom _ x)

end CoherentNerve
