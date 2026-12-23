import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.LanglandsTheory.LocalSystem.DeRhamPoints
import Canon.Lemmas.LanglandsTheory.LocalSystem.DeRhamSections
import Canon.Lemmas.LanglandsTheory.LocalSystem.Exponential
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Rigidification
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint

/-!
# The map of local systems at a point of the curve

A point `s` of `X_dR` restricts local systems on `X` to `Z`, and the map of local systems of
`g : Z' ⟶ Z` becomes `g` itself there.  So every point of `Z` is the value at `s` of a local
system and the map of local systems of a point determines the point: two rational points of a
scheme `Y` give two different maps of local systems with values in `Y_dR`.

## Main results

* `LanglandsTheory.localSystemsMap_comp_evalSection`: restriction to a point is natural in `Z`.
* `LanglandsTheory.injective_localSystemsMap_point`: the map of a point determines the point.
* `LanglandsTheory.injective_localSystemsMap_deRhamSection`: distinct rational points are separated.
* `LanglandsTheory.exists_localSystemsMap_ne`: two points of the affine line are separated.
* `LanglandsTheory.exists_classifyingStack_trivialLocalSystem`: the trivial local system with values in `pt/G`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
  LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} {Z Z' : Prestack k}

/-- **Restricted to a point of `X_dR`, the map of local systems of `g` is `g`.** -/
theorem localSystemsMap_comp_evalSection
    (s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj) (g : Z' ⟶ Z) :
    (localSystemsMap X g).hom ≫ mappingFibration.evalSection s Z.obj =
      mappingFibration.evalSection s Z'.obj ≫ g.hom := by
  refine Over.OverMorphism.ext ((mappingFibration.comp_evalSection_left s _).trans ?_)
  have h : mappingFibration.uncurry (localSystemsMap X g).hom =
      universalLocalSystem X Z' ≫ g.hom :=
    ((congrArg mappingFibration.uncurry (Category.id_comp (localSystemsMap X g).hom).symm).trans
      (localSystemsMap_universalLocalSystem g _)).trans
      (congrArg (· ≫ g.hom) uncurry_id_eq_universalLocalSystem)
  rw [h]
  exact (Category.assoc _ _ _).symm

/-- Every point of `Z` is the value at a point of `X_dR` of the local system that it gives by
`localSystemsMap` from the local system with values in the point. -/
theorem exists_localSystem_evalSection
    (s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj) :
    ∃ t : Prestack.point k ⟶ localSystems X (Prestack.point k), ∀ π : Prestack.point k ⟶ Z,
      t.hom ≫ (localSystemsMap X π).hom ≫ mappingFibration.evalSection s Z.obj = π.hom := by
  obtain ⟨t⟩ := BasePoint.nonempty_point_localSystems (k := k) X
  refine ⟨t, fun π => ?_⟩
  refine (congrArg (t.hom ≫ ·) (localSystemsMap_comp_evalSection s π)).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ π.hom)
      (?_ : _ = 𝟙 (Prestack.point k).obj))).trans (Category.id_comp _))
  exact Over.OverMorphism.ext ((Category.comp_id _).symm.trans (Over.w _))

/-- The map of local systems of a point of `Z` determines it, as soon as `X_dR` has a point. -/
theorem injective_localSystemsMap_point
    (s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj) :
    Function.Injective fun π : Prestack.point k ⟶ Z => localSystemsMap X π := by
  intro π π' h
  obtain ⟨t, ht⟩ := exists_localSystem_evalSection (Z := Z) s
  refine ObjectProperty.hom_ext _ ((ht π).symm.trans (Eq.trans ?_ (ht π')))
  exact congrArg (fun m : localSystems X (Prestack.point k) ⟶ localSystems X Z =>
    t.hom ≫ m.hom ≫ mappingFibration.evalSection s Z.obj) h

/-- **`Z = pt/G`**: when dg algebras model animated algebras, the classifying stack of `G` has a
local system on `X` whose value at a point of `X_dR` is the trivial torsor. -/
theorem exists_classifyingStack_trivialLocalSystem (H : Type u) [CommRing H] [HopfAlgebra k H]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (s : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj) :
    ∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj)
      (f : Prestack.point k ⟶ localSystems X BG),
      IsClassifyingStack k H η ∧ IsTrivialTorsorPoint k H η
        (ObjectProperty.homMk (f.hom ≫ mappingFibration.evalSection s BG.obj)) := by
  obtain ⟨BG, η, π, hη, hπ⟩ := exists_classifyingStack_point k H hT
  obtain ⟨t, ht⟩ := exists_localSystem_evalSection (Z := BG) s
  refine ⟨BG, η, t ≫ localSystemsMap X π, hη, ?_⟩
  exact (congrArg (IsTrivialTorsorPoint k H η)
    (ObjectProperty.hom_ext _ (ht π) :
      ObjectProperty.homMk (t.hom ≫ (localSystemsMap X π).hom ≫
        mappingFibration.evalSection s BG.obj) = π)).mpr hπ

/-- **Two rational points of `Y` give two different maps of local systems** on `X` with values in
`Y_dR`, if `X` has a rational point. -/
theorem injective_localSystemsMap_deRhamSection
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    Function.Injective fun p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y =>
      localSystemsMap X
        (ObjectProperty.homMk (deRhamSection p) : Prestack.point k ⟶ schemeDeRham Y) :=
  fun _ _ h => injective_deRhamSection
    (congrArg (fun m : Prestack.point k ⟶ schemeDeRham Y => m.hom)
      (injective_localSystemsMap_point (deRhamSection x) h))

/-- **The origin and the unit of the affine line are separated** by the maps of local systems
that they give. -/
theorem exists_localSystemsMap_ne (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ π π' : Prestack.point k ⟶ schemeDeRham ((algSpec (CommRingCat.of k)).obj (op (line k))),
      localSystemsMap X π ≠ localSystemsMap X π' := by
  have := isIso_from_algSpec_self (k := k)
  let pt : k → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
      (algSpec (CommRingCat.of k)).obj (op (line k))) := fun c =>
    inv (Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)))) ≫
      pointsOfSpecEquiv (line k) (CommAlgCat.of k k)
        ((lineHomEquiv (CommAlgCat.of k k)).symm c)
  refine ⟨ObjectProperty.homMk (deRhamSection (pt 0)), ObjectProperty.homMk (deRhamSection (pt 1)),
    fun h => zero_ne_one (α := k) ?_⟩
  exact (lineHomEquiv (CommAlgCat.of k k)).symm.injective ((Equiv.injective _)
    ((cancel_epi _).1 (injective_localSystemsMap_deRhamSection x h)))

end LanglandsTheory

end
