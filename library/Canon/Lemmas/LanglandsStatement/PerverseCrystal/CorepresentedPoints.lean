import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.NerveTrivialFibration
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.EtaleInitial

/-!
# Elements of corepresented functors on the points of a prestack

Let `F` be a functor from the points of a prestack in groupoids to sets with an initial element
over a point `c`.  Then the dg points of the de Rham prestack with an element of `F` map by a
trivial fibration to the dg points of the de Rham prestack of the spectrum of the algebra of `c`.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.corepresentedPoints`;
* `DerivedGeometry.ClassicalPrestack.trivialFibrations_corepresentedPoints`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k) {F : X.obj ⥤ Type (u + 1)}
  {c : F.Elements} (hc : IsInitial c)

/-- An element, as a map out of the algebra of the initial element. -/
def corepresentedElements : F.Elements ⥤ (coyoneda.obj (op (X.p.obj c.1))).Elements where
  obj x := ⟨X.p.obj x.1, X.p.map (hc.to x).1⟩
  map {x _} f := CategoryOfElements.homMk _ _ (X.p.map f.1)
    ((X.p.map_comp _ _).symm.trans (congrArg (fun g => X.p.map g.1) (hc.hom_ext (hc.to x ≫ f) _)))
  map_id _ := CategoryOfElements.ext _ _ _ (X.p.map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (X.p.map_comp _ _)

/-- A map of algebras under that of the initial element comes from exactly one map of elements. -/
theorem existsUnique_map_corepresentedElements {x y : F.Elements}
    (g : (X.corepresentedElements hc).obj x ⟶ (X.corepresentedElements hc).obj y) :
    ∃! f : x ⟶ y, (X.corepresentedElements hc).map f = g := by
  obtain ⟨χ, ⟨hχ, hχc⟩, hu⟩ := existsUnique_factor X (hc.to x).1 (hc.to y).1 g.1 g.2
  refine ⟨CategoryOfElements.homMk x y χ ?_, CategoryOfElements.ext _ _ _ hχ, fun f hf =>
    CategoryOfElements.ext _ _ _ (hu f.1 ⟨congrArg Subtype.val hf,
      congrArg Subtype.val (hc.hom_ext (hc.to x ≫ f) (hc.to y))⟩)⟩
  rw [← (hc.to x).2, ← (hc.to y).2, ← hχc]
  exact (Functor.map_comp_apply F _ _ _).symm

instance : (X.corepresentedElements hc).Faithful where
  map_injective {_ _} _ g h := (X.existsUnique_map_corepresentedElements hc
    ((X.corepresentedElements hc).map g)).unique h rfl

instance : (X.corepresentedElements hc).Full where
  map_surjective g := (X.existsUnique_map_corepresentedElements hc g).exists

/-- Every map out of the algebra of the initial element is the map of an element. -/
theorem surjective_obj_corepresentedElements :
    Function.Surjective (X.corepresentedElements hc).obj := by
  rintro ⟨S, g⟩
  obtain ⟨b, φ, hφ⟩ := X.exists_lift c.1 (show X.p.obj c.1 ⟶ S from g)
  obtain rfl : X.p.obj b = S := IsHomLift.codomain_eq X.p g φ
  refine ⟨⟨b, F.map φ c.2⟩, ?_⟩
  have h : hc.to ⟨b, F.map φ c.2⟩ = CategoryOfElements.homMk c ⟨b, F.map φ c.2⟩ φ rfl :=
    hc.hom_ext _ _
  refine congrArg (Sigma.mk _) ((congrArg (fun f => X.p.map f.1) h).trans ?_)
  exact (IsHomLift.eq_of_isHomLift X.p g φ).symm

/-- The dg points with an element lie over the maps of algebras. -/
theorem corepresentedPoints_condition :
    (pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π F)) ≫
        nerveMap (X.corepresentedElements hc)) ≫
        (ofFunctor (coyoneda.obj (op (X.p.obj c.1)))).pointsProjection =
      ((nerveElements (classicalPoints X) F).hom ≫ Prestack.dgPoints.algebra X.deRham) ≫
        ClosedSupport.dgReducedPiZero k := by
  have h : nerveMap (X.corepresentedElements hc) ≫
      (ofFunctor (coyoneda.obj (op (X.p.obj c.1)))).pointsProjection =
        nerveMap (CategoryOfElements.π F) ≫ X.pointsProjection := rfl
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (isPullback_classicalPoints X).w).trans
        (Category.assoc _ _ _).symm)))))

/-- The dg points with an element, as dg points of an affine scheme. -/
def corepresentedPoints :
    (nerveElements (classicalPoints X) F).left ⟶ affinePoints (X.p.obj c.1) :=
  (isPullback_classicalPoints _).lift _ _ (X.corepresentedPoints_condition hc)

/-- It lies over the algebras. -/
theorem corepresentedPoints_algebra :
    X.corepresentedPoints hc ≫ Prestack.dgPoints.algebra _ =
      (nerveElements (classicalPoints X) F).hom ≫ Prestack.dgPoints.algebra X.deRham :=
  (isPullback_classicalPoints _).lift_snd _ _ _

/-- Its maps of algebras. -/
theorem corepresentedPoints_classicalPoints :
    X.corepresentedPoints hc ≫ classicalPoints _ =
      pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π F)) ≫
        nerveMap (X.corepresentedElements hc) :=
  (isPullback_classicalPoints _).lift_fst _ _ _

/-- **The dg points with an element are those of an affine scheme.** -/
theorem trivialFibrations_corepresentedPoints :
    SSet.trivialFibrations (X.corepresentedPoints hc) := by
  have h₁ : IsPullback (pullback.snd (classicalPoints X) (nerveMap (CategoryOfElements.π F)))
      (X.corepresentedPoints hc ≫ Prestack.dgPoints.algebra _)
      (nerveMap (X.corepresentedElements hc) ≫
        (ofFunctor (coyoneda.obj (op (X.p.obj c.1)))).pointsProjection)
      (ClosedSupport.dgReducedPiZero k) := by
    rw [corepresentedPoints_algebra]
    exact (IsPullback.of_hasPullback _ _).flip.paste_vert (isPullback_classicalPoints X)
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    (IsPullback.of_bot h₁ (X.corepresentedPoints_classicalPoints hc).symm
      (isPullback_classicalPoints _))
    (trivialFibrations_nerveMap _ (X.surjective_obj_corepresentedElements hc))

end DerivedGeometry.ClassicalPrestack
