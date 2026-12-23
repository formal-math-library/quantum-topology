import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.DerivedGeometry.Laft.FormsCorners

/-!
# Corners that do not see the forms

When the maps of a family of diagrams at an object of its shape take their values in constants,
they are given by a functor on semifree algebras that is constant on edges.  So the corner there
is the strict diagram on the classes of any functor isomorphic to this one on homology.

## Main definitions and results

* `LanglandsSpectral.cornerFunctor F i`: the functor at an object of the shape.
* `LanglandsSpectral.HasConstantMaps F i`: the condition.
* `LanglandsSpectral.classNerve hQ`: the classes along the simplices of semifree algebras.
* `LanglandsSpectral.areNaturallyEquivalent_corner_classes`: the comparison.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- The value at the point commutes with maps of coefficients. -/
theorem tensorFormsHom_pointValue {S T : CommDGAlgCat.{u} k} (g : S ⟶ T) :
    (tensorFormsHom g).app (op ⦋0⦌) ≫ pointValue T = pointValue S ≫ g := by
  conv_lhs => rw [← Category.id_comp ((tensorFormsHom g).app (op ⦋0⦌)),
    ← pointValue_comp_constants S]
  simp only [Category.assoc]
  rw [reassoc_of% constants_tensorFormsHom g (op ⦋0⦌),
    constants_comp_pointValue, Category.comp_id]

/-- A map into the constants on the point, extended to forms, is the map on forms. -/
theorem descForms_constants {S T : CommDGAlgCat.{u} k} (m : S ⟶ T) (d : SimplexCategoryᵒᵖ) :
    descForms (m ≫ constants T d) ((formsIncl T).app d) = (tensorFormsHom m).app d :=
  tensorForms_hom_ext (by rw [constants_descForms, constants_tensorFormsHom])
    (by rw [formsIncl_descForms, formsIncl_tensorFormsHom])

variable {J : Type} [SmallCategory J] (F : FormsFamily k J) (i : J)

/-- The value of a family on the map underlying a map of semifree algebras. -/
def cornerMapOf {R S : (semifreeAlgebras k).Obj} (g : R.1 ⟶ S.1) :
    (F.obj R).obj i ⟶ (F.obj S).obj i :=
  F.app (g ≫ constants S.1 (op ⦋0⦌)) (𝟙 i) ≫ pointValue _

/-- **The functor of a family at an object of the shape.** -/
def cornerFunctor : (semifreeAlgebras k).Obj ⥤ CommDGAlgCat.{u} k where
  obj R := (F.obj R).obj i
  map f := cornerMapOf F i (underlyingAlgMap f)
  map_id R := by
    have h : underlyingAlgMap (𝟙 R) = 𝟙 R.1 := by
      rw [← homOfMap_id, underlyingAlgMap_homOfMap]
    rw [cornerMapOf, h, Category.id_comp, F.app_constants, CategoryTheory.Functor.map_id,
      Category.id_comp, constants_comp_pointValue]
  map_comp {R S T} f g := by
    rw [cornerMapOf, underlyingAlgMap_comp]
    have h : (underlyingAlgMap f ≫ underlyingAlgMap g) ≫ constants T.1 (op ⦋0⦌) =
        (underlyingAlgMap f ≫ constants S.1 (op ⦋0⦌)) ≫
          descForms (underlyingAlgMap g ≫ constants T.1 (op ⦋0⦌))
            ((formsIncl T.1).app (op ⦋0⦌)) := by
      rw [Category.assoc, Category.assoc, constants_descForms]
    rw [h]
    conv_lhs => rw [← Category.comp_id (𝟙 i), F.app_comp]
    have hv : F.app (underlyingAlgMap g ≫ constants T.1 (op ⦋0⦌)) (𝟙 i) =
        cornerMapOf F i (underlyingAlgMap g) ≫ constants _ (op ⦋0⦌) := by
      rw [cornerMapOf, Category.assoc, pointValue_comp_constants, Category.comp_id]
    rw [hv, descForms_constants, Category.assoc, tensorFormsHom_pointValue]
    exact (Category.assoc _ _ _).symm

/-- The maps of a family at an object take their values in the constants. -/
def HasConstantMaps : Prop :=
  ∀ {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ} (ψ : R.1 ⟶ (tensorForms S.1).obj d)
    (θ : d ⟶ op ⦋0⦌), F.app ψ (𝟙 i) ≫ ((tensorForms ((F.obj S).obj i)).map θ ≫ pointValue _) ≫
      constants _ d = F.app ψ (𝟙 i)

variable {F i}

/-- The value of the functor at a vertex of a mapping space. -/
theorem cornerFunctor_map_vertex {R S : (semifreeAlgebras k).Obj} (φ : (sHom R S) _⦋0⦌) :
    (cornerFunctor F i).map ((homEquiv' R S).symm φ) =
      F.app (mapsUnderFormsEquiv R.1 S.1 (op ⦋0⦌) φ) (𝟙 i) ≫ pointValue _ := by
  obtain ⟨f, rfl⟩ := (homEquiv' R S).surjective φ
  rw [Equiv.symm_apply_apply]
  show cornerMapOf F i (underlyingAlgMap f) = _
  conv_rhs => rw [← homOfMap_underlyingAlgMap f, mapsUnderFormsEquiv_homOfMap]
  rfl

/-- The class of a map into forms is its value at the first vertex. -/
theorem classMap_cornerFunctor {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) :
    FormsFamily.classMap (cornerFunctor F i) ψ = F.app ψ (𝟙 i) ≫
      (tensorForms ((F.obj S).obj i)).map (SimplexCategory.const ⦋0⦌ d.unop 0).op ≫
        pointValue _ := by
  rw [← Category.assoc, ← F.app_map]
  refine (cornerFunctor_map_vertex _).trans ?_
  refine congrArg (fun t => F.app t (𝟙 i) ≫ pointValue _) ?_
  exact (mapsUnderFormsEquiv_map _ _).trans
    (congrArg (· ≫ _) ((mapsUnderFormsEquiv R.1 S.1 d).apply_symm_apply ψ))

/-- **A family with constant maps at an object gives a functor constant on edges there.** -/
theorem HasConstantMaps.isConstantOnEdges (h : HasConstantMaps F i) :
    CoherentNerve.IsConstantOnEdges (cornerFunctor F i) := by
  intro R S e
  let ψ : R.1 ⟶ (tensorForms S.1).obj (op ⦋1⦌) := mapsUnderFormsEquiv R.1 S.1 (op ⦋1⦌) e
  let θ : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  let a : (F.obj R).obj i ⟶ (F.obj S).obj i :=
    F.app ψ (𝟙 i) ≫ (tensorForms _).map θ ≫ pointValue _
  have ha : F.app ψ (𝟙 i) = a ≫ constants _ (op ⦋1⦌) :=
    (h ψ θ).symm.trans (by simp only [a, Category.assoc])
  have key : ∀ j : Fin 2,
      (cornerFunctor F i).map ((homEquiv' R S).symm ((sHom R S).δ j e)) = a := fun j => by
    refine (cornerFunctor_map_vertex _).trans ?_
    rw [show mapsUnderFormsEquiv R.1 S.1 (op ⦋0⦌) ((sHom R S).δ j e) =
      ψ ≫ (tensorForms S.1).map (SimplexCategory.δ j).op from mapsUnderFormsEquiv_map _ _,
      F.app_map, ha, Category.assoc, Category.assoc, constants_map_assoc,
      constants_comp_pointValue, Category.comp_id]
  rw [key 1, key 0]

variable {D : Type (u + 1)} [Category.{u} D] {Q : (semifreeAlgebras k).Obj ⥤ D}

/-- The classes along the simplices of semifree algebras. -/
def classNerve (hQ : CoherentNerve.IsConstantOnEdges Q) : DGAlgebra k ⟶ nerve D where
  app d := ↾fun S => CoherentNerve.toNerveApp hQ d.unop.len S
  naturality d d' θ := by
    ext S
    exact CoherentNerve.toNerveApp_naturality hQ θ.unop S

/-- **The corner at an object with constant maps** is the strict diagram on the classes of a
functor with a natural map to the functor there bijective on homology. -/
theorem areNaturallyEquivalent_corner_classes [Algebra ℚ k] (h : HasConstantMaps F i)
    (hQ : CoherentNerve.IsConstantOnEdges Q) (K : D ⥤ CommDGAlgCat.{u} k)
    (η : ∀ R, K.obj (Q.obj R) ⟶ (F.obj R).obj i)
    (hnat : ∀ {R S : (semifreeAlgebras k).Obj} (f : R ⟶ S),
      η R ≫ (cornerFunctor F i).map f = K.map (Q.map f) ≫ η S)
    (hK : ∀ R, ∀ n < 0, (K.obj (Q.obj R)).obj.deg n = ⊥)
    (hF : ∀ R, ∀ n < 0, ((F.obj R).obj i).obj.deg n = ⊥)
    (hη : ∀ R, IsHomologyBijective (η R)) :
    InfinityCat.AreNaturallyEquivalent (classNerve hQ ≫ formsDiagram K) (F.corner i) := by
  rw [← FormsFamily.corner_ofClasses hQ K (classNerve hQ) fun _ _ => rfl]
  refine FormsFamily.areNaturallyEquivalent_corner_of_natural (F := FormsFamily.ofClasses hQ K)
    (i := (0 : Fin 1)) η hK hF hη fun {R S d} ψ => ?_
  show η R ≫ F.app ψ (𝟙 i) =
    ((K.map (FormsFamily.classMap Q ψ) ≫ constants _ d) ≫
      (tensorFormsHom (𝟙 _)).app d) ≫ (tensorFormsHom (η S)).app d
  rw [tensorFormsHom_id]
  refine Eq.trans ?_ (congrArg (· ≫ _) (Category.comp_id _).symm)
  rw [Category.assoc, constants_tensorFormsHom, ← Category.assoc]
  have hcl : η R ≫ FormsFamily.classMap (cornerFunctor F i) ψ =
      K.map (FormsFamily.classMap Q ψ) ≫ η S := hnat _
  rw [← hcl, classMap_cornerFunctor]
  conv_lhs => rw [← h ψ (SimplexCategory.const ⦋0⦌ d.unop 0).op]
  simp only [Category.assoc]
  exact (Category.assoc _ _ _).symm

end LanglandsSpectral

end
