import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Cone
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.MappingPath

/-!
# The category of cones over a simplex is weakly contractible

A cone over a simplex with first vertex `b` receives a morphism from the mapping path object of its
projection to the category at `b`, which is a strict cone and as such maps to the simplex itself.

## Main results

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_toUnit_nerve_cone`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherCat HigherFusion
  HigherFusion.SVectNondegenerate

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {I : Type} [Preorder I] {σ : PseudoSimplex k I}

namespace Cone

/-- The cone given by a cone and a compatible equivalence to its apex. -/
@[reducible]
def precomp (γ : Cone σ) {C : SVectNondegenerate k} (F : Hom C γ.pt) : Cone σ where
  pt := C
  map i := F.comp (γ.map i)
  comp h := HomIso.pre F (γ.comp h)
  assoc h h' X := by
    rw [HomIso.pre_app, HomIso.pre_app, HomIso.pre_app]
    exact γ.assoc h h' (F.functor.obj X)

end Cone

variable {b : I} (hb : ∀ i, b ≤ i)

variable (σ) in
/-- The category at the first vertex, as a cone. -/
@[reducible]
def firstCone : Cone σ where
  pt := σ.obj b
  map i := σ.map (hb i)
  comp h := σ.comp (hb _) h
  assoc h h' X := σ.assoc (hb _) h h' X

/-- The mapping path object of the projection to the category at the first vertex. -/
@[reducible]
noncomputable def pathCone (γ : Cone σ) : Cone σ :=
  (firstCone σ hb).precomp (pathSnd (γ.map b))

/-- The projection of the mapping path object to the category at the first vertex. -/
noncomputable def pathConeFirst (γ : Cone σ) : pathCone hb γ ⟶ firstCone σ hb where
  map := pathSnd (γ.map b)
  comp _ := HomIso.refl _
  assoc h X := (congrArg (· ≫ _) ((σ.map h).functor.map_id _)).trans
    ((Category.id_comp _).trans ((HomIso.pre_app _ _ X).trans (Category.comp_id _).symm))

/-- The isomorphisms of the projection of the mapping path object to the apex. -/
noncomputable def pathConeApexCell (γ : Cone σ) (i : I) :
    HomIso ((pathFst (γ.map b)).comp (γ.map i)) ((pathCone hb γ).map i) :=
  ((HomIso.pre (pathFst (γ.map b)) (γ.comp (hb i))).symm.trans
    ((pathCell (γ.map b)).whiskerRight (σ.map (hb i))))

theorem pathConeApexCell_app (γ : Cone σ) (i : I) (X : PathPoints (γ.map b)) :
    (pathConeApexCell hb γ i).app X =
      (γ.comp (hb i)).iso.inv.app X.left ≫ (σ.map (hb i)).functor.map X.iso.hom :=
  congrArg (· ≫ (σ.map (hb i)).functor.map X.iso.hom) (Category.comp_id _)

/-- A square of isomorphisms on the other side. -/
theorem map_inv_comp_comp {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] (F : 𝒜 ⥤ ℬ) {p q r : 𝒜}
    {s t w : ℬ} (u : p ≅ q) (v : p ⟶ r) (c : F.obj q ⟶ s) (d : t ≅ s) (e : F.obj p ⟶ t)
    (f : F.obj r ⟶ w) (g : t ⟶ w) (h : F.map u.hom ≫ c = e ≫ d.hom) (h' : F.map v ≫ f = e ≫ g) :
    F.map (u.inv ≫ v) ≫ f = c ≫ d.inv ≫ g := by
  have : e = F.map u.hom ≫ c ≫ d.inv := by
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [F.map_comp, Category.assoc, h', this]
  simp [← F.map_comp_assoc]

/-- The projection of the mapping path object to the apex of the cone. -/
noncomputable def pathConeApex (γ : Cone σ) : pathCone hb γ ⟶ γ where
  map := pathFst (γ.map b)
  comp i := pathConeApexCell hb γ i
  assoc {i j} h X := by
    rw [pathConeApexCell_app, pathConeApexCell_app]
    refine (congrArg (_ ≫ ·) (HomIso.pre_app _ _ X)).trans ?_
    exact map_inv_comp_comp (σ.map h).functor ((γ.comp (hb i)).iso.app X.left)
      ((σ.map (hb i)).functor.map X.iso.hom) ((γ.comp h).app X.left)
      ((γ.comp (hb j)).iso.app X.left) _ ((σ.comp (hb i) h).app X.right)
      ((σ.map (hb j)).functor.map X.iso.hom) (γ.assoc (hb i) h X.left)
      ((σ.comp (hb i) h).iso.hom.naturality X.iso.hom)

/-- The isomorphisms of the functoriality of the mapping path object. -/
noncomputable def pathConeMapCell {γ γ' : Cone σ} (m : ConeHom γ γ') (i : I) :
    HomIso ((pathMap m.map (m.comp b)).comp ((pathCone hb γ').map i)) ((pathCone hb γ).map i) :=
  (HomIso.associator _ _ _).symm.trans
    (HomIso.ofEq (congrArg (fun F : Hom _ _ => F.comp (σ.map (hb i)))
      (pathMap_comp_pathSnd m.map (m.comp b))))

theorem pathConeMapCell_app {γ γ' : Cone σ} (m : ConeHom γ γ') (i : I)
    (X : PathPoints (γ.map b)) :
    (pathConeMapCell hb m i).app X = 𝟙 ((σ.map (hb i)).functor.obj X.right) := by
  have h := HomIso.ofEq_app (congrArg (fun F : Hom _ _ => F.comp (σ.map (hb i)))
    (pathMap_comp_pathSnd m.map (m.comp b))) X
  exact (Category.id_comp _).trans (h.trans (eqToHom_refl _ _))

/-- The functoriality of the mapping path object. -/
noncomputable def pathConeMap {γ γ' : Cone σ} (m : γ ⟶ γ') : pathCone hb γ ⟶ pathCone hb γ' where
  map := pathMap m.map (m.comp b)
  comp i := pathConeMapCell hb m i
  assoc {i j} h X := by
    rw [pathConeMapCell_app, pathConeMapCell_app]
    refine (congrArg (· ≫ _) ((σ.map h).functor.map_id _)).trans ?_
    exact (Category.id_comp _).trans ((HomIso.pre_app _ _ X).trans
      ((Category.comp_id _).trans (HomIso.pre_app _ _ _)).symm)

theorem pathConeMap_comp_app {γ γ' γ'' : Cone σ} (m : γ ⟶ γ') (m' : γ' ⟶ γ'') (i : I)
    (X : PathPoints (γ.map b)) :
    (ConeHom.comp (pathConeMap hb m ≫ pathConeMap hb m') i).app X =
      𝟙 ((σ.map (hb i)).functor.obj X.right) :=
  (ConeHom.trans_comp_app (pathConeMap hb m) (pathConeMap hb m') i X).trans
    ((congrArg₂ (· ≫ ·) (pathConeMapCell_app hb m' i _) (pathConeMapCell_app hb m i X)).trans
      (Category.comp_id _))

theorem pathConeMap_comp {γ γ' γ'' : Cone σ} (m : γ ⟶ γ') (m' : γ' ⟶ γ'') :
    pathConeMap hb (m ≫ m') = pathConeMap hb m ≫ pathConeMap hb m' :=
  ConeHom.ext (pathMap_comp m.map (m.comp b) m'.map (m'.comp b) _
    (ConeHom.trans_comp_app m m' b)).symm fun i X => by
      rw [pathConeMap_comp_app]
      exact (pathConeMapCell_app hb (m ≫ m') i X).trans (Category.id_comp _).symm

variable (σ) in
/-- The mapping path objects, as a functor of the cone. -/
noncomputable def pathConeFunctor : Cone σ ⥤ Cone σ where
  obj γ := pathCone hb γ
  map m := pathConeMap hb m
  map_id γ := ConeHom.ext (pathMap_id _ fun _ => rfl) fun i X =>
    (pathConeMapCell_app hb (𝟙 γ) i X).trans (Category.id_comp _).symm
  map_comp := pathConeMap_comp hb

/-- A square of isomorphisms on the other side, followed by a morphism. -/
theorem inv_comp_map_comp {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] (F : 𝒜 ⥤ ℬ) {p q r : 𝒜}
    {s t : ℬ} (c' : F.obj p ≅ s) (v : p ⟶ q) (w : q ⟶ r) (c : F.obj q ≅ t) (v' : s ⟶ t)
    (h : F.map v ≫ c.hom = c'.hom ≫ v') :
    (c'.inv ≫ F.map (v ≫ w)) ≫ 𝟙 _ = 𝟙 _ ≫ v' ≫ c.inv ≫ F.map w := by
  rw [Category.comp_id, Category.id_comp, F.map_comp, Iso.inv_comp_eq, ← reassoc_of% h,
    Iso.hom_inv_id_assoc]

variable (σ) in
/-- The projections of the mapping path objects to the apex are natural. -/
noncomputable def pathConeFunctorApex : pathConeFunctor σ hb ⟶ 𝟭 (Cone σ) where
  app γ := pathConeApex hb γ
  naturality γ γ' m := ConeHom.ext (pathMap_comp_pathFst m.map (m.comp b)) fun i X => by
    refine (ConeHom.trans_comp_app (pathConeMap hb m) (pathConeApex hb γ') i X).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (ConeHom.trans_comp_app (pathConeApex hb γ) m i X)).symm
    refine (congrArg₂ (· ≫ ·) (pathConeApexCell_app hb γ' i _)
      (pathConeMapCell_app hb m i X)).trans (Eq.trans ?_ (congrArg (fun t => _ ≫ _ ≫ t)
        (pathConeApexCell_app hb γ i X)).symm)
    exact inv_comp_map_comp (σ.map (hb i)).functor ((γ'.comp (hb i)).iso.app _)
      ((m.comp b).app X.left) X.iso.hom ((γ.comp (hb i)).iso.app X.left) ((m.comp i).app X.left)
      (m.assoc (hb i) X.left)

variable (σ) in
/-- The projections of the mapping path objects to the category at the first vertex are natural. -/
noncomputable def pathConeFunctorFirst :
    pathConeFunctor σ hb ⟶ (Functor.const (Cone σ)).obj (firstCone σ hb) where
  app γ := pathConeFirst hb γ
  naturality γ γ' m := ConeHom.ext ((pathMap_comp_pathSnd m.map (m.comp b)).trans
    (comp_id _).symm) fun i X => by
    refine (ConeHom.trans_comp_app (pathConeMap hb m) (pathConeFirst hb γ') i X).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (ConeHom.trans_comp_app (pathConeFirst hb γ)
      (𝟙 (firstCone σ hb)) i X)).symm
    refine (congrArg (_ ≫ ·) (pathConeMapCell_app hb m i X)).trans ?_
    exact (Category.id_comp _).symm

/-- The category of cones over a simplex with a first vertex is weakly contractible. -/
theorem isWeakEquivalence_toUnit_nerve_cone (hb : ∀ i, b ≤ i) :
    IsWeakEquivalence (toUnit (nerve (Cone σ))) := by
  let p : 𝟙_ SSet.{u + 1} ⟶ nerve (Cone σ) :=
    { app := fun _ => ↾fun _ => (Functor.const _).obj (firstCone σ hb) }
  refine isWeakEquivalence_of_homotopyInverse _ p ?_ (congrArg _ (toUnit_unique _ _))
  exact (homotopyClass_nerveMap_eq (pathConeFunctorFirst σ hb)).symm.trans
    (homotopyClass_nerveMap_eq (pathConeFunctorApex σ hb))

end FurtherProofs.MultifusionClassification
