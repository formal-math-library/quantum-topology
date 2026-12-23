import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedOfResolution
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.HomotopyColimitResolution

/-!
# The Borel homotopy colimit as a derived functor

The colimit of a diagram of simplicial sets with an action of a simplicial monoid is left adjoint
to the constant diagrams. The product of the resolution of a diagram with the universal space
resolves it by a diagram whose colimit is the Borel homotopy colimit, so on every localisation of
the diagrams that inverts the objectwise weak equivalences and is inverted by the Borel homotopy
colimit, the latter is the left derived functor of the colimit.

## Main results

* `HigherCat.borelHomotopyColimit.isRightAdjoint_const`: the colimit exists.
* `HigherCat.borelHomotopyColimit.exists_isLeftDerivedFunctor`: the derived functor.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace HigherCat.borelHomotopyColimit

open homotopyColimit

variable {J : Type u} [SmallCategory J]

section Universal

variable (G : SSet.{u}) [GrpObj G]


/-- The first projection from the product with the universal space is a weak equivalence. -/
theorem isWeakEquivalence_fst_universalSpace (X : SSet.{u}) :
    IsWeakEquivalence (fst X (homotopyFixedPoints.universalSpace G)) := by
  have e : fst X (homotopyFixedPoints.universalSpace G) =
      X ◁ toUnit (homotopyFixedPoints.universalSpace G) ≫ (ρ_ X).hom := by
    refine (cancel_mono (ρ_ X).inv).1 ?_
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    ext : 1
    · simp
    · exact toUnit_unique _ _
  rw [e]
  exact ((isWeakEquivalence_toUnit_universalSpace G).tensor_left _).comp
    (isWeakEquivalence_of_isIso _)

end Universal

section ColimitMod

variable (G : SSet.{u}) [MonObj G] (F : J ⥤ Mod SSet.{u} G)

/-- The action on the value at `j`, followed by the inclusion into the colimit. -/
noncomputable def smulι (j : J) :
    G ⊗ (F ⋙ Mod.forget G).obj j ⟶ colimit (F ⋙ Mod.forget G) :=
  ModObj.smul (M := G) (X := (F.obj j).X) ≫ colimit.ι (F ⋙ Mod.forget G) j

/-- The action of `G` on the colimit of the underlying diagram of simplicial sets. -/
noncomputable def colimitSmul :
    G ⊗ colimit (F ⋙ Mod.forget G) ⟶ colimit (F ⋙ Mod.forget G) :=
  MonoidalClosed.uncurry (colimit.desc (F ⋙ Mod.forget G)
    { pt := (ihom G).obj (colimit (F ⋙ Mod.forget G))
      ι :=
        { app := fun j => MonoidalClosed.curry (smulι G F j)
          naturality := fun j j' f => by
            refine (MonoidalClosed.curry_natural_left _ _).symm.trans ?_
            refine (congrArg MonoidalClosed.curry ?_).trans (Category.comp_id _).symm
            ext k x
            refine Eq.trans ?_ (congrArg (fun φ : (F.obj j).X ⟶ colimit (F ⋙ Mod.forget G) =>
              φ.app k (smulApp G (F.obj j).X x.1 x.2)) (colimit.w (F ⋙ Mod.forget G) f))
            exact congrArg ((colimit.ι (F ⋙ Mod.forget G) j').app k)
              ((isModHom_iff_smulApp G _ _ (F.map f).hom).1 inferInstance k x.1 x.2).symm } })

/-- The action on the colimit restricts to the action on the values. -/
theorem colimitSmul_ι (j : J) {k : SimplexCategoryᵒᵖ} (g : G.obj k) (x : (F.obj j).X.obj k) :
    (colimitSmul G F).app k (g, (colimit.ι (F ⋙ Mod.forget G) j).app k x) =
      (colimit.ι (F ⋙ Mod.forget G) j).app k (smulApp G (F.obj j).X g x : (F.obj j).X.obj k) := by
  have h : G ◁ colimit.ι (F ⋙ Mod.forget G) j ≫ colimitSmul G F =
      smulι G F j := by
    rw [colimitSmul, ← MonoidalClosed.uncurry_natural_left, colimit.ι_desc]
    exact MonoidalClosed.uncurry_curry _
  exact congrArg (fun φ => φ.app k (g, x)) h

/-- Every simplex of the colimit comes from a value of the diagram. -/
theorem exists_colimit_ι_eq {k : SimplexCategoryᵒᵖ} (x : (colimit (F ⋙ Mod.forget G)).obj k) :
    ∃ j y, (colimit.ι (F ⋙ Mod.forget G) j).app k y = x :=
  Types.jointly_surjective _
    (isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj k) (colimit.isColimit _)) x

/-- The colimit of a diagram of simplicial sets with an action of `G`. -/
noncomputable def colimitMod : Mod SSet.{u} G :=
  { X := colimit (F ⋙ Mod.forget G)
    mod :=
      { smul := colimitSmul G F
        one_smul := by
          ext k x
          obtain ⟨⟨⟩, x⟩ := x
          obtain ⟨j, y, rfl⟩ := exists_colimit_ι_eq G F x
          refine (colimitSmul_ι G F j (oneApp G k) y).trans ?_
          exact congrArg _ (oneApp_smulApp G (F.obj j).X y)
        mul_smul := by
          ext k x
          obtain ⟨⟨a, b⟩, x⟩ := x
          obtain ⟨j, y, rfl⟩ := exists_colimit_ι_eq G F x
          refine (colimitSmul_ι G F j (mulApp G a b) y).trans ?_
          refine (congrArg _ (mulApp_smulApp G (F.obj j).X a b y)).trans ?_
          refine (colimitSmul_ι G F j a (smulApp G (F.obj j).X b y)).symm.trans ?_
          exact congrArg (fun z => (colimitSmul G F).app k (a, z))
            (colimitSmul_ι G F j b y).symm } }

/-- The inclusion of a value into the colimit. -/
noncomputable def ιMod (j : J) : F.obj j ⟶ colimitMod G F :=
  Mod.Hom.mk' (M := F.obj j) (N := colimitMod G F) (colimit.ι (F ⋙ Mod.forget G) j)
    ((isModHom_iff_smulApp G _ _ _).2 fun _ g x => (colimitSmul_ι G F j g x).symm).smul_hom

/-- Maps out of the colimit are the cocones. -/
noncomputable def colimitModHomEquiv (Y : Mod SSet.{u} G) :
    (colimitMod G F ⟶ Y) ≃ (F ⟶ (Functor.const J).obj Y) where
  toFun h :=
    { app := fun j => ιMod G F j ≫ h
      naturality := fun j j' f => Mod.hom_ext _ _ (by
        change (F.map f).hom ≫ colimit.ι (F ⋙ Mod.forget G) j' ≫ h.hom =
          (colimit.ι (F ⋙ Mod.forget G) j ≫ h.hom) ≫ 𝟙 _
        rw [Category.comp_id]
        exact colimit.w_assoc (F ⋙ Mod.forget G) f h.hom) }
  invFun α :=
    Mod.Hom.mk' (M := colimitMod G F) (N := Y)
      (colimit.desc (F ⋙ Mod.forget G)
        { pt := Y.X, ι := Functor.whiskerRight α (Mod.forget G) })
      ((isModHom_iff_smulApp G _ _ _).2 fun k g x => by
        obtain ⟨j, y, rfl⟩ := exists_colimit_ι_eq G F x
        have h : ∀ z, (colimit.desc (F ⋙ Mod.forget G)
            ({ pt := Y.X, ι := Functor.whiskerRight α (Mod.forget G) } : Cocone _)).app k
              ((colimit.ι (F ⋙ Mod.forget G) j).app k z) = (α.app j).hom.app k z :=
          fun z => congrArg (fun φ : (F.obj j).X ⟶ Y.X => φ.app k z) (colimit.ι_desc
            ({ pt := Y.X, ι := Functor.whiskerRight α (Mod.forget G) } : Cocone _) j)
        refine (congrArg _ (colimitSmul_ι G F j g y)).trans ((h _).trans ?_)
        refine ((isModHom_iff_smulApp G _ _ (α.app j).hom).1 inferInstance k g y).trans ?_
        exact congrArg (smulApp G Y.X g) (h y).symm).smul_hom
  left_inv h := Mod.hom_ext _ _ (colimit.hom_ext fun j => colimit.ι_desc _ j)
  right_inv α := NatTrans.ext (funext fun j => Mod.hom_ext _ _ (colimit.ι_desc _ j))

/-- The constant diagram functor of simplicial sets with an action has a left adjoint. -/
theorem isRightAdjoint_const : (Functor.const J : Mod SSet.{u} G ⥤ _).IsRightAdjoint :=
  ⟨_, ⟨Adjunction.adjunctionOfEquivLeft (colimitModHomEquiv G) fun _ _ _ _ _ =>
    NatTrans.ext (funext fun _ => Mod.hom_ext _ _ (Category.assoc _ _ _).symm)⟩⟩

end ColimitMod

section Borel

variable (G : SSet.{u}) [MonObj G]

/-- A map of simplicial sets with an action, from a map of simplicial sets that commutes with
the translations. -/
def homMk {M N : Mod SSet.{u} G} (f : M.X ⟶ N.X)
    (h : ∀ k (g : G.obj k) (x : M.X.obj k),
      f.app k (smulApp G M.X g x) = smulApp G N.X g (f.app k x)) : M ⟶ N :=
  Mod.Hom.mk' f ((isModHom_iff_smulApp G M.X N.X f).2 h).smul_hom

/-- The action on the resolution of a diagram of simplicial sets with an action: the chains of
the index category are kept and `G` acts on the simplices of the values. -/
@[instance_reducible]
def resolutionModObj (F : J ⥤ Mod SSet.{u} G) (j : J) :
    ModObj G ((resolution (F ⋙ Mod.forget G)).obj j) where
  smul :=
    { app := fun k => ↾fun p => ⟨homotopyColimit.smulSimplex G F p.1 p.2.1, p.2.2⟩
      naturality := fun k k' θ => by
        ext p
        exact Sigma.ext (homotopyColimit.map_smulSimplex G F θ p.1 p.2.1).symm HEq.rfl }
  one_smul := by
    ext k p
    exact Sigma.ext (homotopyColimit.smulSimplex_one G F p.2.1) HEq.rfl
  mul_smul := by
    ext k p
    exact Sigma.ext (homotopyColimit.smulSimplex_mul G F p.1.1 p.1.2 p.2.1) HEq.rfl

/-- The map of resolutions induced by a map of diagrams. -/
def resolutionMap {F F' : J ⥤ SSet.{u}} (φ : F ⟶ F') : resolution F ⟶ resolution F' where
  app j :=
    { app := fun k => ↾fun a => ⟨a.1 ⋙
        NatTrans.mapElements (((flipFunctor J SimplexCategoryᵒᵖ (Type u)).map φ).app k), a.2⟩
      naturality := fun k k' θ => by
        ext a
        let c : ((homotopyColimit J).obj F).obj k := a.1
        refine Sigma.ext ?_ HEq.rfl
        exact NatTrans.naturality_apply ((homotopyColimit J).map φ) θ c }

/-- The resolution of a diagram of simplicial sets with an action of `G`: the bar resolution
times the universal space. -/
def borelResolution : (J ⥤ Mod SSet.{u} G) ⥤ (J ⥤ Mod SSet.{u} G) where
  obj F :=
    { obj := fun j =>
        letI := resolutionModObj G F j
        { X := (resolution (F ⋙ Mod.forget G)).obj j ⊗ homotopyFixedPoints.universalSpace G
          mod := tensorModObj G _ _ }
      map := fun {j j'} h =>
        letI := resolutionModObj G F j
        letI := resolutionModObj G F j'
        letI : ModObj G ((resolution (F ⋙ Mod.forget G)).obj j ⊗
            homotopyFixedPoints.universalSpace G) := tensorModObj G _ _
        letI : ModObj G ((resolution (F ⋙ Mod.forget G)).obj j' ⊗
            homotopyFixedPoints.universalSpace G) := tensorModObj G _ _
        Mod.Hom.mk' ((resolution (F ⋙ Mod.forget G)).map h ▷
            homotopyFixedPoints.universalSpace G)
          ((isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl).smul_hom
      map_id := fun j => Mod.hom_ext _ _ (by
        change (resolution (F ⋙ Mod.forget G)).map (𝟙 j) ▷ _ = 𝟙 _
        rw [CategoryTheory.Functor.map_id, id_whiskerRight])
      map_comp := fun h h' => Mod.hom_ext _ _ (by
        change (resolution (F ⋙ Mod.forget G)).map (h ≫ h') ▷ _ = (_ ▷ _) ≫ (_ ▷ _)
        rw [CategoryTheory.Functor.map_comp, comp_whiskerRight]) }
  map {F F'} φ :=
    { app := fun j =>
        letI := resolutionModObj G F j
        letI := resolutionModObj G F' j
        letI : ModObj G ((resolution (F ⋙ Mod.forget G)).obj j ⊗
            homotopyFixedPoints.universalSpace G) := tensorModObj G _ _
        letI : ModObj G ((resolution (F' ⋙ Mod.forget G)).obj j ⊗
            homotopyFixedPoints.universalSpace G) := tensorModObj G _ _
        Mod.Hom.mk' ((resolutionMap (Functor.whiskerRight φ (Mod.forget G))).app j ▷
            homotopyFixedPoints.universalSpace G)
          ((isModHom_iff_smulApp G _ _ _).2 fun k g p => by
            refine Prod.ext ?_ rfl
            exact Sigma.ext (homotopyColimit.map_smulSimplex_of_hom G φ g _) HEq.rfl).smul_hom
      naturality := fun j j' h => Mod.hom_ext _ _ (by
        ext k p <;> rfl) }
  map_id F := NatTrans.ext (funext fun j => Mod.hom_ext _ _ (by
    ext k p <;> rfl))
  map_comp φ ψ := NatTrans.ext (funext fun j => Mod.hom_ext _ _ (by
    ext k p <;> rfl))

/-- The augmentation of the resolution commutes with the action. -/
theorem augmentation_smul (F : J ⥤ Mod SSet.{u} G) (j : J) {k : SimplexCategoryᵒᵖ} (g : G.obj k)
    (a : ((resolution (F ⋙ Mod.forget G)).obj j).obj k) :
    (augmentation (F ⋙ Mod.forget G) j).app k
        ⟨homotopyColimit.smulSimplex G F g a.1, a.2⟩ =
      smulApp G (F.obj j).X g ((augmentation (F ⋙ Mod.forget G) j).app k a) := by
  let a₁ : Σ c : Fin (k.unop.len + 1) ⥤ ((F ⋙ Mod.forget G).flip.obj k).Elements,
    (c.obj (Fin.last k.unop.len)).1 ⟶ j := a
  let m := (a₁.1.map (homOfLE (Fin.le_last (0 : Fin (k.unop.len + 1))))).1 ≫ a₁.2
  refine (augmentation_apply (F ⋙ Mod.forget G) j _).trans ?_
  refine Eq.trans ?_ (congrArg (smulApp G (F.obj j).X g)
    (augmentation_apply (F ⋙ Mod.forget G) j a).symm)
  exact (isModHom_iff_smulApp G (F.obj (a₁.1.obj 0).1).X (F.obj j).X (F.map m).hom).1
    inferInstance k g (a₁.1.obj 0).2

/-- The augmentation of the resolution of diagrams of simplicial sets with an action. -/
noncomputable def borelAugmentation : borelResolution (J := J) G ⟶ 𝟭 (J ⥤ Mod SSet.{u} G) where
  app F :=
    { app := fun j =>
        homMk G (M := ((borelResolution G).obj F).obj j) (N := F.obj j)
          (fst _ _ ≫ (augmentationHom (F ⋙ Mod.forget G)).app j)
          (fun k g p => augmentation_smul G F j g p.1)
      naturality := fun j j' h => Mod.hom_ext _ _
        (congrArg (fst _ _ ≫ ·) ((augmentationHom (F ⋙ Mod.forget G)).naturality h)) }
  naturality F F' φ := NatTrans.ext (funext fun j => Mod.hom_ext _ _ (by
    ext k p
    let a : ((resolution (F ⋙ Mod.forget G)).obj j).obj k :=
      (p : ((resolution (F ⋙ Mod.forget G)).obj j).obj k ×
        (homotopyFixedPoints.universalSpace G).obj k).1
    let a₁ : Σ c : Fin (k.unop.len + 1) ⥤ ((F ⋙ Mod.forget G).flip.obj k).Elements,
      (c.obj (Fin.last k.unop.len)).1 ⟶ j := a
    change (augmentation (F' ⋙ Mod.forget G) j).app k
        (((resolutionMap (Functor.whiskerRight φ (Mod.forget G))).app j).app k a) =
      (φ.app j).hom.app k ((augmentation (F ⋙ Mod.forget G) j).app k a)
    rw [augmentation_apply]
    refine Eq.trans ?_ (congrArg ((φ.app j).hom.app k)
      (augmentation_apply (F ⋙ Mod.forget G) j a).symm)
    exact (congrArg (fun ψ : (F.obj (a₁.1.obj 0).1).X ⟶ (F'.obj j).X => ψ.app k (a₁.1.obj 0).2)
      (congrArg Mod.Hom.hom (φ.naturality
        ((a₁.1.map (homOfLE (Fin.le_last (0 : Fin (k.unop.len + 1))))).1 ≫ a₁.2)))).symm))

/-- The map from the Borel homotopy colimit to the vertex of a cocone. -/
def descBorel {F : J ⥤ Mod SSet.{u} G} {K : Mod SSet.{u} G} (α : F ⟶ (Functor.const J).obj K) :
    (borelHomotopyColimit J G).obj F ⟶ K :=
  homMk G (M := (borelHomotopyColimit J G).obj F) (N := K)
    (fst _ _ ≫ (homotopyColimit J).map (X := F ⋙ Mod.forget G) (Y := (Functor.const J).obj K.X)
      (Functor.whiskerRight α (Mod.forget G)) ≫ toConst K.X)
    fun k g _ => (isModHom_iff_smulApp G _ _ (α.app _).hom).1 inferInstance k g _

/-- The colimit cocone of the resolution. -/
def borelResolutionCocone (F : J ⥤ Mod SSet.{u} G) : Cocone ((borelResolution G).obj F) where
  pt := (borelHomotopyColimit J G).obj F
  ι :=
    { app := fun j =>
        Mod.Hom.mk' (M := ((borelResolution G).obj F).obj j)
          (N := (borelHomotopyColimit J G).obj F)
          ((resolutionCocone (F ⋙ Mod.forget G)).ι.app j ▷ homotopyFixedPoints.universalSpace G)
          ((isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl).smul_hom
      naturality := fun j j' h => Mod.hom_ext _ _ (by
        ext k p
        rfl) }

/-- The Borel homotopy colimit is the colimit of the resolution. -/
def isColimitBorelResolution (F : J ⥤ Mod SSet.{u} G) :
    IsColimit (borelResolutionCocone G F) where
  desc s :=
    homMk G (M := (borelHomotopyColimit J G).obj F) (N := s.pt)
      { app := fun k => ↾fun p => (s.ι.app _).hom.app k (⟨p.1, 𝟙 _⟩, p.2)
        naturality := fun k k' θ => by
          ext p
          let c : Fin (k.unop.len + 1) ⥤ ((F ⋙ Mod.forget G).flip.obj k).Elements := p.1
          let g := (c.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last k'.unop.len))))).1
          let x : (((borelResolution G).obj F).obj (c.obj (Fin.last k.unop.len)).1).X.obj k :=
            (((⟨c, 𝟙 _⟩, p.2) :
              ((resolution (F ⋙ Mod.forget G)).obj (c.obj (Fin.last k.unop.len)).1).obj k ×
                (homotopyFixedPoints.universalSpace G).obj k))
          refine Eq.trans ?_ (NatTrans.naturality_apply
            (s.ι.app (c.obj (Fin.last k.unop.len)).1).hom θ x)
          refine (congrArg (fun φ => φ.hom.app k'
            ((⟨((homotopyColimit J).obj (F ⋙ Mod.forget G)).map θ p.1, 𝟙 _⟩,
              (homotopyFixedPoints.universalSpace G).map θ p.2) :
              (((borelResolution G).obj F).obj _).X.obj k')) (s.w g)).symm.trans ?_
          refine congrArg ((s.ι.app _).hom.app k') (Prod.ext (Sigma.ext rfl (heq_of_eq ?_)) rfl)
          exact (Category.id_comp g).trans (Category.comp_id g).symm }
      fun k g p => by
        let c : Fin (k.unop.len + 1) ⥤ ((F ⋙ Mod.forget G).flip.obj k).Elements := p.1
        let x : (((borelResolution G).obj F).obj (c.obj (Fin.last k.unop.len)).1).X.obj k :=
          (((⟨c, 𝟙 _⟩, p.2) :
            ((resolution (F ⋙ Mod.forget G)).obj (c.obj (Fin.last k.unop.len)).1).obj k ×
              (homotopyFixedPoints.universalSpace G).obj k))
        exact (isModHom_iff_smulApp G (((borelResolution G).obj F).obj _).X s.pt.X
          (s.ι.app (c.obj (Fin.last k.unop.len)).1).hom).1 inferInstance k g x
  fac s j := Mod.hom_ext _ _ (by
    ext k p
    let a : Σ c : Fin (k.unop.len + 1) ⥤ ((F ⋙ Mod.forget G).flip.obj k).Elements,
      (c.obj (Fin.last k.unop.len)).1 ⟶ j := p.1
    refine (congrArg (fun φ => φ.hom.app k
      ((⟨a.1, 𝟙 _⟩, p.2) : (((borelResolution G).obj F).obj _).X.obj k)) (s.w a.2)).symm.trans ?_
    exact congrArg ((s.ι.app j).hom.app k)
      (Prod.ext (Sigma.ext rfl (heq_of_eq (Category.id_comp a.2))) rfl))
  uniq s m hm := Mod.hom_ext _ _ (by
    ext k p
    exact congrArg (fun φ => φ.hom.app k (⟨p.1, 𝟙 _⟩, p.2)) (hm _))

end Borel

section TotalDerived

variable (G : SSet.{u}) [GrpObj G]

/-- The Borel homotopy colimit is the total left derived functor of every left adjoint `B` of
the constant diagram functor, at every class `W` of maps that contains the objectwise weak
equivalences and is inverted by it. -/
theorem exists_isLeftDerivedFunctor {W : MorphismProperty (J ⥤ Mod SSet.{u} G)}
    (hle : ∀ ⦃F F' : J ⥤ Mod SSet.{u} G⦄ (φ : F ⟶ F'),
      (∀ j, IsEquivariantWeakEquivalence (φ.app j)) → W φ)
    (hinv : ∀ ⦃F F' : J ⥤ Mod SSet.{u} G⦄ (φ : F ⟶ F'), W φ →
      IsEquivariantWeakEquivalence ((borelHomotopyColimit J G).map φ))
    {B : (J ⥤ Mod SSet.{u} G) ⥤ Mod SSet.{u} G} (adj : B ⊣ Functor.const J) :
    let V : MorphismProperty (Mod SSet.{u} G) := fun _ _ f => IsEquivariantWeakEquivalence f
    ∃ (LB : W.Localization ⥤ V.Localization)
      (e : W.Q ⋙ LB ≅ borelHomotopyColimit J G ⋙ V.Q) (τ : borelHomotopyColimit J G ⟶ B),
        LB.IsLeftDerivedFunctor
          (e.hom ≫ Functor.whiskerRight τ V.Q : W.Q ⋙ LB ⟶ B ⋙ V.Q) W := by
  intro V
  have hinv' : W.IsInvertedBy (borelHomotopyColimit J G ⋙ V.Q) := fun _ _ φ h =>
    Localization.inverts V.Q V ((borelHomotopyColimit J G).map φ) (hinv φ h)
  let τ : borelHomotopyColimit J G ⟶ B :=
    { app := fun F => descBorel G (adj.unit.app F)
      naturality := fun F F' φ => Mod.hom_ext _ _ (by
        ext k p
        exact congrArg (fun ψ : (F.obj (p.1.obj 0).1).X ⟶ (B.obj F').X =>
          ψ.app k (p.1.obj 0).2)
          (congrArg (fun α : F ⟶ (Functor.const J).obj (B.obj F') => (α.app (p.1.obj 0).1).hom)
            (adj.unit.naturality φ))) }
  let e : W.Q ⋙ Localization.lift _ hinv' W.Q ≅ borelHomotopyColimit J G ⋙ V.Q :=
    Localization.fac _ hinv' W.Q
  refine ⟨Localization.lift _ hinv' W.Q, e, τ, ?_⟩
  refine Functor.isLeftDerivedFunctor_of_isIso_app W.Q W (borelAugmentation G)
    (fun F => hle _ fun j => (isWeakEquivalence_fst_universalSpace G _).comp
      (isWeakEquivalence_augmentation (F ⋙ Mod.forget G) j)) _ _ fun F => ?_
  let R := (borelResolution G).obj F
  let κ : R ⟶ (Functor.const J).obj ((borelHomotopyColimit J G).obj F) :=
    (borelResolutionCocone G F).ι
  let d : B.obj R ⟶ (borelHomotopyColimit J G).obj F := (adj.homEquiv _ _).symm κ
  have hd : adj.unit.app R ≫ (Functor.const J).map d = κ :=
    (adj.homEquiv_unit R ((borelHomotopyColimit J G).obj F) d).symm.trans
      ((adj.homEquiv _ _).apply_symm_apply κ)
  let d' : (borelHomotopyColimit J G).obj F ⟶ B.obj R :=
    (isColimitBorelResolution G F).desc ⟨B.obj R, adj.unit.app R⟩
  have hd' : ∀ j, κ.app j ≫ d' = (adj.unit.app R).app j := fun j =>
    (isColimitBorelResolution G F).fac ⟨B.obj R, adj.unit.app R⟩ j
  have h₁ : d' ≫ d = 𝟙 _ := (isColimitBorelResolution G F).hom_ext fun j =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d) (hd' j)).trans
      ((congr_app hd j).trans (Category.comp_id _).symm))
  have h₂ : d ≫ d' = 𝟙 _ := by
    refine (adj.homEquiv _ _).injective ?_
    rw [adj.homEquiv_unit, adj.homEquiv_unit, CategoryTheory.Functor.map_comp, reassoc_of% hd,
      CategoryTheory.Functor.map_id]
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact NatTrans.ext (funext hd')
  have : IsIso d := ⟨d', h₂, h₁⟩
  have hτd : τ.app R ≫ d = descBorel G κ := Mod.hom_ext _ _ (by
    ext k p
    exact congrArg (fun ψ : (R.obj (p.1.obj 0).1).X ⟶ ((borelHomotopyColimit J G).obj F).X =>
      ψ.app k (p.1.obj 0).2) (congrArg Mod.Hom.hom (congr_app hd (p.1.obj 0).1)))
  let q : R ⋙ Mod.forget G ⟶ resolution (F ⋙ Mod.forget G) :=
    { app := fun j => fst _ _ }
  have hκ : IsWeakEquivalence (descBorel G κ).hom := by
    refine (isWeakEquivalence_fst_universalSpace G _).of_comp_right ?_
    have e₁ : (descBorel G κ).hom ≫ fst _ _ =
        fst _ _ ≫ (homotopyColimit J).map q ≫ collapse (F ⋙ Mod.forget G) := by
      ext k p
      rfl
    refine (congrArg IsWeakEquivalence e₁).mpr ?_
    exact (isWeakEquivalence_fst_universalSpace G _).comp
      ((isWeakEquivalence_homotopyColimit_map q fun j =>
        isWeakEquivalence_fst_universalSpace G _).comp (isWeakEquivalence_collapse _))
  have hd₀ : IsIso d.hom := ((Mod.forget G).mapIso (asIso d)).isIso_hom
  have hτ : V (τ.app R) := by
    refine (@isWeakEquivalence_of_isIso _ _ d.hom hd₀).of_comp_right ?_
    exact (congrArg IsWeakEquivalence (congrArg Mod.Hom.hom hτd)).mpr hκ
  have := Localization.inverts V.Q V _ hτ
  change IsIso (e.hom.app R ≫ V.Q.map (τ.app R))
  infer_instance

end TotalDerived

end HigherCat.borelHomotopyColimit
