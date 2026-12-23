import Canon.Lemmas.Homology.ConeFunctor

/-!
# Relations between cone functors

For additive endofunctors `F`, `G` of an abelian category with maps `ε : F ⟶ 𝟭`, `δ : G ⟶ 𝟭`,
the cone functors of `ε` and `δ` satisfy the braid relation as soon as `F ⋙ F` and `G ⋙ G`
split into the two evident summands, commute when `F ⋙ G` and `G ⋙ F` vanish, and the cone of
`η : 𝟭 ⟶ H` inverts the cone of `ε` up to shift when `F ⋙ H` and `H ⋙ F` split.

## Main results

* `CochainComplex.nonempty_braidIso`: the braid relation.
* `CochainComplex.nonempty_commIso`: the commutation.
* `CochainComplex.nonempty_compInvIso`, `CochainComplex.nonempty_invCompIso`: the inverse.
-/

open CategoryTheory Limits CochainComplex.HomComplex

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace CochainComplex

variable {F G H : C ⥤ C} [F.Additive] [G.Additive] [H.Additive] (ε : F ⟶ 𝟭 C) (δ : G ⟶ 𝟭 C)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Applying an additive functor to the cone of a natural transformation. -/
noncomputable def coneFunctorCompIso {S T : CochainComplex C ℤ ⥤ CochainComplex C ℤ}
    (τ : S ⟶ T) : coneFunctor τ ⋙ (extUp G) ≅ coneFunctor (Functor.whiskerRight τ (extUp G)) :=
  NatIso.ofComponents (fun K => mappingCone.mapHomologicalComplexIso (τ.app K) G) fun f =>
    mappingCone.mapHomologicalComplexIso_naturality _ _ _ _ (τ.naturality f).symm

/-- The square of the values of `ε` and `δ`, as a map of cones. -/
noncomputable def doubleConeNat :
    coneFunctor (Functor.whiskerRight (evaluationHom F ε) (extUp G)) ⟶ coneFunctor (evaluationHom F ε) :=
  coneFunctorMap { app := fun K => (evaluationHom G δ).app ((extUp F).obj K)
                   naturality := fun _ _ f => (evaluationHom G δ).naturality ((extUp F).map f) }
    { app := fun K => (evaluationHom G δ).app K
      naturality := fun _ _ f => (evaluationHom G δ).naturality f } (by
      ext K : 2
      exact (evaluationHom G δ).naturality ((evaluationHom F ε).app K))

/-- The cone of the square of the values of `ε` and `δ`. -/
noncomputable abbrev doubleCone : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  coneFunctor (doubleConeNat ε δ)

/-- The composite of two cone functors is the cone of the square. -/
noncomputable def doubleConeIso :
    coneFunctor (evaluationHom F ε) ⋙ coneFunctor (evaluationHom G δ) ≅ doubleCone ε δ :=
  (coneFunctorMapIso (τ := Functor.whiskerLeft (coneFunctor (evaluationHom F ε)) (evaluationHom G δ))
    (τ' := doubleConeNat ε δ) (coneFunctorCompIso _) (Functor.rightUnitor _) (by
      ext K : 2
      exact (Category.comp_id _).trans (evaluationHom_app_mappingCone ((evaluationHom F ε).app K) δ)) :)

/-- The map from `F G K⟦1⟧` to the cone of the square, given by the values of `ε` and `δ`. -/
noncomputable def crossNat :
    ((extUp G) ⋙ (extUp F)) ⋙ CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ⟶ doubleCone ε δ where
  app K := mappingCone.crossLift ((extUp G).map ((evaluationHom F ε).app K)) ((evaluationHom F ε).app K)
    ((evaluationHom G δ).app ((extUp F).obj K)) ((evaluationHom G δ).app K)
    ((evaluationHom G δ).naturality ((evaluationHom F ε).app K))
    ((evaluationHom F ε).app ((extUp G).obj K)) ((extUp F).map ((evaluationHom G δ).app K))
    ((evaluationHom F ε).naturality ((evaluationHom G δ).app K)).symm
  naturality _ _ f := (mappingCone.crossLift_map _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((extUp G).map ((extUp F).map f)) ((extUp G).map f) ((extUp F).map f) f ((extUp F).map ((extUp G).map f))
    (((extUp G).map_comp _ _).symm.trans
      ((congrArg (extUp G).map ((evaluationHom F ε).naturality f).symm).trans ((extUp G).map_comp _ _)))
    ((evaluationHom F ε).naturality f).symm ((doubleConeNat ε δ).naturality f).symm
    ((evaluationHom F ε).naturality ((extUp G).map f)).symm
    (((extUp F).map_comp _ _).symm.trans
      ((congrArg (extUp F).map ((evaluationHom G δ).naturality f).symm).trans ((extUp F).map_comp _ _)))).symm

/-- The common value of the two sides of the braid relation. -/
noncomputable abbrev crossCone : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  coneFunctor (crossNat ε δ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The symmetry of `crossCone`. -/
noncomputable def crossConeSwapIso : crossCone ε δ ≅ crossCone δ ε :=
  NatIso.ofComponents (fun K => (mappingCone.crossSwapIso
    ((extUp G).map ((evaluationHom F ε).app K)) ((evaluationHom F ε).app K) ((evaluationHom G δ).app ((extUp F).obj K))
    ((evaluationHom G δ).app K) ((evaluationHom G δ).naturality ((evaluationHom F ε).app K))
    ((evaluationHom F ε).app ((extUp G).obj K)) ((extUp F).map ((evaluationHom G δ).app K))
    ((evaluationHom F ε).naturality ((evaluationHom G δ).app K)).symm :)) fun f => by
    ext n
    simp [crossNat, doubleConeNat, coneFunctorMap, mappingCone.crossSwap, mappingCone.map,
      mappingCone.ext_from_iff _ (n + 1) n rfl,
      Cochain.leftShift_v _ 1 (-1) (show -2 + 1 = -1 by rfl) (n + 1) n (by lia) (n + 1 + 1)
        (by lia),
      Cochain.rightShift_v _ 1 (-1) (neg_add_cancel 1) (n + 1 + 1) (n + 1) (by lia) (n + 1 + 1)
        (by lia),
      Cochain.comp_v _ _ (show -1 + -1 = -2 by rfl) (n + 1 + 1) (n + 1) n (by lia) (by lia),
      mappingCone.ext_from_iff _ (n + 1 + 1) (n + 1) rfl, shiftFunctorObjXIso]

/-- Splittings of `F ⋙ F` as `(F ⋙ G ⋙ F) ⊕ F`. -/
structure BraidSplitting where
  /-- The projection to `F ⋙ G ⋙ F`. -/
  r : ∀ X, F.obj (F.obj X) ⟶ F.obj (G.obj (F.obj X))
  /-- The section of `F ε`. -/
  t : ∀ X, F.obj X ⟶ F.obj (F.obj X)
  r_natural : ∀ ⦃X Y⦄ (f : X ⟶ Y),
    F.map (F.map f) ≫ r Y = r X ≫ F.map (G.map (F.map f))
  t_natural : ∀ ⦃X Y⦄ (f : X ⟶ Y), F.map f ≫ t Y = t X ≫ F.map (F.map f)
  a_r : ∀ X, F.map (δ.app (F.obj X)) ≫ r X = 𝟙 _
  t_map : ∀ X, t X ≫ F.map (ε.app X) = 𝟙 _
  t_app : ∀ X, t X ≫ ε.app (F.obj X) = 𝟙 _
  t_r : ∀ X, t X ≫ r X = 0
  total : ∀ X, r X ≫ (F.map (Y := F.obj X) (δ.app (F.obj X)) -
    F.map (δ.app (F.obj X) ≫ ε.app X) ≫ t X) + F.map (ε.app X) ≫ t X = 𝟙 _

variable {ε δ}

/-- The section of a splitting on complexes. -/
@[simps]
def BraidSplitting.tExt (s : BraidSplitting ε δ) : (extUp F) ⟶ (extUp F) ⋙ (extUp F) where
  app K :=
    { f := fun n => s.t (K.X n)
      comm' := fun i j _ => (s.t_natural (K.d i j)).symm }
  naturality K L f := by
    ext n
    exact s.t_natural (f.f n)

/-- The projection of a splitting on complexes. -/
@[simps]
def BraidSplitting.rExt (s : BraidSplitting ε δ) : (extUp F) ⋙ (extUp F) ⟶ (extUp F) ⋙ (extUp G) ⋙ (extUp F) where
  app K :=
    { f := fun n => s.r (K.X n)
      comm' := fun i j _ => (s.r_natural (K.d i j)).symm }
  naturality K L f := by
    ext n
    exact s.r_natural (f.f n)

variable (ε δ) in
/-- `F` applied to the square of the values of `ε` and `δ`, as a map of cones. -/
noncomputable def quadNat :
    coneFunctor (Functor.whiskerRight (Functor.whiskerRight (evaluationHom F ε) (extUp G)) (extUp F)) ⟶
      coneFunctor (Functor.whiskerRight (evaluationHom F ε) (extUp F)) :=
  coneFunctorMap
    { app := fun K => (extUp F).map ((evaluationHom G δ).app ((extUp F).obj K))
      naturality := fun _ _ f => ((extUp F).map_comp _ _).symm.trans
        ((congrArg (extUp F).map ((evaluationHom G δ).naturality ((extUp F).map f))).trans ((extUp F).map_comp _ _)) }
    { app := fun K => (extUp F).map ((evaluationHom G δ).app K)
      naturality := fun _ _ f => ((extUp F).map_comp _ _).symm.trans
        ((congrArg (extUp F).map ((evaluationHom G δ).naturality f)).trans ((extUp F).map_comp _ _)) }
    (by
      ext K : 2
      exact ((extUp F).map_comp _ _).symm.trans
        ((congrArg (extUp F).map ((evaluationHom G δ).naturality ((evaluationHom F ε).app K))).trans
          ((extUp F).map_comp _ _)))

variable (ε δ) in
/-- `F` applied to the double cone is the cone of `quadNat`. -/
noncomputable def quadIso : doubleCone ε δ ⋙ (extUp F) ≅ coneFunctor (quadNat ε δ) :=
  coneFunctorCompIso _ ≪≫ coneFunctorMapIso (coneFunctorCompIso _) (coneFunctorCompIso _) (by
    ext K : 2
    exact mappingCone.mapHomologicalComplexIso_naturality _ _ _ _
      ((evaluationHom G δ).naturality ((evaluationHom F ε).app K)))

/-- The equivalence from `F G K⟦1⟧` to the cone of `quadNat`. -/
noncomputable def quadLift (s : BraidSplitting ε δ) :
    ((extUp G) ⋙ (extUp F)) ⋙ CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ⟶
      coneFunctor (quadNat ε δ) where
  app K :=
    mappingCone.crossLift ((extUp F).map ((extUp G).map ((evaluationHom F ε).app K)))
      ((extUp F).map ((evaluationHom F ε).app K)) ((extUp F).map ((evaluationHom G δ).app ((extUp F).obj K)))
      ((extUp F).map ((evaluationHom G δ).app K))
      (((extUp F).map_comp _ _).symm.trans
          ((congrArg (extUp F).map ((evaluationHom G δ).naturality ((evaluationHom F ε).app K))).trans
            ((extUp F).map_comp _ _)))
      (𝟙 _) ((extUp F).map ((evaluationHom G δ).app K) ≫ s.tExt.app K)
      (by
        ext n
        have h := s.t_map (K.X n)
        simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, evaluationHom_app_f,
          BraidSplitting.tExt_app_f, Category.assoc, Category.id_comp]
        exact ((congrArg (F.map (δ.app (K.X n)) ≫ ·) h).trans (Category.comp_id _)).symm)
  naturality K L f := (mappingCone.crossLift_map _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((extUp F).map ((extUp G).map ((extUp F).map f))) ((extUp F).map ((extUp G).map f))
    ((extUp F).map ((extUp F).map f)) ((extUp F).map f) ((extUp F).map ((extUp G).map f))
    ((Functor.whiskerRight (Functor.whiskerRight (evaluationHom F ε) (extUp G)) (extUp F)).naturality f).symm
    ((Functor.whiskerRight (evaluationHom F ε) (extUp F)).naturality f).symm
    ((quadNat ε δ).naturality f).symm (by simp)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (s.tExt.naturality f).symm).trans ?_)
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (((extUp F).map_comp _ _).symm.trans ((congrArg (extUp F).map
          ((evaluationHom G δ).naturality f).symm).trans ((extUp F).map_comp _ _))))).trans
        (Category.assoc _ _ _))).symm

/-- The map from `F G K⟦1⟧` to `F` applied to the composite of the two cone functors. -/
noncomputable def tripleLift (s : BraidSplitting ε δ) :
    ((extUp G) ⋙ (extUp F)) ⋙ CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ⟶
      (coneFunctor (evaluationHom F ε) ⋙ coneFunctor (evaluationHom G δ)) ⋙ (extUp F) :=
  quadLift s ≫ (quadIso ε δ).inv ≫ Functor.whiskerRight (doubleConeIso ε δ).inv (extUp F)

theorem quasiIso_tripleLift (s : BraidSplitting ε δ) (K : CochainComplex C ℤ) :
    QuasiIso ((tripleLift s).app K) := by
  have : QuasiIso ((quadLift s).app K) := by
    let e := (mappingCone.crossHomotopyEquiv ((extUp F).map ((extUp G).map ((evaluationHom F ε).app K)))
      ((extUp F).map ((evaluationHom F ε).app K)) ((extUp F).map ((evaluationHom G δ).app ((extUp F).obj K)))
      ((extUp F).map ((evaluationHom G δ).app K))
      (((extUp F).map_comp _ _).symm.trans
        ((congrArg (extUp F).map ((evaluationHom G δ).naturality ((evaluationHom F ε).app K))).trans
          ((extUp F).map_comp _ _)))
      (s.rExt.app K) (s.tExt.app K)
      (by ext n; simpa using! s.a_r (K.X n)) (by ext n; simpa using! s.t_map (K.X n))
      (by ext n; simpa using! s.t_r (K.X n))
      (by
        ext n
        have h := s.total (K.X n)
        simp [-NatTrans.naturality, -NatTrans.naturality_assoc] at h ⊢
        exact h))
    exact e.quasiIso_hom
  dsimp only [tripleLift, NatTrans.comp_app]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem crossNat_comp (s : BraidSplitting ε δ) :
    crossNat ε δ ≫ (doubleConeIso ε δ).inv =
      tripleLift s ≫ Functor.whiskerLeft (coneFunctor (evaluationHom F ε) ⋙ coneFunctor (evaluationHom G δ))
        (evaluationHom F ε) ≫ (Functor.rightUnitor _).hom := by
  ext K : 2
  have key : (quadLift s).app K ≫ (quadIso ε δ).inv.app K ≫
      (evaluationHom F ε).app ((doubleCone ε δ).obj K) = (crossNat ε δ).app K := by
    have hq : (quadIso ε δ).inv.app K =
        mappingCone.map ((quadNat ε δ).app K) ((extUp F).map ((doubleConeNat ε δ).app K))
            (mappingCone.mapHomologicalComplexIso ((extUp G).map ((evaluationHom F ε).app K)) F).inv
            (mappingCone.mapHomologicalComplexIso ((evaluationHom F ε).app K) F).inv
            ((Iso.comp_inv_eq _).2 (((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2
              (mappingCone.mapHomologicalComplexIso_naturality _ _ _ _
                ((evaluationHom G δ).naturality ((evaluationHom F ε).app K))))).symm)) ≫
          (mappingCone.mapHomologicalComplexIso ((doubleConeNat ε δ).app K) F).inv := rfl
    ext n
    simp [quadLift, crossNat, hq, quadNat, coneFunctorMap, doubleConeNat,
      mappingCone.mapHomologicalComplexIso,
      mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl,
      mappingCone.mapHomologicalComplexXIso_eq _ _ (n + 1) (n + 1 + 1) rfl,
      mappingCone.crossLift_f, mappingCone.map, -NatTrans.naturality, -NatTrans.naturality_assoc]
    have h₁ : ∀ X, s.t X ≫ ε.app (F.obj X) = 𝟙 _ := s.t_app
    simp [reassoc_of% h₁]
  have h := (evaluationHom F ε).naturality ((doubleConeIso ε δ).inv.app K)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
  refine ((congrArg (· ≫ _) key.symm).trans ?_).trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)
  simp only [tripleLift, NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·) h.symm

/-- The comparison of `crossCone` with the threefold composite. -/
noncomputable def tripleMap (s : BraidSplitting ε δ) :
    crossCone ε δ ⟶ coneFunctor (evaluationHom F ε) ⋙ coneFunctor (evaluationHom G δ) ⋙ coneFunctor (evaluationHom F ε) :=
  (coneFunctorMap (τ := crossNat ε δ)
    (τ' := Functor.whiskerLeft (coneFunctor (evaluationHom F ε) ⋙ coneFunctor (evaluationHom G δ)) (evaluationHom F ε))
    (tripleLift s) ((doubleConeIso ε δ).inv ≫ (Functor.rightUnitor _).inv)
    (by rw [reassoc_of% (crossNat_comp s)]; simp) :)

theorem quasiIso_tripleMap (s : BraidSplitting ε δ) (K : CochainComplex C ℤ) :
    QuasiIso ((tripleMap s).app K) := by
  have := quasiIso_tripleLift s K
  dsimp only [tripleMap, coneFunctorMap]
  exact DerivedCategory.quasiIso_mappingCone_map _ _ _ _ _

/-- Two cone functors with split squares satisfy the braid relation in the derived category. -/
theorem nonempty_braidIso [HasDerivedCategory.{w} C] (s : BraidSplitting ε δ)
    (s' : BraidSplitting δ ε) :
    Nonempty ((coneFunctor (evaluationHom F ε) ⋙ coneFunctor (evaluationHom G δ) ⋙ coneFunctor (evaluationHom F ε)) ⋙
        DerivedCategory.Q ≅
      (coneFunctor (evaluationHom G δ) ⋙ coneFunctor (evaluationHom F ε) ⋙ coneFunctor (evaluationHom G δ)) ⋙
        DerivedCategory.Q) :=
  ⟨(DerivedCategory.whiskerQIso _ (quasiIso_tripleMap s)).symm ≪≫
    Functor.isoWhiskerRight (crossConeSwapIso ε δ) _ ≪≫
    DerivedCategory.whiskerQIso _ (quasiIso_tripleMap s')⟩

variable (ε δ)

/-- The inclusion of the cone of the square in `crossCone`. -/
noncomputable def crossInr : doubleCone ε δ ⟶ crossCone ε δ where
  app K := mappingCone.inr ((crossNat ε δ).app K)
  naturality _ _ f := ((mappingCone.triangleMap _ _ _ _
    ((crossNat ε δ).naturality f).symm).comm₂).symm

/-- If `F ⋙ G` is zero, `crossCone` is the cone of the square. -/
theorem quasiIso_crossInr (hGF : ∀ X, IsZero (F.obj (G.obj X))) (K : CochainComplex C ℤ) :
    QuasiIso ((crossInr ε δ).app K) := by
  have hz : ∀ n, IsZero (((((extUp G) ⋙ (extUp F)) ⋙
      CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).obj K).X n) := fun _ => hGF _
  have hz' : ∀ {M : CochainComplex C ℤ} (x y : (((extUp G) ⋙ (extUp F)) ⋙
      CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)).obj K ⟶ M), x = y := fun x y =>
    HomologicalComplex.hom_ext _ _ fun n => (hz n).eq_of_src _ _
  let e := mappingCone.splitHomotopyEquiv ((crossNat ε δ).app K) (𝟙 _) 0 (𝟙 _) (hz' _ _)
    (Category.comp_id _) (hz' _ _) (by simp)
  have h : (crossInr ε δ).app K = e.hom := (Category.id_comp _).symm
  rw [h]
  exact e.quasiIso_hom

/-- Two cone functors of vanishing composites commute in the derived category. -/
theorem nonempty_commIso [HasDerivedCategory.{w} C] (hFG : ∀ X, IsZero (G.obj (F.obj X)))
    (hGF : ∀ X, IsZero (F.obj (G.obj X))) :
    Nonempty ((coneFunctor (evaluationHom F ε) ⋙ coneFunctor (evaluationHom G δ)) ⋙ DerivedCategory.Q ≅
      (coneFunctor (evaluationHom G δ) ⋙ coneFunctor (evaluationHom F ε)) ⋙ DerivedCategory.Q) :=
  ⟨Functor.isoWhiskerRight (doubleConeIso ε δ) _ ≪≫
    DerivedCategory.whiskerQIso (crossInr ε δ) (quasiIso_crossInr ε δ hGF) ≪≫
    Functor.isoWhiskerRight (crossConeSwapIso ε δ) _ ≪≫
    (DerivedCategory.whiskerQIso (crossInr δ ε) (quasiIso_crossInr δ ε hFG)).symm ≪≫
    Functor.isoWhiskerRight (doubleConeIso δ ε).symm _⟩

section inverse

variable (η : 𝟭 C ⟶ H)

/-- Splittings of `F ⋙ H` as `F ⊕ H` and of `H ⋙ F` as `F ⊕ H`. -/
structure InverseSplitting where
  /-- The projection of `H (F X)` to `F X`. -/
  r : ∀ X, H.obj (F.obj X) ⟶ F.obj X
  /-- The section of `H ε`. -/
  t : ∀ X, H.obj X ⟶ H.obj (F.obj X)
  /-- The projection of `F (H X)` to `F X`. -/
  r' : ∀ X, F.obj (H.obj X) ⟶ F.obj X
  /-- The section of `ε` at `H X`. -/
  t' : ∀ X, H.obj X ⟶ F.obj (H.obj X)
  t_natural : ∀ ⦃X Y⦄ (f : X ⟶ Y), H.map f ≫ t Y = t X ≫ H.map (F.map f)
  r_natural : ∀ ⦃X Y⦄ (f : X ⟶ Y), H.map (F.map f) ≫ r Y = r X ≫ F.map f
  r'_natural : ∀ ⦃X Y⦄ (f : X ⟶ Y), F.map (H.map f) ≫ r' Y = r' X ≫ F.map f
  t'_natural : ∀ ⦃X Y⦄ (f : X ⟶ Y), H.map f ≫ t' Y = t' X ≫ F.map (H.map f)
  a_r : ∀ X, η.app (F.obj X) ≫ r X = 𝟙 _
  t_map : ∀ X, t X ≫ H.map (ε.app X) = 𝟙 _
  t_r : ∀ X, t X ≫ r X = 0
  total : ∀ X, r X ≫ (η.app (F.obj X) - η.app (F.obj X) ≫ H.map (ε.app X) ≫ t X) +
    H.map (ε.app X) ≫ t X = 𝟙 _
  map_r' : ∀ X, F.map (η.app X) ≫ r' X = 𝟙 _
  t'_app : ∀ X, t' X ≫ ε.app (H.obj X) = 𝟙 _
  t'_r' : ∀ X, t' X ≫ r' X = 0
  total' : ∀ X, r' X ≫ F.map (η.app X) +
    (ε.app (H.obj X) - r' X ≫ F.map (η.app X) ≫ ε.app (H.obj X)) ≫ t' X = 𝟙 _

variable {ε η}

/-- The projection of a splitting on complexes. -/
@[simps]
def InverseSplitting.rExt (s : InverseSplitting ε η) : (extUp F) ⋙ (extUp H) ⟶ (extUp F) where
  app K :=
    { f := fun n => s.r (K.X n)
      comm' := fun i j _ => (s.r_natural (K.d i j)).symm }
  naturality K L f := by ext n; exact s.r_natural (f.f n)

/-- The section of a splitting on complexes. -/
@[simps]
def InverseSplitting.tExt (s : InverseSplitting ε η) : (extUp H) ⟶ (extUp F) ⋙ (extUp H) where
  app K :=
    { f := fun n => s.t (K.X n)
      comm' := fun i j _ => (s.t_natural (K.d i j)).symm }
  naturality K L f := by ext n; exact s.t_natural (f.f n)

/-- The second projection of a splitting on complexes. -/
@[simps]
def InverseSplitting.rExt' (s : InverseSplitting ε η) : (extUp H) ⋙ (extUp F) ⟶ (extUp F) where
  app K :=
    { f := fun n => s.r' (K.X n)
      comm' := fun i j _ => (s.r'_natural (K.d i j)).symm }
  naturality K L f := by ext n; exact s.r'_natural (f.f n)

/-- The second section of a splitting on complexes. -/
@[simps]
def InverseSplitting.tExt' (s : InverseSplitting ε η) : (extUp H) ⟶ (extUp H) ⋙ (extUp F) where
  app K :=
    { f := fun n => s.t' (K.X n)
      comm' := fun i j _ => (s.t'_natural (K.d i j)).symm }
  naturality K L f := by ext n; exact s.t'_natural (f.f n)

variable (ε η) in
/-- The square of the values of `η` at the cone of `ε`, as a map of cones. -/
noncomputable def invDoubleNat :
    coneFunctor (evaluationHom F ε) ⟶ coneFunctor (Functor.whiskerRight (evaluationHom F ε) (extUp H)) :=
  coneFunctorMap
    { app := fun K => (fromId H η).app ((extUp F).obj K)
      naturality := fun _ _ f => (fromId H η).naturality ((extUp F).map f) }
    { app := fun K => (fromId H η).app K
      naturality := fun _ _ f => (fromId H η).naturality f } (by
      ext K : 2
      exact (fromId H η).naturality ((evaluationHom F ε).app K))

variable (ε η) in
/-- The cone of `η` after the cone of `ε` is the cone of the square. -/
noncomputable def invDoubleConeIso :
    coneFunctor (evaluationHom F ε) ⋙ coneFunctor (fromId H η) ≅ coneFunctor (invDoubleNat ε η) :=
  (coneFunctorMapIso (τ := Functor.whiskerLeft (coneFunctor (evaluationHom F ε)) (fromId H η))
    (τ' := invDoubleNat ε η) (Functor.rightUnitor _) (coneFunctorCompIso _) (by
      ext K : 2
      exact (fromId_app_mappingCone ((evaluationHom F ε).app K) η).trans (Category.id_comp _).symm) :)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The shift maps to the cone of `η` after the cone of `ε`. -/
noncomputable def invLift (s : InverseSplitting ε η) :
    CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ⟶
      coneFunctor (invDoubleNat ε η) where
  app K := mappingCone.crossLift ((evaluationHom F ε).app K) ((extUp H).map ((evaluationHom F ε).app K))
    ((fromId H η).app ((extUp F).obj K)) ((fromId H η).app K)
    ((fromId H η).naturality ((evaluationHom F ε).app K)) (𝟙 K) ((fromId H η).app K ≫ s.tExt.app K)
    (by
      ext n
      simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, fromId_app_f,
        evaluationHom_app_f, InverseSplitting.tExt_app_f, Category.assoc]
      exact (Category.id_comp _).trans
        ((congrArg (η.app (K.X n) ≫ ·) (s.t_map (K.X n))).trans (Category.comp_id _)).symm)
  naturality K L f := (mappingCone.crossLift_map _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((extUp F).map f) f ((extUp H).map ((extUp F).map f)) ((extUp H).map f) f
    ((evaluationHom F ε).naturality f).symm
    ((Functor.whiskerRight (evaluationHom F ε) (extUp H)).naturality f).symm
    ((invDoubleNat ε η).naturality f).symm (by simp) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (s.tExt.naturality f).symm).trans ?_)
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((fromId H η).naturality f).symm)).trans (Category.assoc _ _ _))).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem quasiIso_invLift (s : InverseSplitting ε η) (K : CochainComplex C ℤ) :
    QuasiIso ((invLift s).app K) := by
  let e := mappingCone.crossHomotopyEquiv ((evaluationHom F ε).app K) ((extUp H).map ((evaluationHom F ε).app K))
    ((fromId H η).app ((extUp F).obj K)) ((fromId H η).app K)
    ((fromId H η).naturality ((evaluationHom F ε).app K)) (s.rExt.app K) (s.tExt.app K)
    (by ext n; simpa using! s.a_r (K.X n)) (by ext n; simpa using! s.t_map (K.X n))
    (by ext n; simpa using! s.t_r (K.X n))
    (by
      ext n
      have h := s.total (K.X n)
      simp [-NatTrans.naturality, -NatTrans.naturality_assoc] at h ⊢
      exact h)
  exact e.quasiIso_hom

/-- The cone of `η` after the cone of `ε` is the shift in the derived category. -/
theorem nonempty_compInvIso [HasDerivedCategory.{w} C] (s : InverseSplitting ε η) :
    Nonempty ((coneFunctor (evaluationHom F ε) ⋙ coneFunctor (fromId H η)) ⋙ DerivedCategory.Q ≅
      CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ⋙ DerivedCategory.Q) :=
  ⟨Functor.isoWhiskerRight (invDoubleConeIso ε η) _ ≪≫
    (DerivedCategory.whiskerQIso (invLift s) (quasiIso_invLift s)).symm⟩

variable (ε η) in
/-- The square of the values of `ε` at the cone of `η`, as a map of cones. -/
noncomputable def compDoubleNat :
    coneFunctor (Functor.whiskerRight (fromId H η) (extUp F)) ⟶ coneFunctor (fromId H η) :=
  coneFunctorMap
    { app := fun K => (evaluationHom F ε).app K
      naturality := fun _ _ f => (evaluationHom F ε).naturality f }
    { app := fun K => (evaluationHom F ε).app ((extUp H).obj K)
      naturality := fun _ _ f => (evaluationHom F ε).naturality ((extUp H).map f) } (by
      ext K : 2
      exact (evaluationHom F ε).naturality ((fromId H η).app K))

variable (ε η) in
/-- The cone of `ε` after the cone of `η` is the cone of the square. -/
noncomputable def compDoubleConeIso :
    coneFunctor (fromId H η) ⋙ coneFunctor (evaluationHom F ε) ≅ coneFunctor (compDoubleNat ε η) :=
  (coneFunctorMapIso (τ := Functor.whiskerLeft (coneFunctor (fromId H η)) (evaluationHom F ε))
    (τ' := compDoubleNat ε η) (coneFunctorCompIso _) (Functor.rightUnitor _) (by
      ext K : 2
      exact (Category.comp_id _).trans (evaluationHom_app_mappingCone ((fromId H η).app K) ε)) :)

/-- The inclusion of the target of `η` in its cone. -/
noncomputable def fromIdInr (η : 𝟭 C ⟶ H) : (extUp H) ⟶ coneFunctor (fromId H η) where
  app K := mappingCone.inr ((fromId H η).app K)
  naturality _ _ f := ((mappingCone.triangleMap _ _ _ _
    ((fromId H η).naturality f).symm).comm₂).symm

/-- The complement of `F η`. -/
noncomputable def splitInr (s : InverseSplitting ε η) :
    (extUp H) ⟶ coneFunctor (Functor.whiskerRight (fromId H η) (extUp F)) :=
  { app := fun K => s.tExt'.app K ≫ mappingCone.inr ((extUp F).map ((fromId H η).app K))
    naturality := fun K L f => by
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (s.tExt'.naturality f))).trans ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
      exact ((mappingCone.triangleMap _ _ _ _
        ((Functor.whiskerRight (fromId H η) (extUp F)).naturality f).symm).comm₂).symm }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the cone of `inr` with the cone of `ε` after the cone of `η`. -/
noncomputable def compLift (s : InverseSplitting ε η) :
    coneFunctor (fromIdInr η) ⟶ coneFunctor (compDoubleNat ε η) :=
  coneFunctorMap (splitInr s) (𝟙 _) (by
    ext K : 2
    ext n
    have h : ∀ X, s.t' X ≫ ε.app (H.obj X) = 𝟙 _ := s.t'_app
    simp [fromIdInr, splitInr, compDoubleNat, coneFunctorMap, mappingCone.map,
      reassoc_of% h])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem quasiIso_compLift (s : InverseSplitting ε η) (K : CochainComplex C ℤ) :
    QuasiIso ((compLift s).app K) := by
  have : QuasiIso ((splitInr s).app K) := by
    let g₀ : (extUp F).obj ((extUp H).obj K) ⟶ (extUp H).obj K := (evaluationHom F ε).app ((extUp H).obj K)
    let g₁ : (extUp F).obj ((extUp H).obj K) ⟶ (extUp H).obj K :=
      s.rExt'.app K ≫ (extUp F).map ((fromId H η).app K) ≫ g₀
    let e := mappingCone.splitHomotopyEquiv ((extUp F).map ((fromId H η).app K)) (g₀ - g₁)
      (s.rExt'.app K) (s.tExt'.app K)
      (by ext n; simpa using! s.map_r' (K.X n))
      (by
        ext n
        have h : s.t' (K.X n) ≫ s.r' (K.X n) = 0 := s.t'_r' _
        simp [g₀, g₁, reassoc_of% h, -NatTrans.naturality, -NatTrans.naturality_assoc]
        exact s.t'_app (K.X n))
      (by
        ext n
        have h := s.map_r' (K.X n)
        simp [g₀, g₁, reassoc_of% h, -NatTrans.naturality, -NatTrans.naturality_assoc])
      (by
        ext n
        have h := s.total' (K.X n)
        simp [g₀, g₁, -NatTrans.naturality, -NatTrans.naturality_assoc] at h ⊢
        exact h)
    exact e.quasiIso_hom
  dsimp only [compLift, coneFunctorMap]
  exact DerivedCategory.quasiIso_mappingCone_map _ _ _ _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The cone of `inr` maps to the shift. -/
noncomputable def rotateNat (η : 𝟭 C ⟶ H) :
    coneFunctor (fromIdInr η) ⟶ CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ) where
  app K := (mappingCone.rotateHomotopyEquiv ((fromId H η).app K)).inv
  naturality K L f := by
    ext n
    simp [fromIdInr, mappingCone.map, mappingCone.rotateHomotopyEquiv,
      mappingCone.ext_from_iff _ (n + 1) n rfl]

/-- The cone of `ε` after the cone of `η` is the shift in the derived category. -/
theorem nonempty_invCompIso [HasDerivedCategory.{w} C] (s : InverseSplitting ε η) :
    Nonempty ((coneFunctor (fromId H η) ⋙ coneFunctor (evaluationHom F ε)) ⋙ DerivedCategory.Q ≅
      CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ⋙ DerivedCategory.Q) :=
  ⟨Functor.isoWhiskerRight (compDoubleConeIso ε η) _ ≪≫
    (DerivedCategory.whiskerQIso (compLift s) (quasiIso_compLift s)).symm ≪≫
    DerivedCategory.whiskerQIso (rotateNat η)
      (fun _ => (mappingCone.rotateHomotopyEquiv _).quasiIso_inv)⟩

end inverse

end CochainComplex
