/-
Ind-completion of balanced functors between central algebras in finitely cocomplete categories.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.MonoidalFunctor
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndCentral
import Canon.Lemmas.PrTensor.CentralTensorLinear

/-!
# Balanced functors between central algebras, on filtered diagrams

A braided tensor category acts on a central algebra through the central functor.  On filtered
diagrams this action, its associator and its unitor are those of the members.

* `HigherFusion.CentralAlgC.indBalanced`: a balanced functor between central algebras, applied to
  diagrams.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat IndDiagram

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

namespace HigherFusion.CentralAlgC

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensorCatC k} {C : CentralAlgC A₁ A₂}
  {D : CentralAlgC A₂ A₃} {E : CentralAlgC A₁ A₃}

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal
attribute [local instance] CentralAlgC.leftAction CentralAlgC.rightAction CentralAlg.leftAction
  CentralAlg.rightAction

theorem rightAction_map {m m' : C.carrier} (f : m ⟶ m') {a a' : A₂.carrier} (g : a ⟶ a') :
    f ⊙ᵣₘ g = f ▷ _ ≫ _ ◁
      (Functor.uncurry.obj (centralCurry C.functor)).map (Prod.mkHom (𝟙 (𝟙_ A₁.carrier)) g) :=
  (MonoidalRightAction.actionHom_def f g).trans
    (congrArg (f ▷ _ ≫ _ ◁ ·) (uncurry_centralCurry_map C.functor _).symm)

theorem leftAction_map {a a' : A₂.carrier} (f : a ⟶ a') {m m' : D.carrier} (g : m ⟶ m') :
    f ⊙ₗₘ g = (Functor.uncurry.obj (centralCurry D.functor)).map
      (Prod.mkHom f (𝟙 (𝟙_ A₃.carrier))) ▷ _ ≫ _ ◁ g :=
  (MonoidalLeftAction.actionHom_def f g).trans
    (congrArg (· ▷ _ ≫ _ ◁ g) (uncurry_centralCurry_map D.functor _).symm)

theorem rightAction_associator_hom (c : C.carrier) (b b' : A₂.carrier) :
    (αᵣ c b b').hom =
      c ◁ (δ C.right b b').f ≫ (α_ c (C.right.obj b).1 (C.right.obj b').1).inv :=
  congrArg (fun t => c ◁ t ≫ (α_ c (C.right.obj b).1 (C.right.obj b').1).inv)
    (Category.comp_id (δ C.right b b').f)

theorem rightAction_unitor_hom (c : C.carrier) :
    (ρᵣ c : c ⊙ᵣ 𝟙_ A₂.carrier ≅ c).hom = c ◁ (η C.right).f ≫ (ρ_ c).hom :=
  congrArg (fun t => c ◁ t ≫ (ρ_ c).hom) (Category.comp_id (η C.right).f)

theorem leftAction_associator_hom (c : D.carrier) (a a' : A₂.carrier) :
    (αₗ a a' c).hom =
      (δ D.left a a').f ▷ c ≫ (α_ (D.left.obj a).1 (D.left.obj a').1 c).hom :=
  congrArg (fun t => t ▷ c ≫ (α_ (D.left.obj a).1 (D.left.obj a').1 c).hom)
    (Category.comp_id (δ D.left a a').f)

theorem leftAction_unitor_hom (c : D.carrier) :
    (λₗ c : 𝟙_ A₂.carrier ⊙ₗ c ≅ c).hom = (η D.left).f ▷ c ≫ (λ_ c).hom :=
  congrArg (fun t => t ▷ c ≫ (λ_ c).hom) (Category.comp_id (η D.left).f)

theorem rep_right_δ (a b : IndDiagram A₂.carrier) (j : a.J) (l : b.J) :
    Rep (X := mapObj₂ (centralCurry C.functor) (𝟙_ _) (a ⊗ b))
      (Y := mapObj₂ (centralCurry C.functor) (𝟙_ _) a ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) b)
      (j := (⟨⟨⟩⟩, (j, l))) (k := ((⟨⟨⟩⟩, j), (⟨⟨⟩⟩, l)))
      (δ C.ind.right a b).f (δ C.right (a.F.obj j) (b.F.obj l)).f :=
  Rep.comp (rep_uncurry_centralCurry_map C.functor
    (s := Prod.mkHom (λ_ (𝟙_ (IndDiagram A₁.carrier))).inv (𝟙 (a ⊗ b)))
    (f := (λ_ (𝟙_ A₁.carrier)).inv) rfl (Rep.id (a ⊗ b) (j, l))) rfl

theorem rep_right_η : Rep (X := mapObj₂ (centralCurry C.functor) (𝟙_ (IndDiagram A₁.carrier))
      (𝟙_ (IndDiagram A₂.carrier)))
    (Y := 𝟙_ (IndDiagram C.carrier)) (j := (⟨⟨⟩⟩, ⟨⟨⟩⟩)) (k := ⟨⟨⟩⟩) (η C.ind.right).f
      (η C.right).f :=
  Rep.comp (rep_uncurry_centralCurry_map C.functor
    (s := 𝟙 (𝟙_ (IndDiagram A₁.carrier), 𝟙_ (IndDiagram A₂.carrier)))
    (Rep.id (𝟙_ (IndDiagram A₁.carrier)) ⟨⟨⟩⟩) (Rep.id (𝟙_ (IndDiagram A₂.carrier)) ⟨⟨⟩⟩)) rfl

theorem rep_left_δ (a b : IndDiagram A₂.carrier) (j : a.J) (l : b.J) :
    Rep (X := mapObj₂ (centralCurry D.functor) (a ⊗ b) (𝟙_ _))
      (Y := mapObj₂ (centralCurry D.functor) a (𝟙_ _) ⊗ mapObj₂ (centralCurry D.functor) b (𝟙_ _))
      (j := ((j, l), ⟨⟨⟩⟩)) (k := ((j, ⟨⟨⟩⟩), (l, ⟨⟨⟩⟩)))
      (δ D.ind.left a b).f (δ D.left (a.F.obj j) (b.F.obj l)).f :=
  Rep.comp (rep_uncurry_centralCurry_map D.functor
    (s := Prod.mkHom (𝟙 (a ⊗ b)) (λ_ (𝟙_ (IndDiagram A₃.carrier))).inv)
    (g := (λ_ (𝟙_ A₃.carrier)).inv) (Rep.id (a ⊗ b) (j, l)) rfl) rfl

theorem rep_left_η : Rep (X := mapObj₂ (centralCurry D.functor) (𝟙_ (IndDiagram A₂.carrier))
      (𝟙_ (IndDiagram A₃.carrier)))
    (Y := 𝟙_ (IndDiagram D.carrier)) (j := (⟨⟨⟩⟩, ⟨⟨⟩⟩)) (k := ⟨⟨⟩⟩) (η D.ind.left).f
      (η D.left).f :=
  Rep.comp (rep_uncurry_centralCurry_map D.functor
    (s := 𝟙 (𝟙_ (IndDiagram A₂.carrier), 𝟙_ (IndDiagram A₃.carrier)))
    (Rep.id (𝟙_ (IndDiagram A₂.carrier)) ⟨⟨⟩⟩) (Rep.id (𝟙_ (IndDiagram A₃.carrier)) ⟨⟨⟩⟩)) rfl

theorem rep_right_μ (a b : IndDiagram A₂.carrier) (j : a.J) (l : b.J) :
    Rep (X := mapObj₂ (centralCurry C.functor) (𝟙_ _) a ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) b)
      (Y := mapObj₂ (centralCurry C.functor) (𝟙_ _) (a ⊗ b))
      (j := ((⟨⟨⟩⟩, j), (⟨⟨⟩⟩, l))) (k := (⟨⟨⟩⟩, (j, l)))
      (μ C.ind.right a b).f (μ C.right (a.F.obj j) (b.F.obj l)).f :=
  (rep_centralTensorator C.functor (𝟙_ _, a) (𝟙_ _, b) ⟨⟨⟩⟩ j ⟨⟨⟩⟩ l).comp
    (rep_uncurry_centralCurry_map C.functor
      (s := Prod.mkHom (λ_ (𝟙_ (IndDiagram A₁.carrier))).hom (𝟙 (a ⊗ b)))
      (rep_leftUnitor (𝟙_ (IndDiagram A₁.carrier)) ⟨⟨⟩⟩) (Rep.id (a ⊗ b) (j, l)))

theorem rep_right_ε : Rep (X := 𝟙_ (IndDiagram C.carrier))
    (Y := mapObj₂ (centralCurry C.functor) (𝟙_ (IndDiagram A₁.carrier))
      (𝟙_ (IndDiagram A₂.carrier))) (j := ⟨⟨⟩⟩) (k := (⟨⟨⟩⟩, ⟨⟨⟩⟩)) (ε C.ind.right).f
      (ε C.right).f :=
  Rep.comp (rep_centralUnit C.functor) (rep_uncurry_centralCurry_map C.functor
    (s := 𝟙 (𝟙_ (IndDiagram A₁.carrier), 𝟙_ (IndDiagram A₂.carrier)))
    (Rep.id (𝟙_ (IndDiagram A₁.carrier)) ⟨⟨⟩⟩) (Rep.id (𝟙_ (IndDiagram A₂.carrier)) ⟨⟨⟩⟩))

theorem rep_left_μ (a b : IndDiagram A₂.carrier) (j : a.J) (l : b.J) :
    Rep (X := mapObj₂ (centralCurry D.functor) a (𝟙_ _) ⊗ mapObj₂ (centralCurry D.functor) b (𝟙_ _))
      (Y := mapObj₂ (centralCurry D.functor) (a ⊗ b) (𝟙_ _))
      (j := ((j, ⟨⟨⟩⟩), (l, ⟨⟨⟩⟩))) (k := ((j, l), ⟨⟨⟩⟩))
      (μ D.ind.left a b).f (μ D.left (a.F.obj j) (b.F.obj l)).f :=
  (rep_centralTensorator D.functor (a, 𝟙_ _) (b, 𝟙_ _) j ⟨⟨⟩⟩ l ⟨⟨⟩⟩).comp
    (rep_uncurry_centralCurry_map D.functor
      (s := Prod.mkHom (𝟙 (a ⊗ b)) (λ_ (𝟙_ (IndDiagram A₃.carrier))).hom)
      (Rep.id (a ⊗ b) (j, l)) (rep_leftUnitor (𝟙_ (IndDiagram A₃.carrier)) ⟨⟨⟩⟩))

theorem rep_left_ε : Rep (X := 𝟙_ (IndDiagram D.carrier))
    (Y := mapObj₂ (centralCurry D.functor) (𝟙_ (IndDiagram A₂.carrier))
      (𝟙_ (IndDiagram A₃.carrier))) (j := ⟨⟨⟩⟩) (k := (⟨⟨⟩⟩, ⟨⟨⟩⟩)) (ε D.ind.left).f
      (ε D.left).f :=
  Rep.comp (rep_centralUnit D.functor) (rep_uncurry_centralCurry_map D.functor
    (s := 𝟙 (𝟙_ (IndDiagram A₂.carrier), 𝟙_ (IndDiagram A₃.carrier)))
    (Rep.id (𝟙_ (IndDiagram A₂.carrier)) ⟨⟨⟩⟩) (Rep.id (𝟙_ (IndDiagram A₃.carrier)) ⟨⟨⟩⟩))

theorem rep_rightAction_associator (X : IndDiagram C.carrier) (a b : IndDiagram A₂.carrier)
    (i : X.J) (j : a.J) (l : b.J) :
    Rep (X := X ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) (a ⊗ b))
      (Y := (X ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) a) ⊗
        mapObj₂ (centralCurry C.functor) (𝟙_ _) b)
      (j := (i, (⟨⟨⟩⟩, (j, l)))) (k := ((i, (⟨⟨⟩⟩, j)), (⟨⟨⟩⟩, l)))
      (MonoidalRightActionStruct.actionAssocIso (C := A₂.ind.carrier) (D := C.ind.carrier) X a
        b).hom
      (αᵣ (X.F.obj i) (a.F.obj j) (b.F.obj l)).hom := by
  rw [rightAction_associator_hom]
  exact Rep.congr (CentralAlg.rightAction_actionAssocIso_hom C.ind X a b)
      ((rep_whiskerLeft X i (rep_right_δ a b j l)).comp
        (rep_associator_inv X (mapObj₂ (centralCurry C.functor) (𝟙_ _) a)
          (mapObj₂ (centralCurry C.functor) (𝟙_ _) b) i (⟨⟨⟩⟩, j) (⟨⟨⟩⟩, l)))

theorem rep_rightAction_unitor (X : IndDiagram C.carrier) (i : X.J) :
    Rep (X := X ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) (𝟙_ _)) (Y := X)
      (j := (i, (⟨⟨⟩⟩, ⟨⟨⟩⟩))) (k := i)
      (MonoidalRightActionStruct.actionUnitIso (C := A₂.ind.carrier) (D := C.ind.carrier) X).hom
      (ρᵣ (X.F.obj i) : X.F.obj i ⊙ᵣ 𝟙_ A₂.carrier ≅ X.F.obj i).hom := by
  rw [rightAction_unitor_hom]
  exact Rep.congr (CentralAlg.rightAction_actionUnitIso_hom C.ind X)
      ((rep_whiskerLeft X i (rep_right_η (C := C))).comp (rep_rightUnitor X i))

theorem rep_leftAction_associator (a b : IndDiagram A₂.carrier) (Y : IndDiagram D.carrier)
    (i : a.J) (j : b.J) (l : Y.J) :
    Rep (X := mapObj₂ (centralCurry D.functor) (a ⊗ b) (𝟙_ _) ⊗ Y)
      (Y := mapObj₂ (centralCurry D.functor) a (𝟙_ _) ⊗
        mapObj₂ (centralCurry D.functor) b (𝟙_ _) ⊗ Y)
      (j := (((i, j), ⟨⟨⟩⟩), l)) (k := ((i, ⟨⟨⟩⟩), ((j, ⟨⟨⟩⟩), l)))
      (MonoidalLeftActionStruct.actionAssocIso (C := A₂.ind.carrier) (D := D.ind.carrier) a b Y).hom
      (αₗ (a.F.obj i) (b.F.obj j) (Y.F.obj l)).hom := by
  rw [leftAction_associator_hom]
  exact Rep.congr (CentralAlg.leftAction_actionAssocIso_hom D.ind Y a b)
      ((rep_whiskerRight (rep_left_δ a b i j) Y l).comp
        (rep_associator (mapObj₂ (centralCurry D.functor) a (𝟙_ _))
          (mapObj₂ (centralCurry D.functor) b (𝟙_ _)) Y (i, ⟨⟨⟩⟩) (j, ⟨⟨⟩⟩) l))

theorem rep_leftAction_unitor (Y : IndDiagram D.carrier) (l : Y.J) :
    Rep (X := mapObj₂ (centralCurry D.functor) (𝟙_ _) (𝟙_ _) ⊗ Y) (Y := Y)
      (j := ((⟨⟨⟩⟩, ⟨⟨⟩⟩), l)) (k := l)
      (MonoidalLeftActionStruct.actionUnitIso (C := A₂.ind.carrier) (D := D.ind.carrier) Y).hom
      (λₗ (Y.F.obj l) : 𝟙_ A₂.carrier ⊙ₗ Y.F.obj l ≅ Y.F.obj l).hom := by
  rw [leftAction_unitor_hom]
  exact Rep.congr (CentralAlg.leftAction_actionUnitIso_hom D.ind Y)
      ((rep_whiskerRight (rep_left_η (D := D)) Y l).comp (rep_leftUnitor Y l))

theorem rep_rightAction_hom {X X' : IndDiagram C.carrier} {s : X ⟶ X'} {i : X.J} {i' : X'.J}
    {f : X.F.obj i ⟶ X'.F.obj i'} (hf : Rep s f) {a a' : IndDiagram A₂.carrier} {t : a ⟶ a'}
    {j : a.J} {j' : a'.J} {g : a.F.obj j ⟶ a'.F.obj j'} (hg : Rep t g) :
    Rep (X := X ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) a)
      (Y := X' ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) a')
      (j := (i, (⟨⟨⟩⟩, j))) (k := (i', (⟨⟨⟩⟩, j')))
      (MonoidalRightActionStruct.actionHom (C := A₂.ind.carrier) (D := C.ind.carrier) s t)
      (f ⊙ᵣₘ g) :=
  Rep.congr (MonoidalRightAction.actionHom_def (C := A₂.ind.carrier) (D := C.ind.carrier) s t)
    ((rep_whiskerRight hf (mapObj₂ (centralCurry C.functor) (𝟙_ _) a) (⟨⟨⟩⟩, j)).comp
      (rep_whiskerLeft X' i' (rep_uncurry_centralCurry_map C.functor
        (s := Prod.mkHom (𝟙 (𝟙_ (IndDiagram A₁.carrier))) t)
        (Rep.id (𝟙_ (IndDiagram A₁.carrier)) ⟨⟨⟩⟩) hg)))

theorem rep_leftAction_hom {a a' : IndDiagram A₂.carrier} {t : a ⟶ a'} {j : a.J} {j' : a'.J}
    {g : a.F.obj j ⟶ a'.F.obj j'} (hg : Rep t g) {Y Y' : IndDiagram D.carrier} {s : Y ⟶ Y'}
    {i : Y.J} {i' : Y'.J} {f : Y.F.obj i ⟶ Y'.F.obj i'} (hf : Rep s f) :
    Rep (X := mapObj₂ (centralCurry D.functor) a (𝟙_ _) ⊗ Y)
      (Y := mapObj₂ (centralCurry D.functor) a' (𝟙_ _) ⊗ Y')
      (j := ((j, ⟨⟨⟩⟩), i)) (k := ((j', ⟨⟨⟩⟩), i'))
      (MonoidalLeftActionStruct.actionHom (C := A₂.ind.carrier) (D := D.ind.carrier) t s)
      (g ⊙ₗₘ f) :=
  Rep.congr (MonoidalLeftAction.actionHom_def (C := A₂.ind.carrier) (D := D.ind.carrier) t s)
    ((rep_whiskerRight (rep_uncurry_centralCurry_map D.functor
      (s := Prod.mkHom t (𝟙 (𝟙_ (IndDiagram A₃.carrier)))) hg
      (Rep.id (𝟙_ (IndDiagram A₃.carrier)) ⟨⟨⟩⟩)) Y i).comp
        (rep_whiskerLeft (mapObj₂ (centralCurry D.functor) a' (𝟙_ _)) (j', ⟨⟨⟩⟩) hf))

variable (T : BalancedFunctor k A₂.carrier C.carrier D.carrier E.carrier)

/-- The balancing of diagrams, index by index. -/
noncomputable def indBalancing (X : IndDiagram C.carrier) (a : IndDiagram A₂.carrier)
    (Y : IndDiagram D.carrier) :
    mapObj₂ T.functor (X ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) a) Y ≅
      mapObj₂ T.functor X (mapObj₂ (centralCurry D.functor) a (𝟙_ _) ⊗ Y) where
  hom := level (fun i => (i.1.1, ((i.1.2.2, ⟨⟨⟩⟩), i.2)))
    (fun i => (T.balancing (X.F.obj i.1.1) (a.F.obj i.1.2.2) (Y.F.obj i.2)).hom)
    fun u => ⟨(u.1.1, ((u.1.2.2, 𝟙 _), u.2)), by
      have h := T.balancing_naturality (X.F.map u.1.1) (a.F.map u.1.2.2) (Y.F.map u.2)
      rw [rightAction_map, leftAction_map, ← Category.assoc] at h
      exact h⟩
  inv := level (fun i => ((i.1, (⟨⟨⟩⟩, i.2.1.1)), i.2.2))
    (fun i => (T.balancing (X.F.obj i.1) (a.F.obj i.2.1.1) (Y.F.obj i.2.2)).inv)
    fun u => ⟨((u.1, (𝟙 _, u.2.1.1)), u.2.2), by
      have h := T.balancing_naturality (X.F.map u.1) (a.F.map u.2.1.1) (Y.F.map u.2.2)
      rw [rightAction_map, leftAction_map, ← Category.assoc, ← Iso.inv_comp_eq, ← Category.assoc,
        ← Iso.eq_comp_inv] at h
      exact h.symm⟩
  hom_inv_id := hom_ext fun i => congrArg Point.mk (Iso.hom_inv_id _)
  inv_hom_id := hom_ext fun i => congrArg Point.mk (Iso.inv_hom_id _)

theorem rep_indBalancing (X : IndDiagram C.carrier) (a : IndDiagram A₂.carrier)
    (Y : IndDiagram D.carrier) (i : X.J) (j : a.J) (l : Y.J) :
    Rep (X := mapObj₂ T.functor (X ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) a) Y)
      (Y := mapObj₂ T.functor X (mapObj₂ (centralCurry D.functor) a (𝟙_ _) ⊗ Y))
      (j := ((i, (⟨⟨⟩⟩, j)), l)) (k := (i, ((j, ⟨⟨⟩⟩), l))) (indBalancing T X a Y).hom
      (T.balancing (X.F.obj i) (a.F.obj j) (Y.F.obj l)).hom :=
  rfl

/-- A balanced functor, applied to diagrams. -/
noncomputable def indBalanced :
    BalancedFunctor k A₂.ind.carrier C.ind.carrier D.ind.carrier E.ind.carrier where
  functor := map₂ T.functor
  isRightExactBilinear := (isCocontinuousBilinear_map₂ T.isRightExactBilinear).isRightExactBilinear
  balancing X a Y := indBalancing T X a Y
  balancing_naturality {X X' : IndDiagram C.carrier} {a a' : IndDiagram A₂.carrier}
      {Y Y' : IndDiagram D.carrier} s t r := hom_ext fun i => by
    obtain ⟨_, f, hf⟩ := exists_rep s i.1.1
    obtain ⟨_, g, hg⟩ := exists_rep t i.1.2.2
    obtain ⟨_, h, hh⟩ := exists_rep r i.2
    exact ((rep_mapHomLeft T.functor (rep_rightAction_hom hf hg) Y i.2).comp
      ((rep_mapHomRight T.functor _ _ hh).comp (rep_indBalancing T X' a' Y' _ _ _))).eq
        ((rep_indBalancing T X a Y i.1.1 i.1.2.2 i.2).comp ((rep_mapHomLeft T.functor hf _ _).comp
          (rep_mapHomRight T.functor _ _ (rep_leftAction_hom hg hh))))
        (T.balancing_naturality f g h)
  pentagon (X : IndDiagram C.carrier) (a b : IndDiagram A₂.carrier) (Y : IndDiagram D.carrier) :=
    hom_ext fun i => ((rep_mapHomLeft T.functor
      (rep_rightAction_associator X a b i.1.1 i.1.2.2.1 i.1.2.2.2) Y i.2).comp
        ((rep_indBalancing T (X ⊗ mapObj₂ (centralCurry C.functor) (𝟙_ _) a) b Y _ _ _).comp
          (rep_indBalancing T X a (mapObj₂ (centralCurry D.functor) b (𝟙_ _) ⊗ Y) _ _ _))).eq
        ((rep_indBalancing T X (a ⊗ b) Y i.1.1 i.1.2.2 i.2).comp
          (rep_mapHomRight T.functor _ _ (rep_leftAction_associator a b Y _ _ _)))
        (T.pentagon (X.F.obj i.1.1) (a.F.obj i.1.2.2.1) (b.F.obj i.1.2.2.2) (Y.F.obj i.2))
  triangle (X : IndDiagram C.carrier) (Y : IndDiagram D.carrier) :=
    hom_ext fun i => ((rep_indBalancing T X (𝟙_ _) Y i.1.1 ⟨⟨⟩⟩ i.2).comp
      (rep_mapHomRight T.functor _ _ (rep_leftAction_unitor Y _))).eq
        (rep_mapHomLeft T.functor (rep_rightAction_unitor X i.1.1) Y i.2)
        (T.triangle (X.F.obj i.1.1) (Y.F.obj i.2))

end HigherFusion.CentralAlgC
