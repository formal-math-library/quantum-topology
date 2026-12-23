import Canon.Lemmas.LanglandsStatement.GlobalChain.HeckeChains
import Canon.Lemmas.LanglandsStatement.Hecke.GrassmannianFibre

/-!
# Chains of modifications of the trivial bundle

When one Hecke colour acts and has all the labels of the module, the chains over the operation whose
first bundle is trivialised are the points of the Beilinson–Drinfeld Grassmannian.

## Main definitions

* `LanglandsStatement.GrassmannianChains.firstBundle`: the bundle before all modifications.

## Main results

* `LanglandsStatement.GrassmannianChains.exists_functor`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.BeilinsonDrinfeld (grassmannian)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.ChainSteps (IsSteps)
open LanglandsStatement.TowerChains

namespace LanglandsStatement.GrassmannianChains

/-- The cut before all modifications. -/
abbrev firstCut (ρ : ModuleOperation.{w}) : GlobalCut ρ :=
  ⟨⟨∅, ∅, Set.empty_subset _, fun _ _ _ h => h⟩, rfl⟩

theorem firstCut_le {ρ ρ' : ModuleOperation.{w}} {f : ρ ⟶ ρ'} (e : ρ = ρ') (h : f = eqToHom e) :
    (firstCut ρ).1 ≤ (firstCut ρ').1.lift f := by
  subst e h
  exact (GlobalNode.lift_id _).ge

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

theorem firstCut_le_lift {ρ : ModuleOperation.{w}}
    {A B : (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ} (f : A ⟶ B) :
    (firstCut A.1.operation).1 ≤ (firstCut B.1.operation).1.lift (GlobalChain.Hom.operation f.1) :=
  have := f.2
  firstCut_le (A.2.trans B.2.symm) ((IsHomLift.fac' GlobalChain.toOperation (𝟙 ρ) f.1).trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)))

/-- The bundle on the curve before all modifications. -/
def firstBundle (ρ : ModuleOperation.{w}) :
    (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ ⥤
      BunPoint (k := CommRingCat.of k) X G where
  obj A := A.1.cutBundle (firstCut A.1.operation).1 rfl
  map f := GlobalChain.cutMap f.1 (D := firstCut _) (c := firstCut _) (firstCut_le_lift f)
  map_id _ := GlobalChain.cutMap_id (firstCut _) _
  map_comp f g := GlobalChain.cutMap_comp f.1 g.1 _ (firstCut_le_lift f) (firstCut_le_lift g)

section Towers

variable (X G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsSeparated X.hom] {s m : ℕ}
  {ι : Fin m → Type u} [∀ i, Fintype (ι i)] (l : ∀ i, ι i → Fin s)

/-- The first bundle of a tower. -/
def towerBundle : BundleTower X G l ⥤ BunPoint (k := CommRingCat.of k) X G where
  obj T := ⟨T.algebra, T.bundle 0⟩
  map f := ⟨BundleTower.Hom.map f, BundleTower.Hom.bundle f 0⟩

end Towers

section Steps

variable {ρ : ModuleOperation.{w}} {m : ℕ} {a : Fin m → Fin ρ.src.points.index.card}
  (ha : IsSteps a) {ι : Fin m → Type u} [∀ i, Fintype (ι i)] {l : ∀ i, ι i → Fin ρ.tgt.size}

theorem cut_le_first : ha.cut 0 ≤ (firstCut ρ).1 :=
  le_of_eq (GlobalNode.ext (ha.inputs_eq_cut (Set.ncard_empty _)).symm rfl)

variable {ha}

/-- The first bundle of a tower is that of its chain. -/
def toFirst {T : BundleTower X G l} (E : ∀ n, Frame ha T n) :
    (⟨T.algebra, T.bundle 0⟩ : BunPoint (k := CommRingCat.of k) X G) ⟶
      (chain E).cutBundle (firstCut ρ).1 rfl where
  map := 𝟙 T.algebra
  torsor := (MapOver.ofPullback (E (firstCut ρ).1).torsor _).compOver
    ((E _).bundle 0 (cut_le_first ha)) ((GlobalNode.wholeCurve_ι _ _ _).trans
      ((congrArg (X ◁ ·) (PuncturedDiscData.testHom_id T.algebra)).trans
        (MonoidalCategory.whiskerLeft_id _ _)).symm)

theorem isIso_toFirst {T : BundleTower X G l} (E : ∀ n, Frame ha T n) : IsIso (toFirst E) := by
  have := BunPoint.isStronglyCocartesian (toFirst E)
  have : IsIso ((BunPoint.toAlgebra X G).map (toFirst E)) := inferInstanceAs (IsIso (𝟙 T.algebra))
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (BunPoint.toAlgebra X G)
    ((BunPoint.toAlgebra X G).map (toFirst E)) (toFirst E)

variable (ha) (hl : HasLabels l a)

/-- The first bundles of towers are those of their chains, naturally. -/
def towerBundleIso : towerBundle X G l ≅ toFibre X G ha hl ⋙ firstBundle ρ :=
  NatIso.ofComponents (fun T => @asIso _ _ _ _ _ (isIso_toFirst (frame ha hl T))) fun {T T'} f => by
    refine BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    let g := chainMap (frame ha hl T) (frame ha hl T') f
    have h : (firstCut ρ).1 ≤ (firstCut ρ).1.lift (𝟙 ρ) := firstCut_le rfl rfl
    have h₁ := GlobalChain.cutMap_pullbackFst g (D := firstCut ρ) (c := firstCut ρ) h
    have h₂ : (torsorMap (frame ha hl T) (frame ha hl T') f (firstCut ρ).1).hom ≫
        (restrict (frame ha hl T) h).hom ≫ ((frame ha hl T _).bundle 0 (cut_le_first ha)).hom =
        ((frame ha hl T' _).bundle 0 (cut_le_first ha)).hom ≫ (BundleTower.Hom.bundle f 0).hom := by
      rw [restrict_bundle, torsorMap_bundle]
    refine Eq.symm ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_))
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).trans h₂

end Steps

variable {ρ : ModuleOperation.{w}} {a : Fin ρ.src.points.index.card}
  (ha : ModuleOperation.actingInputs ρ = {a}) (hr : ∀ j, ModuleOperation.Reaches ρ a j)

/-- The first bundle of a tower of one modification is the one before it. -/
def towerSourceIso (X G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsSeparated X.hom] (s : ℕ) :
    towerBundle X G _ ≅ HeckeChains.toHecke X G s ⋙ GrassmannianFibre.firstBundle X G _ :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => BunPoint.Hom.ext
    ((Category.comp_id _).trans ((BundleTower.stepMap_map f 0).symm.trans
      (Category.id_comp _).symm))
    ((Category.id_comp _).trans ((BundleTower.stepMap_source f 0).symm.trans
      (Category.comp_id _).symm))

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

include ha hr in
/-- **Chains whose first bundle is trivialised are points of the Grassmannian**, up to isomorphism
and over the algebras. -/
theorem exists_functor :
    ∃ (h : (GlobalChain.toOperation (X := X) (G := G)).Fiber ρ ⥤
        BunPoint (k := CommRingCat.of k) X G)
      (F : StructuredArrow ⟨CommAlgCat.of k k, SchemeTorsor.trivial G _⟩ h ⥤
        (grassmannian (k := CommRingCat.of k) X G (ULift.{u} (Fin ρ.tgt.size))).Elements),
      (∀ A (n : GlobalNode A.1.operation) (hn : n.punctured = ∅), n.inputs.ncard = 0 →
        Nonempty (A.1.cutBundle n hn ≅ h.obj A)) ∧ F.Full ∧ F.EssSurj ∧
      Nonempty (F ⋙ CategoryOfElements.π _ ≅
        StructuredArrow.proj _ _ ⋙ Functor.Fiber.fiberInclusion ⋙ GlobalChain.toAlgebra) := by
  let T := GrassmannianFibre.trivialBundle X G
  let E := toFibre X G (HeckeChains.isSteps ha) (HeckeChains.hasLabels hr)
  let H := HeckeChains.toHecke X G ρ.tgt.size
  let i : E ⋙ firstBundle ρ ≅ H ⋙ GrassmannianFibre.firstBundle X G _ :=
    (towerBundleIso _ _).symm ≪≫ towerSourceIso X G _
  let K := (StructuredArrow.mapNatIso (S := T) i).functor ⋙
    StructuredArrow.pre T H (GrassmannianFibre.firstBundle X G _) ⋙
      GrassmannianFibre.toGrassmannian X G _
  let P := StructuredArrow.pre T E (firstBundle ρ)
  let Q := StructuredArrow.proj T (firstBundle ρ) ⋙ Functor.Fiber.fiberInclusion ⋙
    GlobalChain.toAlgebra
  let j : K ⋙ CategoryOfElements.π _ ≅ P ⋙ Q :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => (Category.comp_id _).trans
      ((BundleTower.stepMap_map f.right 0).trans (Category.id_comp _).symm)
  have : P.IsEquivalence := StructuredArrow.isEquivalence_pre _ _ _
  have : H.IsEquivalence := inferInstanceAs (HeckeChains.toHecke X G _).IsEquivalence
  have := GrassmannianFibre.full_toGrassmannian X G (ULift.{u} (Fin ρ.tgt.size))
  have := GrassmannianFibre.essSurj_toGrassmannian X G (ULift.{u} (Fin ρ.tgt.size))
  have : K.Full := Functor.Full.comp _ _
  have : K.EssSurj := Functor.essSurj_comp _ _
  refine ⟨firstBundle ρ, P.inv ⋙ K, fun A n hn h₀ => ?_, Functor.Full.comp _ _,
    Functor.essSurj_comp _ _, ⟨Functor.isoWhiskerLeft P.inv j ≪≫
      Functor.isoWhiskerRight P.asEquivalence.counitIso Q ≪≫ Q.leftUnitor⟩⟩
  obtain rfl : n = (firstCut A.1.operation).1 :=
    GlobalNode.ext ((Set.ncard_eq_zero (Set.toFinite _)).1 h₀) hn
  exact ⟨Iso.refl _⟩

end LanglandsStatement.GrassmannianChains

end
