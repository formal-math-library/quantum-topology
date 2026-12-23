import Canon.Lemmas.InfinityCat.FreeSections.Evaluation
import Canon.Lemmas.InfinityCat.FreeSections.Reflection
import Canon.Lemmas.InfinityCat.PrRLimits.InitialHom
import Canon.Lemmas.InfinityCat.SectionKan.InitialOver
import Canon.Lemmas.InfinityCat.SectionKan.PointSections
import Canon.Lemmas.InfinityCat.SectionKan.StageReflection
import Canon.Lemmas.InfinityCat.SectionKan.Steps

/-!
# Sections with a left Kan extension from one object are free

Over the stage of one object `c` of `C`, a section whose cones at time `1` are colimit cones is
initial over its value at time `0`.  Its end at time `1` is then free on that value: maps out of
it are the maps out of the value into the values at `c`.

## Main results

* `InfinityCat.FreeSections.exists_edge_bijective`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace InfinityCat.FreeSections

open SectionKan

variable {C : Type u} [Category.{0} C] (c : C)

/-- The stage of one object: it at time `0`, with its identity, and the category at time `1`. -/
abbrev PointStage : Type u :=
  Stage (fun b : C => b = c) (identities C)

/-- The part at time `0`. -/
abbrev PointBottom : Type u :=
  Stage.Bottom (fun b : C => b = c) (identities C)

/-- The object at time `0`. -/
abbrev bottomPoint : PointBottom c :=
  ⟨⟨c, 0, fun _ => rfl⟩, rfl⟩

/-- Every object at time `0` is that one. -/
theorem eq_bottomPoint (a : PointBottom c) : a = bottomPoint c :=
  ObjectProperty.FullSubcategory.ext (Stage.ext (a.obj.mem a.property) a.property)

/-- The arrows at time `0` are trivial. -/
instance subsingleton_bottomHom (a b : PointBottom c) : Subsingleton (a ⟶ b) := ⟨fun f g => by
  obtain ⟨e, hf⟩ := f.hom.2.2 b.property
  obtain ⟨e', hg⟩ := g.hom.2.2 b.property
  exact ObjectProperty.hom_ext _ (Stage.hom_ext (hf.trans hg.symm))⟩

/-- The part at time `0` is a point. -/
theorem id_nerve_bottom :
    𝟙 (nerve (PointBottom c)) = SSet.const (nerveEquiv.symm (bottomPoint c)) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine CategoryTheory.Functor.ext (F := (y : ComposableArrows (PointBottom c) d.unop.len))
    (G := (Functor.const (Fin (d.unop.len + 1))).obj (bottomPoint c))
    (fun i => eq_bottomPoint c _)
    fun _ _ _ => Subsingleton.elim _ _

/-- The homotopy of a natural transformation, over an object, is its component. -/
theorem yonedaEquiv_lift_nerveHomotopyMap {J D : Type u} [Category.{0} J] [Category.{0} D]
    {F F' : J ⥤ D} (α : F ⟶ F') (j : J) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
      HigherCat.nerveHomotopyMap α) = ComposableArrows.mk₁ (α.app j) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (HigherCat.natTransCylinder α).map (X := ((0 : Fin 2), j)) (Y := ((1 : Fin 2), j))
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 j) = 𝟙 _ ≫ α.app j ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  simp [HigherCat.natTransCylinder]

variable {X : SSet.{u}} (p : X ⟶ nerve C)

/-- The sections over the stage of `c`. -/
abbrev pointSections : ((ihom (nerve (PointStage c))).obj X).Subcomplex :=
  stageSections (O := fun b : C => b = c) (W := identities C) p (𝟭 C) Set.univ Set.univ

/-- The value at time `0`. -/
abbrev bottomValue :
    (pointSections c p : SSet.{u}) ⟶ (fibre p (nerveEquiv.symm c) : SSet.{u}) :=
  fullSectionsValue p (nerveMap (Stage.proj (fun b : C => b = c) (identities C) ⋙ 𝟭 C))
    (stageCondition Set.univ Set.univ) (nerveEquiv.symm (bottomPoint c).obj)

/-- The restriction to time `1`. -/
abbrev endSection : (pointSections c p : SSet.{u}) ⟶ (sectionsIn p Set.univ : SSet.{u}) :=
  restrict (nerveMap (Stage.top _ _)) rfl fun _ _ _ => trivial

/-- A map equal to one that is bijective on morphisms is bijective on morphisms. -/
theorem bijective_map_of_eq {A B : SSet.{u}} {f g : A ⟶ B} (h : f = g)
    (a b : ((truncation 2).obj A).HomotopyCategory)
    (hg : Function.Bijective ((mapHo g).map : (a ⟶ b) → _)) :
    Function.Bijective ((mapHo f).map : (a ⟶ b) → _) := by
  subst h
  exact hg

/-- A map that is bijective on morphisms out of `m` carries a bijection of this kind along. -/
theorem bijective_comp_map_of_comp_eq {A B D : SSet.{u}} {r : B ⟶ A} {f : A ⟶ D} {g : B ⟶ D}
    (h : r ≫ f = g) {m : A _⦋0⦌} {L M : B _⦋0⦌} (ε : Edge m (r.app _ L))
    (ε' : Edge (f.app _ m) (g.app _ L)) (hε : ε'.edge = f.app _ ε.edge)
    (hb : Function.Bijective ((mapHo f).map :
      (HomotopyCategory.mk (V := (truncation 2).obj A) m ⟶
        (mapHo r).obj (HomotopyCategory.mk M)) → _))
    (hu : Function.Bijective fun k : HomotopyCategory.mk (V := (truncation 2).obj B) L ⟶
        HomotopyCategory.mk M =>
      (HomotopyCategory.homMk ε.toTruncated :
          HomotopyCategory.mk (V := (truncation 2).obj A) m ⟶
            (mapHo r).obj (HomotopyCategory.mk L)) ≫ (mapHo r).map k) :
    Function.Bijective fun k : HomotopyCategory.mk (V := (truncation 2).obj B) L ⟶
        HomotopyCategory.mk M =>
      (HomotopyCategory.homMk ε'.toTruncated :
          HomotopyCategory.mk (V := (truncation 2).obj D) (f.app _ m) ⟶
            (mapHo g).obj (HomotopyCategory.mk L)) ≫ (mapHo g).map k := by
  subst h
  obtain rfl : ε' = ε.map f := Edge.ext hε
  have h' := hb.comp hu
  refine (congrArg Function.Bijective (funext fun k => ?_)).mpr h'
  refine Eq.trans ?_ ((mapHo f).map_comp (HomotopyCategory.homMk ε.toTruncated)
    ((mapHo r).map k)).symm
  refine congrArg₂ (· ≫ ·) (Truncated.mapHomotopyCategory_homMk _ _).symm ?_
  exact (Functor.congr_hom (mapHo_comp r f) k).trans
    ((Category.id_comp _).trans (Category.comp_id _))

variable [InnerFibration p]

/-- **The end of a section that is a left Kan extension from `c` is free on its value there.**
The edge is the image of the arrow from time `0` to time `1`. -/
theorem exists_edge_bijective (m : (pointSections c p : SSet.{u}) _⦋0⦌)
    (hcolim : ∀ b : PointStage c, ¬ Stage.IsBottom _ _ b → NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone (Stage.IsBottom _ _) (ComposableArrows.mk₀ b)) ≫
        (homVertexEquiv _ X).symm m.1)) :
    ∃ e : Edge ((bottomValue c p).app _ m) ((value p Set.univ c).app _ ((endSection c p).app _ m)),
      e.edge.1 = ((homVertexEquiv _ X).symm m.1).app _
        (nerve.edgeMk ((Stage.toTop (fun b : C => b = c) (identities C)).app
          (bottomPoint c).obj)).edge ∧
      ∀ M : (sectionsIn p Set.univ : SSet.{u}) _⦋0⦌,
        Function.Bijective fun g : HomotopyCategory.mk
              (V := (truncation 2).obj (sectionsIn p Set.univ : SSet.{u}))
              ((endSection c p).app (op ⦋0⦌) m) ⟶ HomotopyCategory.mk M =>
          (HomotopyCategory.homMk e.toTruncated :
              HomotopyCategory.mk (V := (truncation 2).obj (fibre p (nerveEquiv.symm c) : SSet.{u}))
                ((bottomValue c p).app (op ⦋0⦌) m) ⟶
              (mapHo (value p Set.univ c)).obj (HomotopyCategory.mk
                ((endSection c p).app (op ⦋0⦌) m))) ≫
            (mapHo (value p Set.univ c)).map g := by
  have := quasicategory_of_innerFibration p
  have : Quasicategory (pointSections c p : SSet.{u}) := quasicategory_fullSections _ _ _
  have hfib : Quasicategory (fibre p (nerveEquiv.symm c) : SSet.{u}) := quasicategory_fibre p _
  obtain ⟨j, r, T, hjι, hrι, hrj, h₀, h₁, hTj, hrT, hTunc⟩ :=
    exists_stageReflection (O := fun b : C => b = c) (W := identities C) p (𝟙 (nerve C))
      Set.univ (stageCondition Set.univ Set.univ) (fun _ _ _ => trivial)
      (fun _ _ _ => ⟨trivial, trivial⟩)
  obtain rfl : j = endSection c p :=
    (cancel_mono (sectionsIn p Set.univ).ι).1 (hjι.trans (restrict_ι _ _ _).symm)
  have hre : r ≫ bottomValue c p = value p Set.univ c := by
    refine (cancel_mono (fibre p (nerveEquiv.symm c)).ι).1 ?_
    ext d a
    exact congrArg (fun φ : (sectionsIn p Set.univ : SSet.{u}) ⟶ _ =>
      (SSet.evalAt X (nerveEquiv.symm (bottomPoint c).obj)).app d (φ.app d a)) hrι
  -- the component of the reflection, read at time `0`
  let e₀ := (MapEdge.component T h₀ h₁ m).map (bottomValue c p)
  let e : Edge ((bottomValue c p).app _ m)
      ((value p Set.univ c).app _ ((endSection c p).app _ m)) :=
    Edge.mk e₀.edge e₀.src_eq (e₀.tgt_eq.trans
      (congrArg (fun φ : (sectionsIn p Set.univ : SSet.{u}) ⟶ _ =>
        φ.app (op ⦋0⦌) ((endSection c p).app _ m)) hre))
  refine ⟨e, ?_, fun M => ?_⟩
  · change (SSet.evalAt X (nerveEquiv.symm (bottomPoint c).obj)).app _
      ((pointSections c p).ι.app _ (SSet.yonedaEquiv (lift (SSet.const m) (𝟙 Δ[1]) ≫ T))) = _
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, homVertexEquiv_symm_eq_lift_ev]
    have key : ∀ (g : (pointSections c p : SSet.{u}) ⊗ Δ[1] ⟶
        (ihom (nerve (PointStage c))).obj X) (v : (nerve (PointStage c)) _⦋0⦌),
        lift (SSet.const m) (𝟙 Δ[1]) ≫ g ≫ SSet.evalAt X v =
          lift (SSet.const v) (lift (SSet.const m) (𝟙 Δ[1])) ≫ MonoidalClosed.uncurry g :=
      fun g v => by
        rw [MonoidalClosed.uncurry_eq, SSet.evalAt, lift_whiskerLeft_assoc]
        simp only [← Category.assoc, comp_lift, comp_const, Category.comp_id]
    refine (congrArg SSet.yonedaEquiv (((Category.assoc _ _ _).trans
      (congrArg (lift (SSet.const m) (𝟙 Δ[1]) ≫ ·) (Category.assoc _ _ _).symm)).trans
        ((key (T ≫ (pointSections c p).ι) _).trans (congrArg (_ ≫ ·) hTunc)))).trans ?_
    have split : ∀ (H : nerve (PointStage c) ⊗ Δ[1] ⟶ nerve (PointStage c))
        (v : (nerve (PointStage c)) _⦋0⦌),
        lift (SSet.const v) (lift (SSet.const m) (𝟙 Δ[1])) ≫
            lift (lift (fst (nerve (PointStage c)) _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _) ≫
              MonoidalClosed.uncurry (pointSections c p).ι =
          (lift (SSet.const v) (𝟙 Δ[1]) ≫ H) ≫ lift (𝟙 _) (SSet.const m) ≫
            MonoidalClosed.uncurry (pointSections c p).ι := fun H v => by
      simp only [← Category.assoc]
      refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
      rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, lift_snd]
    refine (congrArg SSet.yonedaEquiv (split _ _)).trans ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← homVertexEquiv_symm_eq_lift_ev]
    exact congrArg (((homVertexEquiv (nerve (PointStage c)) X).symm m.1).app (op ⦋1⦌))
      (yonedaEquiv_lift_nerveHomotopyMap _ _)
  · have hbij : Function.Bijective ((mapHo (bottomValue c p)).map :
        (HomotopyCategory.mk m ⟶ (mapHo r).obj (HomotopyCategory.mk M)) → _) := by
      let u₀ := nerveMap (Stage.bottom _ _ ⋙ Stage.proj (fun b : C => b = c) (identities C) ⋙ 𝟭 C)
      let ev := evalSection p u₀ Set.univ (nerveEquiv.symm (bottomPoint c))
      have : IsIso ev := isIso_evalSection p u₀ (id_nerve_bottom c)
      refine bijective_map_of_eq
        (g := restrictBottom p (𝟭 C) Set.univ Set.univ ≫ ev) ?_ _ _ ?_
      · refine (cancel_mono (fibre p (nerveEquiv.symm c)).ι).1 ?_
        ext d a
        rfl
      · have : Quasicategory (fullSections p u₀ Set.univ : SSet.{u}) :=
          quasicategory_fullSections _ _ _
        have h := (bijective_mapHo_map ev _ _).comp
          ((isInitialOver_restrictBottom m hcolim).bijective_map (r.app _ M))
        exact (congrArg Function.Bijective (funext fun g =>
          (Functor.congr_hom (mapHo_comp (restrictBottom p (𝟭 C) Set.univ Set.univ) ev) g).trans
            ((Category.id_comp _).trans (Category.comp_id _)))).mpr h
    exact bijective_comp_map_of_comp_eq hre (MapEdge.component T h₀ h₁ m) e rfl hbij
      (bijective_unit_comp (endSection c p) r T hrj h₀ h₁ hTj hrT m M)

end InfinityCat.FreeSections
