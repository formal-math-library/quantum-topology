import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.OppositeClasses
import Canon.Lemmas.InfinityCat.RelativeNerveCartesian
import Canon.Lemmas.InfinityCat.PrLDuality.HomUniversal
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.LanglandsStatement.RestrictionFamilyFibration

/-!
# Maps of families of restrictions and exchange maps

The coCartesian edges of a family of restrictions come from universal arrows to the restrictions.
So a map of families preserves them as soon as each component carries such arrows to universal
arrows, that is, as soon as the exchange maps of the components with the left adjoints of the
restrictions are invertible (Lurie, *Higher topos theory*, Corollary 5.2.2.5).

## Main results

* `InfinityCat.isHomUniversal_opEdge`: universal arrows and opposites.
* `LanglandsStatement.isCoCartesianEdge_restrictionFamilyMap`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D : SSet.{u}}

/-- A universal arrow of homotopy categories is, in the opposites, universal from the other
side. -/
theorem isHomUniversal_opEdge [Quasicategory C] [Quasicategory D] {G : D ⟶ C} {c : C _⦋0⦌}
    {d : D _⦋0⦌} {η : Edge c (G.app _ d)}
    (hη : (SSet.Truncated.mapHomotopyCategory ((truncation 2).map G)).IsUniversalArrowTo
      (M := HomotopyCategory.mk c) (N := HomotopyCategory.mk d)
      (HomotopyCategory.homMk η.toTruncated)) :
    IsHomUniversal (c := (opObjEquiv.symm d : D.op _⦋0⦌)) (d := (opObjEquiv.symm c : C.op _⦋0⦌))
      (opFunctor.map G) (opEdge η) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory D.op := SSet.JoyalHorn.quasicategory_op
  intro w
  obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective w
  -- composites after applying the functor
  have key : ∀ (e : Edge d z) (k : Edge c (G.app _ z)),
      HomotopyCategory.homMk η.toTruncated ≫ HomotopyCategory.homMk (e.map G).toTruncated =
          HomotopyCategory.homMk k.toTruncated ↔
        (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (opFunctor.map G))).map
            (HomotopyCategory.homMk (opEdge e).toTruncated) ≫
          HomotopyCategory.homMk (opEdge η).toTruncated =
          HomotopyCategory.homMk (opEdge k).toTruncated := fun e k =>
    (TwoCells.nonempty_compStruct_iff η (e.map G) k).symm.trans
      ((nonempty_compStruct_opEdge_iff η (e.map G) k).symm.trans
        (TwoCells.nonempty_compStruct_iff (opEdge (e.map G)) (opEdge η) (opEdge k)))
  refine ⟨fun h h' hh => ?_, fun k => ?_⟩
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq h
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq h'
    obtain ⟨f, rfl⟩ := exists_opEdge_eq e
    obtain ⟨f', rfl⟩ := exists_opEdge_eq e'
    obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk η.toTruncated ≫ HomotopyCategory.homMk (f.map G).toTruncated)
    obtain ⟨k', hk'⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk η.toTruncated ≫ HomotopyCategory.homMk (f'.map G).toTruncated)
    have hkk := (homMk_opEdge_eq_iff k k').1
      (((key f k).1 hk.symm).symm.trans (hh.trans ((key f' k').1 hk'.symm)))
    exact (homMk_opEdge_eq_iff f f').2 ((hη _).1 (hk.symm.trans (hkk.trans hk')))
  · obtain ⟨k, rfl⟩ := TwoCells.exists_homMk_eq k
    obtain ⟨g, rfl⟩ : ∃ g : Edge c (G.app _ z), opEdge g = k := exists_opEdge_eq k
    obtain ⟨m, hm⟩ := (hη (HomotopyCategory.mk z)).2 (HomotopyCategory.homMk g.toTruncated)
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    exact ⟨HomotopyCategory.homMk (opEdge e).toTruncated, (key e g).1 hm⟩

/-- The arrows reversed from universal arrows to a right adjoint are terminal. -/
theorem isTerminalArrow_opEdge {C D : SSet.QCat.{u}} {l : C ⟶ D} {G : D ⟶ C}
    (a : InfinityCat.Adjunction l G) {c : C.obj _⦋0⦌} {d : D.obj _⦋0⦌}
    {η : Edge c (G.hom.app _ d)}
    (hη : (SSet.Truncated.mapHomotopyCategory ((truncation 2).map G.hom)).IsUniversalArrowTo
      (M := HomotopyCategory.mk c) (N := HomotopyCategory.mk d)
      (HomotopyCategory.homMk η.toTruncated)) :
    IsTerminalArrow (opFunctor.map G.hom) (opObjEquiv.symm d) (opObjEquiv.symm η.edge) := by
  have := C.property
  have := D.property
  have : Quasicategory C.obj.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory D.obj.op := SSet.JoyalHorn.quasicategory_op
  have hex : HasTerminalArrows (opFunctor.map G.hom) :=
    hasTerminalArrows_of_isStronglyFinal a.op.exists_isStronglyFinal_overObjects
  obtain ⟨c₀, α₀, h₁, h₀, ht⟩ := hex (opObjEquiv.symm c)
  exact (isHomUniversal_opEdge hη).isTerminalArrow
    (IsTerminalArrow.isHomUniversal hex (Edge.mk α₀ h₁ h₀) ht) ht

/-- A map over a quasicategory preserves coCartesian edges when over every edge of the base every
object over its start has a coCartesian lift with coCartesian image. -/
theorem isCoCartesianEdge_map_of_lift {X Y S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} {q : Y ⟶ S}
    (hp : InnerFibration p) (hq : InnerFibration q) (F : X ⟶ Y)
    (hlift : ∀ (x : X _⦋0⦌) (g : S _⦋1⦌), S.δ 1 g = p.app _ x →
      ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ p.app _ e = g ∧ IsCoCartesianEdge p e ∧
        IsCoCartesianEdge q (F.app _ e))
    {e : X _⦋1⦌} (he : IsCoCartesianEdge p e) : IsCoCartesianEdge q (F.app _ e) := by
  obtain ⟨e₀, h₁, h₂, hc, hFc⟩ := hlift _ (p.app _ e) (δ_naturality_apply p 1 e).symm
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hc.exists_two_simplex e h₁.symm (S.σ 1 (p.app _ e))
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans h₂.symm) (δ_comp_σ_self_apply (1 : Fin 2) _)
  have hs : IsCoCartesianEdge p (X.δ 0 σ) :=
    IsCoCartesianEdge.second_of_triangle hp σ (hσ₂ ▸ hc) (hσ₁ ▸ he)
  obtain ⟨I⟩ := hs.invStruct_of_invStruct_map (Edge.mk' (X.δ 0 σ))
    ⟨(Edge.InvStruct.invStructId ((S.δ 0) (p.app _ e))).ofEq (by
      change _ = p.app _ (X.δ 0 σ)
      rw [δ_naturality_apply, hσ]
      exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).symm)⟩
  rw [← hσ₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq _ ?_ ?_
  · rw [← δ_naturality_apply, hσ₂]
    exact hFc
  · rw [← δ_naturality_apply]
    exact isCoCartesianEdge_of_isInvertibleEdge hq ((Edge.mk' (X.δ 0 σ)).map F)
      (LocalizationExistence.isInvertibleEdge_app F ⟨I.ofEq rfl⟩)

namespace Monadicity

open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] {F F' : I ⥤ SSet.{u}} {X Y : I} (f : X ⟶ Y)

/-- The pushed value of the image of an edge under a transformation. -/
theorem pushedEdge_nerveMapNat (α : F ⟶ F') (e : (relativeNerve F) _⦋1⦌)
    (he : (Export.relativeNerve.proj F).app _ e = homEdge f)
    (he' : (Export.relativeNerve.proj F').app _ ((nerveMapNat α).app _ e) = homEdge f) :
    pushedEdge f ((nerveMapNat α).app _ e) he' = (α.app Y).app _ (pushedEdge f e he) := by
  have h₀ : SSet.yonedaEquiv.symm e ≫ Export.relativeNerve.proj F =
      𝟙 Δ[1] ≫ SSet.yonedaEquiv.symm (homEdge f) := by
    rw [SSet.yonedaEquiv_symm_comp, he, Category.id_comp]
  have h₁ : (SSet.yonedaEquiv.symm e ≫ nerveMapNat α) ≫ Export.relativeNerve.proj F' =
      𝟙 Δ[1] ≫ SSet.yonedaEquiv.symm (homEdge f) := by
    rw [Category.assoc, nerveMapNat_proj, h₀]
  refine (congrArg SSet.yonedaEquiv ((pushLast_congr _ rfl
    (SSet.yonedaEquiv_symm_comp e (nerveMapNat α)).symm _ h₁).trans
      (pushLast_nerveMapNat α _ _ _ h₀ h₁))).trans ?_
  exact SSet.yonedaEquiv_comp _ _

end Monadicity

end InfinityCat

namespace LanglandsStatement

open InfinityCat InfinityCat.Monadicity
open Export (relativeNerve)

/-- **Maps of families preserve coCartesian edges when the exchange maps are invertible**: when
for every restriction and every object some universal arrow goes to a universal arrow. -/
theorem isCoCartesianEdge_restrictionFamilyMap {D D' : SurjectionIndex.{u} ⥤ SSet.{u + 1}}
    (hD : ∀ I, Quasicategory (D.obj I)) (hD' : ∀ I, Quasicategory (D'.obj I)) (α : D ⟶ D')
    (hl : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      ∃ l : (⟨D.obj J, hD J⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D.obj I, hD I⟩,
        Nonempty (InfinityCat.Adjunction l
          (ObjectProperty.homMk (D.map f) :
            (⟨D.obj I, hD I⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D.obj J, hD J⟩)))
    (hl' : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      ∃ l : (⟨D'.obj J, hD' J⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D'.obj I, hD' I⟩,
        Nonempty (InfinityCat.Adjunction l
          (ObjectProperty.homMk (D'.map f) :
            (⟨D'.obj I, hD' I⟩ : SSet.QCat.{u + 1}) ⟶ ⟨D'.obj J, hD' J⟩)))
    (hex : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J) (y : (D.obj J) _⦋0⦌),
      ∃ (x : (D.obj I) _⦋0⦌) (η : Edge y ((D.map f).app _ x))
        (η' : Edge ((α.app J).app _ y) ((D'.map f).app _ ((α.app I).app _ x))),
        η'.edge = (α.app J).app _ η.edge ∧
        (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (D.map f))).IsUniversalArrowTo
          (M := HomotopyCategory.mk y) (N := HomotopyCategory.mk x)
          (HomotopyCategory.homMk η.toTruncated) ∧
        (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (D'.map f))).IsUniversalArrowTo
          (M := HomotopyCategory.mk ((α.app J).app _ y))
          (N := HomotopyCategory.mk ((α.app I).app _ x))
          (HomotopyCategory.homMk η'.toTruncated))
    {e : (restrictionFamily D) _⦋1⦌} (he : IsCoCartesianEdge (restrictionFamily.proj D) e) :
    IsCoCartesianEdge (restrictionFamily.proj D') ((restrictionFamilyMap α).app _ e) := by
  have hp := innerFibration_restrictionFamily_proj hD
  have hq := innerFibration_restrictionFamily_proj hD'
  have hB : (surjectionBase.{u}).Quasicategory := SSet.JoyalHorn.quasicategory_op
  refine isCoCartesianEdge_map_of_lift hp hq (restrictionFamilyMap α) (fun x g hg => ?_) he
  obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective x
  obtain ⟨g, rfl⟩ := opObjEquiv.symm.surjective g
  have hz : (Export.relativeNerve.proj (D ⋙ opFunctor)).app _ z =
      (nerve SurjectionIndex.{u}).δ 0 g := by
    have h := congrArg opObjEquiv hg
    rw [op_δ] at h
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  let c : ComposableArrows SurjectionIndex.{u} 1 := g
  have hz' : SSet.yonedaEquiv.symm z ≫ Export.relativeNerve.proj (D ⋙ opFunctor) =
      SSet.const (objVertex (c.obj 1)) := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, hz]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  obtain ⟨v, hv⟩ := exists_eq_comp_valueIncl (SSet.yonedaEquiv.symm z) hz'
  obtain ⟨x₀, η, η', hη', hu, hu'⟩ := hex c.hom (opObjEquiv (SSet.yonedaEquiv v))
  obtain ⟨e₀, he₀, hx₀, hy₀, hpush⟩ := exists_edge_pushedEdge (F := D ⋙ opFunctor) c.hom
    (opObjEquiv.symm x₀) (SSet.yonedaEquiv v) (opObjEquiv.symm η.edge)
    ((op_δ _ _ _).trans (congrArg opObjEquiv.symm η.tgt_eq))
    ((op_δ _ _ _).trans (congrArg opObjEquiv.symm η.src_eq))
  obtain ⟨l, ⟨a⟩⟩ := hl c.hom
  obtain ⟨l', ⟨a'⟩⟩ := hl' c.hom
  let β : D ⋙ opFunctor ⟶ D' ⋙ opFunctor := Functor.whiskerRight α opFunctor
  have he₀' : (Export.relativeNerve.proj (D' ⋙ opFunctor)).app _ ((nerveMapNat β).app _ e₀) =
      homEdge c.hom :=
    (congrArg (fun φ : relativeNerve (D ⋙ opFunctor) ⟶ nerve SurjectionIndex.{u} => φ.app _ e₀)
      (nerveMapNat_proj β)).trans he₀
  refine ⟨opObjEquiv.symm e₀, ?_, ?_, ?_, ?_⟩
  · change (relativeNerve (D ⋙ opFunctor)).op.δ 1 (opObjEquiv.symm e₀) = _
    rw [op_δ]
    refine congrArg opObjEquiv.symm (hy₀.trans ((SSet.yonedaEquiv_comp _ _).symm.trans ?_))
    exact (congrArg SSet.yonedaEquiv hv).trans (Equiv.apply_symm_apply _ _)
  · refine congrArg opObjEquiv.symm (he₀.trans ?_)
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp c.hom).trans rfl |>.symm.trans
        (congrArg (𝟙 _ ≫ ·) (Category.comp_id c.hom).symm))
  · refine isCoCartesianEdge_op_of_isCartesianEdge
      (Monadicity.isCartesianEdge_proj (quasicategory_opDiagram_obj hD) c.hom
        (opObjEquiv.symm x₀) e₀ he₀ hx₀ ?_)
    rw [hpush]
    exact isTerminalArrow_opEdge a hu
  · refine isCoCartesianEdge_op_of_isCartesianEdge
      (Monadicity.isCartesianEdge_proj (quasicategory_opDiagram_obj hD') c.hom
        (opObjEquiv.symm ((α.app _).app _ x₀)) _ he₀' ?_ ?_)
    · exact (δ_naturality_apply _ _ _).symm.trans ((congrArg ((nerveMapNat β).app _) hx₀).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (valueIncl_nerveMapNat β _) _) _))
    · refine (congrArg (IsTerminalArrow _ _) ((pushedEdge_nerveMapNat c.hom β e₀ he₀ he₀').trans
        ((congrArg ((β.app _).app _) hpush).trans (congrArg opObjEquiv.symm hη'.symm)))).mpr ?_
      exact isTerminalArrow_opEdge a' hu'

end LanglandsStatement
