import Canon.Lemmas.InfinityCat.CommutativeModules.CompositionSplitImage
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion

/-!
# The two parts of the cone at a map at the position `1`

The cone at `w` of maps at the position `0` with the late points adjoined maps to the cone at the
middle points and to the constant cone at the late points, by inert arrows that keep the labels.
At the apex the two arrows cover all points of `w`.

## Main definitions and results

* `InfinityCat.LabelledSemiInert.toMiddleCone`, `InfinityCat.LabelledSemiInert.toLateCone`
-/

universe u

open CategoryTheory
open InfinityCat.KanExtension

namespace InfinityCat.LabelledSemiInert

variable {σ : ComposableArrows FinPtd.{u} 2} (w : LabelledSemiInert σ)
  (hw : SemiInertOver.lev w.base = 1)

/-- The cone at `w` on the maps with the late points adjoined. -/
noncomputable abbrev splitCone :
    Join (Below IsEarly (keepLabelled w (middle w))) (Fin 1) ⥤ LabelledSemiInert σ :=
  Join.mapPair (addLast w hw) (𝟭 (Fin 1)) ⋙ cone (IsStart σ) (ComposableArrows.mk₀ w)

/-- Forgetting the added points, as an arrow of labelled maps. -/
noncomputable def retractLastHom (c : Below IsEarly (keepLabelled w (middle w))) :
    addLastObj w c ⟶ c.left.obj :=
  ⟨ObjectProperty.homMk
    { left := 𝟙 _
      right := retractLast w c
      w := by
        refine ((congrArg (· ≫ _) (σ.map_id _)).trans (Category.id_comp _)).trans
          (funext fun i ↦ ?_)
        change _ = ((c.left.obj.base.obj.hom i).map _).bind _
        cases c.left.obj.base.obj.hom i with
        | none => rfl
        | some z => exact (retractLast_castAdd c z).symm },
    fun z p h ↦ by
      change retractLast w c z = some p at h
      induction z using Fin.addCases with
      | left z =>
        obtain rfl := Option.some.inj ((retractLast_castAdd c z).symm.trans h)
        exact (addLastObj_label_castAdd w c _).le
      | right k =>
        exact absurd ((retractLast_natAdd c k).symm.trans h) (Option.some_ne_none p).symm⟩

/-- Forgetting the added points is inert and keeps the labels. -/
theorem isInertHom_retractLastHom (c : Below IsEarly (keepLabelled w (middle w))) :
    IsInertHom (retractLastHom w c) := by
  refine ⟨fun p ↦ ⟨Fin.castAdd (lastCount w) p, retractLast_castAdd c p, fun z hz ↦ ?_⟩,
    fun z p h ↦ ?_, Or.inl rfl⟩
  · change retractLast w c z = some p at hz
    induction z using Fin.addCases with
    | left z => rw [Option.some.inj ((retractLast_castAdd c z).symm.trans hz)]
    | right k =>
      exact absurd ((retractLast_natAdd c k).symm.trans hz) (Option.some_ne_none p).symm
  · change retractLast w c z = some p at h
    induction z using Fin.addCases with
    | left z =>
      obtain rfl := Option.some.inj ((retractLast_castAdd c z).symm.trans h)
      exact addLastObj_label_castAdd w c _
    | right k =>
      exact absurd ((retractLast_natAdd c k).symm.trans h) (Option.some_ne_none p).symm

/-- The transformation to the cone at the middle points. -/
noncomputable def toMiddleCone :
    splitCone w hw ⟶ cone IsEarly (ComposableArrows.mk₀ (keepLabelled w (middle w))) where
  app
    | .left c => retractLastHom w c
    | .right j => match j with
      | 0 => toKeepLabelled w (middle w)
  naturality := by
    intro z z' φ
    cases φ with
    | left c c' f =>
      refine hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
        (funext fun z ↦ ?_)))
      change ((addLastMap w f).toHom.hom.right z).bind (retractLast w c') =
        (retractLast w c z).bind f.left.hom.toHom.hom.right
      induction z using Fin.addCases with
      | left z =>
        erw [addLastMap_castAdd, retractLast_castAdd]
        refine (Option.bind_map ..).trans (Eq.trans ?_ (Option.bind_some ..).symm)
        refine Eq.trans (congrArg (Option.bind _) (funext fun p ↦ retractLast_castAdd c' p)) ?_
        exact Option.bind_fun_some _
      | right k =>
        erw [addLastMap_natAdd, retractLast_natAdd]
        exact retractLast_natAdd c' k
    | right i j f =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact (Category.id_comp (toKeepLabelled w (middle w))).trans (Category.comp_id _).symm
    | edge c j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      change (addLastHom w hw c ≫ 𝟙 w) ≫ toKeepLabelled w (middle w) =
        retractLastHom w c ≫ c.hom ≫ 𝟙 _
      rw [Category.comp_id, Category.comp_id]
      refine hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
        (funext fun z ↦ ?_)))
      change ((addLastHom w hw c).toHom.hom.right z).bind (FinPtd.toKeep (middle w)) =
        (retractLast w c z).bind c.hom.toHom.hom.right
      induction z using Fin.addCases with
      | left z =>
        erw [addLastHom_castAdd, retractLast_castAdd]
        cases h : c.hom.toHom.hom.right z with
        | none => exact h.symm
        | some m => exact ((FinPtd.toKeep_eq_some (middle w)).2 rfl).trans h.symm
      | right k =>
        erw [addLastHom_natAdd, retractLast_natAdd]
        exact FinPtd.toKeep_of_not (middle w) fun hm ↦ by
          have h' : (1 : Fin 3) = 2 := hm.symm.trans ((FinPtd.keepEquiv (late w)).symm k).2
          exact absurd h' (by decide)

/-- Its components are inert and keep the labels. -/
theorem isInertHom_toMiddleCone
    (z : Join (Below IsEarly (keepLabelled w (middle w))) (Fin 1)) :
    IsInertHom ((toMiddleCone w hw).app z) := by
  rcases z with c | j
  · exact isInertHom_retractLastHom w c
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact isInertHom_toKeepLabelled w (middle w)

/-- The arrow to the apex. -/
def toApexHom {K : Type u} [Category.{0} K] :
    ∀ z : Join K (Fin 1), z ⟶ Join.right (0 : Fin 1)
  | .left c => Join.edge c 0
  | .right j => (Join.inclRight K (Fin 1)).map (homOfLE (Subsingleton.elim (α := Fin 1) j 0).le)

include hw in
/-- The image has no late point. -/
theorem isNull_keepLabelled_late : SemiInertOver.IsNull (keepLabelled w (late w)).base := fun i ↦ by
  change (w.base.obj.hom i).bind (FinPtd.toKeep (late w)) = none
  cases h : w.base.obj.hom i with
  | none => rfl
  | some z =>
    refine FinPtd.toKeep_of_not (late w) fun hl ↦ ?_
    have h' : (1 : Fin 3) = 2 := ((w.label_eq_of_mem_image i z h).trans hw).symm.trans hl
    exact absurd h' (by decide)

/-- The transformation to the constant cone at the late points. -/
noncomputable def toLateCone :
    splitCone w hw ⟶ (Functor.const _).obj (keepLabelled w (late w)) where
  app z := (splitCone w hw).map (toApexHom z) ≫ toKeepLabelled w (late w)
  naturality z z' φ :=
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toKeepLabelled w (late w))
      ((splitCone w hw).map_comp φ (toApexHom z')).symm).trans
        (congrArg (fun ψ ↦ (splitCone w hw).map ψ ≫ toKeepLabelled w (late w))
          (Subsingleton.elim (h := NerveCone.hom_right_subsingleton z 0) _ _)))).trans
            (Category.comp_id _).symm

/-- Its components are inert and keep the labels. -/
theorem isInertHom_toLateCone
    (z : Join (Below IsEarly (keepLabelled w (middle w))) (Fin 1)) :
    IsInertHom ((toLateCone w hw).app z) := by
  rcases z with c | j
  · change IsInertHom ((addLastHom w hw c ≫ 𝟙 w) ≫ toKeepLabelled w (late w))
    rw [Category.comp_id]
    have hright : ∀ k, ((addLastHom w hw c).toHom.hom.right
        (Fin.natAdd c.left.obj.base.obj.right.card k)).bind (FinPtd.toKeep (late w)) = some k :=
      fun k ↦ (congrArg (Option.bind · _) (addLastHom_natAdd w hw k)).trans
        ((FinPtd.toKeep_eq_some (late w)).2 rfl)
    have hleft : ∀ y, ((addLastHom w hw c).toHom.hom.right
        (Fin.castAdd (lastCount w) y)).bind (FinPtd.toKeep (late w)) = none := fun y ↦ by
      erw [addLastHom_castAdd]
      cases c.hom.toHom.hom.right y with
      | none => rfl
      | some m =>
        exact FinPtd.toKeep_of_not (late w) fun hl ↦ by
          have h' : (1 : Fin 3) = 2 := ((FinPtd.keepEquiv (middle w)).symm m).2.symm.trans hl
          exact absurd h' (by decide)
    refine ⟨fun p ↦ ⟨Fin.natAdd c.left.obj.base.obj.right.card p, hright p, fun z hz ↦ ?_⟩,
      fun z p hz ↦ ?_, Or.inr (isNull_keepLabelled_late w hw)⟩
    · change ((addLastHom w hw c).toHom.hom.right z).bind (FinPtd.toKeep (late w)) = some p at hz
      induction z using Fin.addCases with
      | left y => exact absurd ((hleft y).symm.trans hz) (Option.some_ne_none p).symm
      | right k => rw [Option.some.inj ((hright k).symm.trans hz)]
    · change ((addLastHom w hw c).toHom.hom.right z).bind (FinPtd.toKeep (late w)) = some p at hz
      induction z using Fin.addCases with
      | left y => exact absurd ((hleft y).symm.trans hz) (Option.some_ne_none p).symm
      | right k =>
        exact (addLastObj_label_natAdd w c k).trans ((FinPtd.keepEquiv (late w)).symm p).2.symm
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    have e : (splitCone w hw).map (toApexHom (.right 0)) = 𝟙 _ :=
      (congrArg (splitCone w hw).map (Subsingleton.elim
        (h := NerveCone.hom_right_subsingleton _ 0) _ (𝟙 _))).trans ((splitCone w hw).map_id _)
    change IsInertHom ((splitCone w hw).map (toApexHom (.right 0)) ≫ toKeepLabelled w (late w))
    rw [e]
    exact (congrArg IsInertHom (Category.id_comp (toKeepLabelled w (late w)))).mpr
      (isInertHom_toKeepLabelled w (late w))

end InfinityCat.LabelledSemiInert
