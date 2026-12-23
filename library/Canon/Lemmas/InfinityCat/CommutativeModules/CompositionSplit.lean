import Canon.Lemmas.InfinityCat.CommutativeModules.CompositionKeep
import Canon.Lemmas.InfinityCat.KanExtension.Single

/-!
# Splitting off the points with the last label

Let `w` be a labelled map at the position `1` of a chain of two steps.  Its points have the label
`1` or `2`.  Adjoining the points with the label `2` embeds the maps at the position `0` without
the label `2` over the rest of `w` into the maps at the position `0` over `w`.

## Main definitions

* `InfinityCat.LabelledSemiInert.IsEarly`
* `InfinityCat.LabelledSemiInert.addLast`
-/

universe u

open CategoryTheory
open InfinityCat.KanExtension

namespace InfinityCat.LabelledSemiInert

variable {σ : ComposableArrows FinPtd.{u} 2}

/-- A map at the position `0` without the label `2`. -/
def IsEarly (a : LabelledSemiInert σ) : Prop :=
  SemiInertOver.lev a.base = 0 ∧ ∀ z, a.label z ≠ 2

variable (σ) in
/-- The maps at the position `0`. -/
def IsStart (a : LabelledSemiInert σ) : Prop :=
  SemiInertOver.lev a.base = 0

variable (w : LabelledSemiInert σ)

/-- The points of `w` with the label `1`. -/
abbrev middle : Fin w.base.obj.right.card → Prop := fun z ↦ w.label z = 1

/-- The points of `w` with the label `2`. -/
abbrev late : Fin w.base.obj.right.card → Prop := fun z ↦ w.label z = 2

variable {w} in
/-- At the position `1` every point is a middle or a late one. -/
theorem middle_or_late (hw : SemiInertOver.lev w.base = 1) (z : Fin w.base.obj.right.card) :
    middle w z ∨ late w z := by
  have h := hw.ge.trans (w.lev_le_label z)
  revert h
  change _ → w.label z = 1 ∨ w.label z = 2
  generalize w.label z = x
  revert x
  decide

/-- The points added. -/
noncomputable abbrev lastCount : ℕ := (FinPtd.keepObj.{u} (late w)).card

section

variable (hw : SemiInertOver.lev w.base = 1)
  (c : Below IsEarly (keepLabelled w (middle w)))

/-- A map without the label `2` with the late points of `w` adjoined. -/
noncomputable def addLastObj : LabelledSemiInert σ where
  base := ⟨{ left := c.left.obj.base.obj.left
             right := FinPtd.of (c.left.obj.base.obj.right.card + lastCount w)
             hom := fun i ↦ (c.left.obj.base.obj.hom i).map (Fin.castAdd (lastCount w)) },
    fun i i' h hi ↦ c.left.obj.base.property i i'
      (Option.map_injective (Fin.castAdd_injective _ _) h)
      fun e ↦ hi ((congrArg (Option.map _) e).trans rfl)⟩
  label := Fin.append c.left.obj.label fun _ ↦ 2
  lev_le_label z := c.left.property.1.trans_le (Fin.zero_le _)
  label_eq_of_mem_image i z h := by
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Fin.append_left]
    exact c.left.obj.label_eq_of_mem_image i z' hz'

omit hw in
/-- The label of an old point. -/
theorem addLastObj_label_castAdd (z : Fin c.left.obj.base.obj.right.card) :
    (addLastObj w c).label (Fin.castAdd (lastCount w) z) = c.left.obj.label z :=
  Fin.append_left c.left.obj.label (fun _ ↦ 2) z

omit hw in
/-- The label of an added point. -/
theorem addLastObj_label_natAdd (k : Fin (lastCount w)) :
    (addLastObj w c).label (Fin.natAdd c.left.obj.base.obj.right.card k) = 2 :=
  Fin.append_right c.left.obj.label (fun _ ↦ 2) k

omit hw in
/-- The map on targets of the arrow to `w`. -/
noncomputable def addLastHomRight : (addLastObj w c).base.obj.right ⟶ w.base.obj.right :=
  Fin.append (fun z ↦ (c.hom.toHom.hom.right z).map (FinPtd.keptPoint (middle w)))
    (fun k : Fin (lastCount w) ↦ some (FinPtd.keptPoint (late w) k))

omit hw in
/-- It on an old point. -/
theorem addLastHomRight_castAdd (z : Fin c.left.obj.base.obj.right.card) :
    addLastHomRight w c (Fin.castAdd (lastCount w) z) =
      (c.hom.toHom.hom.right z).map (FinPtd.keptPoint (middle w)) :=
  Fin.append_left (fun z ↦ (c.hom.toHom.hom.right z).map (FinPtd.keptPoint (middle w)))
    (fun k : Fin (lastCount w) ↦ some (FinPtd.keptPoint (late w) k)) z

omit hw in
/-- It on an added point. -/
theorem addLastHomRight_natAdd (k : Fin (lastCount w)) :
    addLastHomRight w c (Fin.natAdd c.left.obj.base.obj.right.card k) =
      some (FinPtd.keptPoint (late w) k) :=
  Fin.append_right (fun z ↦ (c.hom.toHom.hom.right z).map (FinPtd.keptPoint (middle w)))
    (fun k : Fin (lastCount w) ↦ some (FinPtd.keptPoint (late w) k)) k

/-- Its arrow to `w`. -/
noncomputable def addLastHom : addLastObj w c ⟶ w :=
  ⟨ObjectProperty.homMk
    { left := c.hom.toHom.hom.left
      right := addLastHomRight w c
      w := by
        funext i
        have e : (σ.map c.hom.toHom.hom.left i).bind (fun y ↦
            (w.base.obj.hom y).bind (FinPtd.toKeep (middle w))) =
            (c.left.obj.base.obj.hom i).bind c.hom.toHom.hom.right :=
          congrFun c.hom.toHom.hom.w i
        change (σ.map c.hom.toHom.hom.left i).bind w.base.obj.hom =
          ((c.left.obj.base.obj.hom i).map (Fin.castAdd (lastCount w))).bind _
        have key : (σ.map c.hom.toHom.hom.left i).bind w.base.obj.hom =
            ((c.left.obj.base.obj.hom i).bind c.hom.toHom.hom.right).map
              (FinPtd.keptPoint (middle w)) := by
          rw [← e]
          cases σ.map c.hom.toHom.hom.left i with
          | none => rfl
          | some y =>
            change w.base.obj.hom y = ((w.base.obj.hom y).bind _).map _
            cases hy : w.base.obj.hom y with
            | none => rfl
            | some z' =>
              have hm : middle w z' := (w.label_eq_of_mem_image y z' hy).trans hw
              refine Eq.symm ((congrArg (Option.map _) (FinPtd.toKeep_of_mem _ hm)).trans ?_)
              exact congrArg (fun p : {z // middle w z} ↦ some p.1)
                ((FinPtd.keepEquiv _).symm_apply_apply ⟨z', hm⟩)
        rw [key]
        cases c.left.obj.base.obj.hom i with
        | none => rfl
        | some z =>
          exact (addLastHomRight_castAdd w c z).symm },
    fun z z' h ↦ by
      induction z using Fin.addCases with
      | left z =>
        replace h := (addLastHomRight_castAdd w c z).symm.trans h
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
        exact (addLastObj_label_castAdd w _ z).trans_le (c.hom.label_le z p hp)
      | right k =>
        replace h := (addLastHomRight_natAdd w c k).symm.trans h
        obtain rfl := Option.some.inj h
        exact (addLastObj_label_natAdd w _ k).trans_le
          ((FinPtd.keepEquiv (late w)).symm k).2.ge⟩

variable {c} {c' : Below IsEarly (keepLabelled w (middle w))}

/-- The map on targets of an arrow with the late points kept. -/
noncomputable def addLastMapRight (f : c ⟶ c') :
    (addLastObj w c).base.obj.right ⟶ (addLastObj w c').base.obj.right :=
  Fin.append (fun z ↦ (f.left.hom.toHom.hom.right z).map (Fin.castAdd (lastCount w)))
    (fun k : Fin (lastCount w) ↦ some (Fin.natAdd c'.left.obj.base.obj.right.card k))

omit hw in
/-- It on an old point. -/
theorem addLastMapRight_castAdd (f : c ⟶ c') (z : Fin c.left.obj.base.obj.right.card) :
    addLastMapRight w f (Fin.castAdd (lastCount w) z) =
      (f.left.hom.toHom.hom.right z).map (Fin.castAdd (lastCount w)) :=
  Fin.append_left (fun z ↦ (f.left.hom.toHom.hom.right z).map (Fin.castAdd (lastCount w)))
    (fun k : Fin (lastCount w) ↦ some (Fin.natAdd c'.left.obj.base.obj.right.card k)) z

omit hw in
/-- It on an added point. -/
theorem addLastMapRight_natAdd (f : c ⟶ c') (k : Fin (lastCount w)) :
    addLastMapRight w f (Fin.natAdd c.left.obj.base.obj.right.card k) =
      some (Fin.natAdd c'.left.obj.base.obj.right.card k) :=
  Fin.append_right (fun z ↦ (f.left.hom.toHom.hom.right z).map (Fin.castAdd (lastCount w)))
    (fun k : Fin (lastCount w) ↦ some (Fin.natAdd c'.left.obj.base.obj.right.card k)) k

/-- An arrow with the late points kept. -/
noncomputable def addLastMap (f : c ⟶ c') : addLastObj w c ⟶ addLastObj w c' :=
  ⟨ObjectProperty.homMk
    { left := f.left.hom.toHom.hom.left
      right := addLastMapRight w f
      w := by
        funext i
        have e : (σ.map f.left.hom.toHom.hom.left i).bind c'.left.obj.base.obj.hom =
            (c.left.obj.base.obj.hom i).bind f.left.hom.toHom.hom.right :=
          congrFun f.left.hom.toHom.hom.w i
        change (σ.map f.left.hom.toHom.hom.left i).bind
            (fun y ↦ (c'.left.obj.base.obj.hom y).map (Fin.castAdd (lastCount w))) =
          ((c.left.obj.base.obj.hom i).map (Fin.castAdd (lastCount w))).bind _
        refine (Option.map_bind ..).symm.trans ((congrArg (Option.map _) e).trans ?_)
        cases c.left.obj.base.obj.hom i with
        | none => rfl
        | some z =>
          exact (addLastMapRight_castAdd w f z).symm },
    fun z z' h ↦ by
      induction z using Fin.addCases with
      | left z =>
        replace h := (addLastMapRight_castAdd w f z).symm.trans h
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
        refine le_of_eq_of_le (addLastObj_label_castAdd w _ z) ?_
        exact (f.left.hom.label_le z p hp).trans_eq
          (addLastObj_label_castAdd w _ p).symm
      | right k =>
        replace h := (addLastMapRight_natAdd w f k).symm.trans h
        obtain rfl := Option.some.inj h
        exact ((addLastObj_label_natAdd w _ k).trans
          (addLastObj_label_natAdd w _ k).symm).le⟩

/-- The arrow to `w` on an old point. -/
theorem addLastHom_castAdd (z : Fin c.left.obj.base.obj.right.card) :
    (addLastHom w hw c).toHom.hom.right (Fin.castAdd (lastCount w) z) =
      (c.hom.toHom.hom.right z).map (FinPtd.keptPoint (middle w)) :=
  addLastHomRight_castAdd w c z

/-- The arrow to `w` on an added point. -/
theorem addLastHom_natAdd (k : Fin (lastCount w)) :
    (addLastHom w hw c).toHom.hom.right (Fin.natAdd c.left.obj.base.obj.right.card k) =
      some (FinPtd.keptPoint (late w) k) :=
  addLastHomRight_natAdd w c k

/-- An arrow with the late points kept, on an old point. -/
theorem addLastMap_castAdd (f : c ⟶ c') (z : Fin c.left.obj.base.obj.right.card) :
    (addLastMap w f).toHom.hom.right (Fin.castAdd (lastCount w) z) =
      (f.left.hom.toHom.hom.right z).map (Fin.castAdd (lastCount w)) :=
  addLastMapRight_castAdd w f z

/-- An arrow with the late points kept, on an added point. -/
theorem addLastMap_natAdd (f : c ⟶ c') (k : Fin (lastCount w)) :
    (addLastMap w f).toHom.hom.right (Fin.natAdd c.left.obj.base.obj.right.card k) =
      some (Fin.natAdd c'.left.obj.base.obj.right.card k) :=
  addLastMapRight_natAdd w f k

/-- The arrows with the late points kept lie over `w`. -/
theorem addLastMap_comp (f : c ⟶ c') :
    addLastMap w f ≫ addLastHom w hw c' = addLastHom w hw c := by
  refine hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (funext fun z ↦ ?_)))
  change ((addLastMap w f).toHom.hom.right z).bind (addLastHom w hw c').toHom.hom.right =
    (addLastHom w hw c).toHom.hom.right z
  have e := congrArg (fun g : c.left.obj ⟶ keepLabelled w (middle w) ↦ g.toHom.hom.right)
    (CostructuredArrow.w f)
  induction z using Fin.addCases with
  | left z =>
    erw [addLastMap_castAdd, addLastHom_castAdd, Option.bind_map]
    refine Eq.trans ?_ ((Option.map_bind ..).symm.trans (congrArg (Option.map _) (congrFun e z)))
    exact congrArg (Option.bind _) (funext fun p ↦ addLastHom_castAdd w hw p)
  | right k =>
    erw [addLastMap_natAdd, addLastHom_natAdd]
    exact addLastHom_natAdd w hw k

end

variable (hw : SemiInertOver.lev w.base = 1)

/-- Adjoining the late points of `w`. -/
noncomputable def addLast :
    Below IsEarly (keepLabelled w (middle w)) ⥤ Below (IsStart σ) w where
  obj c := CostructuredArrow.mk (S := ObjectProperty.ι (IsStart σ))
    (Y := (⟨addLastObj w c, c.left.property.1⟩ : ObjectProperty.FullSubcategory (IsStart σ)))
    (addLastHom w hw c)
  map f := CostructuredArrow.homMk (ObjectProperty.homMk (addLastMap w f))
    (addLastMap_comp w hw f)
  map_id c := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (hom_ext
    (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun z ↦ by
      change (addLastMap w (𝟙 c)).toHom.hom.right z = some z
      induction z using Fin.addCases with
      | left z => exact addLastMap_castAdd w (𝟙 c) z
      | right k => exact addLastMap_natAdd w (𝟙 c) k)))))
  map_comp {c c' c''} f g := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (hom_ext
    (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun z ↦ by
      change (addLastMap w (f ≫ g)).toHom.hom.right z =
        ((addLastMap w f).toHom.hom.right z).bind (addLastMap w g).toHom.hom.right
      induction z using Fin.addCases with
      | left z =>
        erw [addLastMap_castAdd, addLastMap_castAdd, Option.bind_map]
        refine Eq.trans ?_ (congrArg (Option.bind _) (funext fun p ↦
          (addLastMap_castAdd w g p).symm))
        exact Option.map_bind ..
      | right k =>
        erw [addLastMap_natAdd, addLastMap_natAdd]
        exact (addLastMap_natAdd w g k).symm)))))

instance : (addLast w hw).Faithful where
  map_injective {c c'} f g h := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (hom_ext
    (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun z ↦ by
      have e := congrFun (congrArg (fun φ : (addLast w hw).obj c ⟶ (addLast w hw).obj c' ↦
        φ.left.hom.toHom.hom.right) h) (Fin.castAdd (lastCount w) z)
      exact Option.map_injective (Fin.castAdd_injective _ (lastCount w))
        ((addLastMap_castAdd w f z).symm.trans (e.trans (addLastMap_castAdd w g z))))))))

end InfinityCat.LabelledSemiInert
