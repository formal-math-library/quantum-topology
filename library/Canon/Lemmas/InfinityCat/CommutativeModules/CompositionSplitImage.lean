import Canon.Lemmas.InfinityCat.CommutativeModules.CompositionSplit
import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveImage

/-!
# Adjoining the late points is an embedding with reflective image

Forgetting the points with the label `2` and those over the late points of `w`, and adjoining the
late points, gives a reflection into the image of `addLast`.

## Main results

* `InfinityCat.LabelledSemiInert.hasReflections_inImage_addLast`
-/

universe u

open CategoryTheory
open InfinityCat.KanExtension

namespace InfinityCat.LabelledSemiInert

variable {σ : ComposableArrows FinPtd.{u} 2} (w : LabelledSemiInert σ)

/-- Forgetting the added points. -/
noncomputable def retractLast (c : Below IsEarly (keepLabelled w (middle w))) :
    (addLastObj w c).base.obj.right ⟶ c.left.obj.base.obj.right :=
  Fin.append some fun _ : Fin (lastCount w) ↦ none

variable {w}

/-- The old points stay. -/
theorem retractLast_castAdd (c : Below IsEarly (keepLabelled w (middle w)))
    (z : Fin c.left.obj.base.obj.right.card) :
    retractLast w c (Fin.castAdd (lastCount w) z) = some z :=
  Fin.append_left some (fun _ : Fin (lastCount w) ↦ none) z

/-- The added points are forgotten. -/
theorem retractLast_natAdd (c : Below IsEarly (keepLabelled w (middle w)))
    (k : Fin (lastCount w)) :
    retractLast w c (Fin.natAdd c.left.obj.base.obj.right.card k) = none :=
  Fin.append_right some (fun _ : Fin (lastCount w) ↦ none) k

variable (hw : SemiInertOver.lev w.base = 1)
include hw

/-- Over a point that is not late an arrow into the image hits an old point, and over a late one
the added one. -/
theorem app_addLast_cases {a : Below (IsStart σ) w}
    {c : Below IsEarly (keepLabelled w (middle w))} (h : a ⟶ (addLast w hw).obj c)
    {z : Fin a.left.obj.base.obj.right.card} {z' : Fin (addLastObj w c).base.obj.right.card}
    (hz : h.left.hom.toHom.hom.right z = some z') :
    (∃ p, z' = Fin.castAdd (lastCount w) p ∧
        ∀ y, a.hom.toHom.hom.right z = some y → middle w y) ∨
      ∃ k, z' = Fin.natAdd c.left.obj.base.obj.right.card k ∧
        a.hom.toHom.hom.right z = some (FinPtd.keptPoint (late w) k) := by
  have e : a.hom.toHom.hom.right z = (addLastHom w hw c).toHom.hom.right z' := by
    refine (congrFun (congrArg (fun g : a.left.obj ⟶ w ↦ g.toHom.hom.right)
      (CostructuredArrow.w h)) z).symm.trans ?_
    change (h.left.hom.toHom.hom.right z).bind _ = _
    rw [hz]
    rfl
  induction z' using Fin.addCases with
  | left p =>
    refine Or.inl ⟨p, rfl, fun y hy ↦ ?_⟩
    obtain ⟨m, -, rfl⟩ :=
      Option.map_eq_some_iff.1 ((addLastHom_castAdd w hw p).symm.trans (e.symm.trans hy))
    exact ((FinPtd.keepEquiv (middle w)).symm m).2
  | right k => exact Or.inr ⟨k, rfl, e.trans (addLastHom_natAdd w hw k)⟩

/-- An arrow into the image is determined on the points over no late one by its retraction. -/
theorem map_castAdd_bind_retractLast {a : Below (IsStart σ) w}
    {c : Below IsEarly (keepLabelled w (middle w))} (h : a ⟶ (addLast w hw).obj c)
    {z : Fin a.left.obj.base.obj.right.card}
    (hz : ∀ y, a.hom.toHom.hom.right z = some y → ¬ late w y) :
    ((h.left.hom.toHom.hom.right z).bind (retractLast w c)).map (Fin.castAdd (lastCount w)) =
      h.left.hom.toHom.hom.right z := by
  cases hh : h.left.hom.toHom.hom.right z with
  | none => rfl
  | some z' =>
    rcases app_addLast_cases hw h hh with ⟨p, rfl, -⟩ | ⟨k, -, hk⟩
    · exact congrArg (Option.map _) (retractLast_castAdd c p)
    · exact absurd ((FinPtd.keepEquiv (late w)).symm k).2 (hz _ hk)

/-- The retraction of an arrow into the image lies over the middle points. -/
theorem bind_retractLast_bind {a : Below (IsStart σ) w}
    {c : Below IsEarly (keepLabelled w (middle w))} (h : a ⟶ (addLast w hw).obj c)
    (z : Fin a.left.obj.base.obj.right.card) :
    ((h.left.hom.toHom.hom.right z).bind (retractLast w c)).bind c.hom.toHom.hom.right =
      (a.hom.toHom.hom.right z).bind (FinPtd.toKeep (middle w)) := by
  refine Eq.trans ?_ (congrArg (Option.bind · _) (congrFun (congrArg
    (fun g : a.left.obj ⟶ w ↦ g.toHom.hom.right) (CostructuredArrow.w h)) z))
  change _ = ((h.left.hom.toHom.hom.right z).bind (addLastHom w hw c).toHom.hom.right).bind _
  cases h.left.hom.toHom.hom.right z with
  | none => rfl
  | some z' =>
    change (retractLast w c z').bind _ = ((addLastHom w hw c).toHom.hom.right z').bind _
    induction z' using Fin.addCases with
    | left p =>
      erw [retractLast_castAdd, addLastHom_castAdd, Option.bind_some]
      cases c.hom.toHom.hom.right p with
      | none => rfl
      | some m => exact ((FinPtd.toKeep_eq_some (middle w)).2 rfl).symm
    | right k =>
      erw [retractLast_natAdd, addLastHom_natAdd]
      exact (FinPtd.toKeep_of_not (middle w) fun hm ↦ by
        have hm' : (1 : Fin 3) = 2 := hm.symm.trans ((FinPtd.keepEquiv (late w)).symm k).2
        exact absurd hm' (by decide)).symm

omit hw in
/-- The arrow to the late points given by an arrow into the image is that of `w`. -/
theorem isLate_iff (y : Fin w.base.obj.right.card) :
    late w y ↔ ∃ k, FinPtd.keptPoint (late w) k = y :=
  ⟨fun h ↦ ⟨FinPtd.keepEquiv (late w) ⟨y, h⟩,
    congrArg Subtype.val ((FinPtd.keepEquiv (late w)).symm_apply_apply ⟨y, h⟩)⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ ((FinPtd.keepEquiv (late w)).symm k).2⟩

/-- The retraction of an arrow into the image keeps the labels in order. -/
theorem label_le_of_bind_retractLast {a : Below (IsStart σ) w}
    {c : Below IsEarly (keepLabelled w (middle w))} (h : a ⟶ (addLast w hw).obj c)
    {z : Fin a.left.obj.base.obj.right.card} {p : Fin c.left.obj.base.obj.right.card}
    (hp : (h.left.hom.toHom.hom.right z).bind (retractLast w c) = some p) :
    a.left.obj.label z ≤ c.left.obj.label p := by
  obtain ⟨z', hz, hz'⟩ := Option.bind_eq_some_iff.1 hp
  rcases app_addLast_cases hw h hz with ⟨p', rfl, -⟩ | ⟨k, rfl, -⟩
  · obtain rfl := Option.some.inj ((retractLast_castAdd c p').symm.trans hz')
    exact (h.left.hom.label_le z _ hz).trans_eq (addLastObj_label_castAdd w c p')
  · exact absurd ((retractLast_natAdd c k).symm.trans hz') (Option.some_ne_none p).symm

/-- Distinct maps stay distinct when the late points are adjoined. -/
theorem addLast_obj_injective : Function.Injective (addLast w hw).obj := by
  intro c c' h
  obtain ⟨⟨⟨⟨⟨i, T, α⟩, hα⟩, l, h₁, h₂⟩, he⟩, g, rfl⟩ := c.mk_surjective
  obtain ⟨⟨⟨⟨⟨i', T', α'⟩, hα'⟩, l', h₁', h₂'⟩, he'⟩, g', rfl⟩ := c'.mk_surjective
  obtain rfl : i = i' := congrArg (fun z ↦ z.left.obj.base.obj.left) h
  obtain rfl : T = T' := by
    have e : T.card + lastCount w = T'.card + lastCount w :=
      congrArg (fun z ↦ z.left.obj.base.obj.right.card) h
    exact congrArg FinPtd.of (Nat.add_right_cancel e)
  let c₁ : Below IsEarly (keepLabelled w (middle w)) := CostructuredArrow.mk
    (S := ObjectProperty.ι IsEarly)
    (Y := (⟨⟨⟨⟨i, T, α⟩, hα⟩, l, h₁, h₂⟩, he⟩ : ObjectProperty.FullSubcategory IsEarly)) g
  let c₂ : Below IsEarly (keepLabelled w (middle w)) := CostructuredArrow.mk
    (S := ObjectProperty.ι IsEarly)
    (Y := (⟨⟨⟨⟨i, T, α'⟩, hα'⟩, l', h₁', h₂'⟩, he'⟩ : ObjectProperty.FullSubcategory IsEarly)) g'
  have ea : (addLastObj w c₁).base.obj.hom = (addLastObj w c₂).base.obj.hom := eq_of_heq
    (congr_arg_heq (fun z : Below (IsStart σ) w ↦ z.left.obj.base.obj.hom) h)
  obtain rfl : α = α' := funext fun j ↦
    Option.map_injective (Fin.castAdd_injective _ (lastCount w)) (congrFun ea j)
  have el : (addLastObj w c₁).label = (addLastObj w c₂).label := eq_of_heq
    (congr_arg_heq (fun z : Below (IsStart σ) w ↦ z.left.obj.label) h)
  obtain rfl : l = l' := funext fun z ↦
    (Fin.append_left l (fun _ : Fin (lastCount w) ↦ 2) z).symm.trans
      ((congrFun el (Fin.castAdd (lastCount w) z)).trans
        (Fin.append_left l' (fun _ : Fin (lastCount w) ↦ 2) z))
  have eg : (addLastHom w hw c₁).toHom.hom.right = (addLastHom w hw c₂).toHom.hom.right :=
    eq_of_heq (congr_arg_heq (fun z : Below (IsStart σ) w ↦ z.hom.toHom.hom.right) h)
  obtain rfl : g = g' := hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext
    (Subsingleton.elim _ _) (funext fun z ↦
      Option.map_injective (Subtype.val_injective.comp (FinPtd.keepEquiv (middle w)).symm.injective)
        ((addLastHom_castAdd w hw (c := c₁) z).symm.trans
          ((congrFun eg (Fin.castAdd (lastCount w) z)).trans
            (addLastHom_castAdd w hw (c := c₂) z))))))
  rfl

/-- An arrow between images is the image of one. -/
theorem full_addLast : (addLast w hw).Full := by
  refine ⟨fun {c c'} f ↦ ?_⟩
  have hlate : ∀ z y, (addLastHom w hw c).toHom.hom.right (Fin.castAdd (lastCount w) z) = some y →
      ¬ late w y := fun z y hy hl ↦ by
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 ((addLastHom_castAdd w hw z).symm.trans hy)
    have h' : (1 : Fin 3) = 2 := ((FinPtd.keepEquiv (middle w)).symm m).2.symm.trans hl
    exact absurd h' (by decide)
  let r : c.left.obj.base.obj.right ⟶ c'.left.obj.base.obj.right := fun z ↦
    (f.left.hom.toHom.hom.right (Fin.castAdd (lastCount w) z)).bind (retractLast w c')
  have hr : ∀ z, (r z).map (Fin.castAdd (lastCount w)) =
      f.left.hom.toHom.hom.right (Fin.castAdd (lastCount w) z) :=
    fun z ↦ map_castAdd_bind_retractLast hw f (hlate z)
  let k : c.left.obj ⟶ c'.left.obj := ⟨ObjectProperty.homMk
    { left := f.left.hom.toHom.hom.left
      right := r
      w := by
        funext i
        have e : (σ.map f.left.hom.toHom.hom.left i).bind (addLastObj w c').base.obj.hom =
            ((addLastObj w c).base.obj.hom i).bind f.left.hom.toHom.hom.right :=
          congrFun f.left.hom.toHom.hom.w i
        refine Option.map_injective (Fin.castAdd_injective _ (lastCount w)) ?_
        refine (Option.map_bind ..).trans (e.trans ?_)
        change ((c.left.obj.base.obj.hom i).map _).bind _ = _
        refine (Option.bind_map ..).trans (Eq.trans ?_ (Option.map_bind ..).symm)
        exact congrArg (Option.bind _) (funext fun z ↦ (hr z).symm) },
    fun z p hp ↦ (addLastObj_label_castAdd w c z).symm.trans_le
      (label_le_of_bind_retractLast hw f hp)⟩
  refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk k)
    (hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
      (funext fun z ↦ ?_)))), CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (hom_ext
    (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun z ↦ ?_)))))⟩
  · refine (bind_retractLast_bind hw f _).trans ?_
    refine (congrArg (Option.bind · _) (addLastHom_castAdd w hw z)).trans ?_
    change Option.bind ((c.hom.toHom.hom.right z).map _) _ = c.hom.toHom.hom.right z
    cases c.hom.toHom.hom.right z with
    | none => rfl
    | some m => exact (FinPtd.toKeep_eq_some (middle w)).2 rfl
  · induction z using Fin.addCases with
    | left z => exact (addLastMap_castAdd w _ z).trans (hr z)
    | right j =>
      refine (addLastMap_natAdd w _ j).trans ?_
      have e : (f.left.hom.toHom.hom.right
          (Fin.natAdd c.left.obj.base.obj.right.card j)).bind
            (addLastHom w hw c').toHom.hom.right = some (FinPtd.keptPoint (late w) j) :=
        (congrFun (congrArg (fun g : (addLastObj w c) ⟶ w ↦ g.toHom.hom.right)
          (CostructuredArrow.w f)) _).trans (addLastHom_natAdd w hw j)
      obtain ⟨z', hz', hz''⟩ := Option.bind_eq_some_iff.1 e
      rcases app_addLast_cases hw f hz' with ⟨p, -, hp⟩ | ⟨k', rfl, hk'⟩
      · have h' : (1 : Fin 3) = 2 := (hp _ (addLastHom_natAdd w hw j)).symm.trans
          ((FinPtd.keepEquiv (late w)).symm j).2
        exact absurd h' (by decide)
      · obtain rfl : j = k' := (Subtype.val_injective.comp
          (FinPtd.keepEquiv (late w)).symm.injective)
            (Option.some.inj ((addLastHom_natAdd w hw j).symm.trans hk'))
        exact hz'.symm

omit hw in
/-- The points neither with the label `2` nor over a late point. -/
abbrev notLate (a : Below (IsStart σ) w) : Fin a.left.obj.base.obj.right.card → Prop :=
  fun z ↦ a.left.obj.label z ≠ 2 ∧ ∀ y, a.hom.toHom.hom.right z = some y → ¬ late w y

/-- **The image is reflective.** -/
theorem hasReflections_inImage_addLast :
    Reflective.HasReflections (Reflective.inImage (addLast w hw)) := by
  intro a _
  have := full_addLast hw
  have hmid : ∀ y, ¬ late w y → middle w y := fun y h ↦ (middle_or_late hw y).resolve_right h
  have him : ∀ i z, a.left.obj.base.obj.hom i = some z → notLate a z := fun i z hz ↦ by
    have h0 : a.left.obj.label z = 0 :=
      (a.left.obj.label_eq_of_mem_image i z hz).trans a.left.property
    refine ⟨h0.trans_ne (by decide), fun y hy hl ↦ ?_⟩
    have e : (σ.map a.hom.toHom.hom.left i).bind w.base.obj.hom =
        (a.left.obj.base.obj.hom i).bind a.hom.toHom.hom.right :=
      congrFun a.hom.toHom.hom.w i
    rw [hz] at e
    obtain ⟨j, -, hj⟩ := Option.bind_eq_some_iff.1 (e.trans hy)
    have h' : (1 : Fin 3) = 2 :=
      ((w.label_eq_of_mem_image j y hj).trans hw).symm.trans hl
    exact absurd h' (by decide)
  let A := keepLabelled a.left.obj (notLate a)
  have hA : IsEarly A := ⟨a.left.property, fun p ↦ ((FinPtd.keepEquiv (notLate a)).symm p).2.1⟩
  let g : A ⟶ keepLabelled w (middle w) := ⟨ObjectProperty.homMk
    { left := a.hom.toHom.hom.left
      right := fun p ↦ (a.hom.toHom.hom.right (FinPtd.keptPoint (notLate a) p)).bind
        (FinPtd.toKeep (middle w))
      w := by
        funext i
        have e : (σ.map a.hom.toHom.hom.left i).bind w.base.obj.hom =
            (a.left.obj.base.obj.hom i).bind a.hom.toHom.hom.right :=
          congrFun a.hom.toHom.hom.w i
        change (σ.map a.hom.toHom.hom.left i).bind
            (fun y ↦ (w.base.obj.hom y).bind (FinPtd.toKeep (middle w))) =
          ((a.left.obj.base.obj.hom i).bind (FinPtd.toKeep (notLate a))).bind _
        refine ((Option.bind_assoc ..).symm.trans ((congrArg (Option.bind · _) e).trans ?_))
        refine (Option.bind_assoc ..).trans (Eq.trans ?_ (Option.bind_assoc ..).symm)
        cases hz : a.left.obj.base.obj.hom i with
        | none => rfl
        | some z =>
          refine Eq.symm ((congrArg (Option.bind · _)
            (FinPtd.toKeep_of_mem (notLate a) (him i z hz))).trans ?_)
          exact congrArg (fun p : {z // notLate a z} ↦ (a.hom.toHom.hom.right p.1).bind _)
            ((FinPtd.keepEquiv (notLate a)).symm_apply_apply ⟨z, him i z hz⟩) },
    fun p m hm ↦ by
      obtain ⟨y, hy, hym⟩ := Option.bind_eq_some_iff.1 hm
      exact (a.hom.label_le _ y hy).trans_eq
        (congrArg w.label ((FinPtd.toKeep_eq_some (middle w)).1 hym).symm)⟩
  let c₀ : Below IsEarly (keepLabelled w (middle w)) := CostructuredArrow.mk
    (S := ObjectProperty.ι IsEarly) (Y := (⟨A, hA⟩ : ObjectProperty.FullSubcategory IsEarly)) g
  let v : a.left.obj.base.obj.right ⟶ (addLastObj w c₀).base.obj.right := fun z ↦
    (FinPtd.toKeep (notLate a) z).elim (((a.hom.toHom.hom.right z).bind
      (FinPtd.toKeep (late w))).map (Fin.natAdd A.base.obj.right.card))
      fun p ↦ some (Fin.castAdd (lastCount w) p)
  have hv₁ : ∀ {z} (h : notLate a z), v z =
      some (Fin.castAdd (lastCount w) (FinPtd.keepEquiv (notLate a) ⟨z, h⟩)) := fun h ↦
    congrArg (fun o : Option _ ↦ o.elim _ _) (FinPtd.toKeep_of_mem (notLate a) h)
  have hv₂ : ∀ {z}, ¬ notLate a z → v z = ((a.hom.toHom.hom.right z).bind
      (FinPtd.toKeep (late w))).map (Fin.natAdd A.base.obj.right.card) := fun h ↦
    congrArg (fun o : Option _ ↦ o.elim _ _) (FinPtd.toKeep_of_not (notLate a) h)
  have hnot : ∀ {z}, ¬ notLate a z → ∀ y, a.hom.toHom.hom.right z = some y → late w y := by
    intro z h y hy
    by_contra hl
    refine h ⟨fun h2 ↦ ?_, fun y' hy' ↦ ?_⟩
    · have h' : (2 : Fin 3) ≤ 1 := h2.ge.trans ((a.hom.label_le z y hy).trans_eq (hmid y hl))
      exact absurd h' (by decide)
    · rwa [Option.some.inj (hy'.symm.trans hy)]
  let u : a.left.obj ⟶ addLastObj w c₀ := ⟨ObjectProperty.homMk
    { left := 𝟙 _
      right := v
      w := by
        refine ((congrArg (· ≫ _) (σ.map_id _)).trans (Category.id_comp _)).trans
          (funext fun i ↦ ?_)
        change ((a.left.obj.base.obj.hom i).bind (FinPtd.toKeep (notLate a))).map _ =
          (a.left.obj.base.obj.hom i).bind v
        cases hz : a.left.obj.base.obj.hom i with
        | none => rfl
        | some z =>
          exact (congrArg (Option.map _) (FinPtd.toKeep_of_mem _ (him i z hz))).trans
            (hv₁ (him i z hz)).symm },
    fun z z' hz ↦ by
      change v z = some z' at hz
      by_cases h : notLate a z
      · obtain rfl := Option.some.inj ((hv₁ h).symm.trans hz)
        refine le_of_le_of_eq ?_ (addLastObj_label_castAdd w c₀ _).symm
        exact (congrArg (fun p : {z // notLate a z} ↦ a.left.obj.label p.1)
          ((FinPtd.keepEquiv (notLate a)).symm_apply_apply ⟨z, h⟩)).ge
      · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 ((hv₂ h).symm.trans hz)
        exact (Fin.le_last _).trans_eq (addLastObj_label_natAdd w c₀ k).symm⟩
  have hu : u ≫ addLastHom w hw c₀ = a.hom := by
    refine hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
      (funext fun z ↦ ?_)))
    change (v z).bind _ = a.hom.toHom.hom.right z
    by_cases h : notLate a z
    · rw [hv₁ h]
      refine (addLastHom_castAdd w hw _).trans ?_
      refine (congrArg (fun p : {z // notLate a z} ↦
        ((a.hom.toHom.hom.right p.1).bind (FinPtd.toKeep (middle w))).map
          (FinPtd.keptPoint (middle w)))
        ((FinPtd.keepEquiv (notLate a)).symm_apply_apply ⟨z, h⟩)).trans ?_
      cases hy : a.hom.toHom.hom.right z with
      | none => rfl
      | some y =>
        refine (congrArg (Option.map _) (FinPtd.toKeep_of_mem _ (hmid y (h.2 y hy)))).trans ?_
        exact congrArg (fun p : {y // middle w y} ↦ some p.1)
          ((FinPtd.keepEquiv (middle w)).symm_apply_apply ⟨y, _⟩)
    · rw [hv₂ h]
      cases hy : a.hom.toHom.hom.right z with
      | none => rfl
      | some y =>
        refine (congrArg (fun o : Option _ ↦ (o.map _).bind _)
          (FinPtd.toKeep_of_mem _ (hnot h y hy))).trans ((addLastHom_natAdd w hw _).trans ?_)
        exact congrArg (fun p : {y // late w y} ↦ some p.1)
          ((FinPtd.keepEquiv (late w)).symm_apply_apply ⟨y, _⟩)
  let η : a ⟶ (addLast w hw).obj c₀ := CostructuredArrow.homMk (ObjectProperty.homMk u) hu
  refine ⟨_, η, ⟨c₀, rfl⟩, ?_⟩
  rintro _ ⟨c', rfl⟩ h
  let r : A.base.obj.right ⟶ c'.left.obj.base.obj.right := fun p ↦
    (h.left.hom.toHom.hom.right (FinPtd.keptPoint (notLate a) p)).bind (retractLast w c')
  have hr : ∀ p, (r p).map (Fin.castAdd (lastCount w)) =
      h.left.hom.toHom.hom.right (FinPtd.keptPoint (notLate a) p) := fun p ↦
    map_castAdd_bind_retractLast hw h ((FinPtd.keepEquiv (notLate a)).symm p).2.2
  let k₀ : c₀ ⟶ c' := CostructuredArrow.homMk (ObjectProperty.homMk ⟨ObjectProperty.homMk
    { left := h.left.hom.toHom.hom.left
      right := r
      w := by
        funext i
        have e : (σ.map h.left.hom.toHom.hom.left i).bind (addLastObj w c').base.obj.hom =
            (a.left.obj.base.obj.hom i).bind h.left.hom.toHom.hom.right :=
          congrFun h.left.hom.toHom.hom.w i
        refine Option.map_injective (Fin.castAdd_injective _ (lastCount w)) ?_
        refine (Option.map_bind ..).trans (e.trans ?_)
        change _ = (((a.left.obj.base.obj.hom i).bind (FinPtd.toKeep (notLate a))).bind r).map _
        refine Eq.trans ?_ (Option.map_bind ..).symm
        refine Eq.trans ?_ (Option.bind_assoc ..).symm
        cases hz : a.left.obj.base.obj.hom i with
        | none => rfl
        | some z =>
          refine Eq.symm ((congrArg (Option.bind · _)
            (FinPtd.toKeep_of_mem (notLate a) (him i z hz))).trans ((hr _).trans ?_))
          exact congrArg (fun p : {z // notLate a z} ↦ h.left.hom.toHom.hom.right p.1)
            ((FinPtd.keepEquiv (notLate a)).symm_apply_apply ⟨z, him i z hz⟩) },
    fun p p' hp ↦ label_le_of_bind_retractLast hw h hp⟩)
    (hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
      (funext fun p ↦ bind_retractLast_bind hw h _))))
  have hk₀ : η ≫ (addLast w hw).map k₀ = h := by
    refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (hom_ext
      (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun z ↦ ?_)))))
    change (v z).bind (addLastMap w k₀).toHom.hom.right = h.left.hom.toHom.hom.right z
    by_cases hz : notLate a z
    · rw [hv₁ hz]
      refine (addLastMap_castAdd w k₀ _).trans ((hr _).trans ?_)
      exact congrArg (fun p : {z // notLate a z} ↦ h.left.hom.toHom.hom.right p.1)
        ((FinPtd.keepEquiv (notLate a)).symm_apply_apply ⟨z, hz⟩)
    · rw [hv₂ hz]
      cases hh : h.left.hom.toHom.hom.right z with
      | none =>
        have : a.hom.toHom.hom.right z = none := by
          rw [← CostructuredArrow.w h]
          change (h.left.hom.toHom.hom.right z).bind _ = none
          rw [hh]
          rfl
        rw [this]
        rfl
      | some z' =>
        rcases app_addLast_cases hw h hh with ⟨p, rfl, hp⟩ | ⟨k, rfl, hk⟩
        · refine absurd ⟨fun h2 ↦ ?_, fun y hy hl ↦ ?_⟩ hz
          · have h' : (2 : Fin 3) ≤ c'.left.obj.label p :=
              h2.ge.trans ((h.left.hom.label_le z _ hh).trans_eq (addLastObj_label_castAdd w c' p))
            exact c'.left.property.2 p (le_antisymm (Fin.le_last _) h')
          · have h' : (1 : Fin 3) = 2 := (hp y hy).symm.trans hl
            exact absurd h' (by decide)
        · rw [hk]
          refine (congrArg (fun o : Option _ ↦ (o.map _).bind _)
            ((FinPtd.toKeep_eq_some (late w)).2 rfl)).trans ?_
          exact addLastMap_natAdd w k₀ k
  refine ⟨(addLast w hw).map k₀, hk₀, fun k hk ↦ ?_⟩
  obtain ⟨k₁, rfl⟩ := (addLast w hw).map_surjective k
  refine congrArg _ (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (hom_ext
    (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun p ↦ ?_))))))
  refine Option.map_injective (Fin.castAdd_injective _ (lastCount w)) ?_
  refine Eq.trans ?_ (hr p).symm
  refine Eq.trans ?_ (congrFun (congrArg (fun φ : a ⟶ (addLast w hw).obj c' ↦
    φ.left.hom.toHom.hom.right) hk) _)
  change _ = (v _).bind (addLastMap w k₁).toHom.hom.right
  have hv : v (FinPtd.keptPoint (notLate a) p) = some (Fin.castAdd (lastCount w) p) :=
    congrArg (fun o : Option _ ↦ o.elim _ _) ((FinPtd.toKeep_eq_some (notLate a)).2 rfl)
  rw [hv]
  exact (addLastMap_castAdd w k₁ p).symm

end InfinityCat.LabelledSemiInert
