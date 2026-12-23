import Canon.Lemmas.InfinityCat.CommutativeModules.Admissible
import Canon.Lemmas.InfinityCat.CommutativeModules.SimplexMaps

/-!
# Reindexed labelled maps, pushed and relabelled

Reindexing labelled maps along a strictly monotone map of positions is fully faithful, with
image the maps whose position and labels lie in that of the positions.  Over a chain of two steps
the pushout makes the maps at the positions `1` and later reflective, and raising the label `1` to
`2` makes those without the label `1` reflective among the maps at the position `0`.

## Main results

* `InfinityCat.LabelledSemiInert.exists_reindex_obj_eq`
* `InfinityCat.LabelledSemiInert.existsUnique_pushLabelled`
* `InfinityCat.LabelledSemiInert.existsUnique_raiseLabel`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.LabelledSemiInert

section Reindex

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {n m : ℕ} (σ : ComposableArrows FinPtd.{u} n)
  (τ : Fin (m + 1) →o Fin (n + 1))

/-- Reindexing is faithful. -/
instance reindex_faithful : (reindex σ τ).Faithful where
  map_injective h := hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (congrArg (fun f ↦ f.toHom.hom.right) h)))

variable {τ} (hτ : Function.Injective τ)
include hτ

/-- An injective reindexing is full. -/
theorem full_reindex : (reindex σ τ).Full := by
  have hle : ∀ {i j}, τ i ≤ τ j → i ≤ j :=
    (τ.monotone.strictMono_of_injective hτ).le_iff_le.1
  exact ⟨fun {a b} f ↦ ⟨⟨ObjectProperty.homMk
    { left := homOfLE (hle (leOfHom f.toHom.hom.left))
      right := f.toHom.hom.right
      w := f.toHom.hom.w }, fun z z' h ↦ hle (f.label_le z z' h)⟩,
    hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) rfl))⟩⟩

/-- An injective reindexing is injective on objects. -/
theorem reindex_obj_injective : Function.Injective (reindex σ τ).obj := by
  rintro ⟨⟨⟨i, T, α⟩, hα⟩, l, h₁, h₂⟩ ⟨⟨⟨i', T', α'⟩, hα'⟩, l', h₁', h₂'⟩ h
  obtain rfl : i = i' := hτ (congrArg (fun a ↦ SemiInertOver.lev a.base) h)
  obtain rfl : T = T' := congrArg (fun a ↦ a.base.obj.right) h
  obtain rfl : α = α' := eq_of_heq (congr_arg_heq (fun a ↦ a.base.obj.hom) h)
  obtain rfl : l = l' := funext fun z ↦
    hτ (congrFun (eq_of_heq (congr_arg_heq (fun a ↦ a.label) h)) z)
  rfl

/-- The labelled maps with position and labels among those of the reindexing come from it. -/
theorem exists_reindex_obj_eq (a : LabelledSemiInert σ)
    (hlev : ∃ i, τ i = SemiInertOver.lev a.base) (hlabel : ∀ z, ∃ i, τ i = a.label z) :
    ∃ a', (reindex σ τ).obj a' = a := by
  obtain ⟨⟨⟨l₀, T, α⟩, hα⟩, l, h₁, h₂⟩ := a
  obtain ⟨i, rfl : τ i = l₀⟩ := hlev
  choose l' hl using hlabel
  have hl' : (fun z ↦ τ (l' z)) = l := funext hl
  refine ⟨⟨⟨{ left := i, right := T, hom := α }, hα⟩, l',
    fun z ↦ (τ.monotone.strictMono_of_injective hτ).le_iff_le.1 ((h₁ z).trans_eq (hl z).symm),
    fun j z hz ↦ hτ ((hl z).trans (h₂ j z hz))⟩, ?_⟩
  change LabelledSemiInert.mk _ _ _ _ = _
  congr 1

omit hτ

/-- Reindexing keeps being inert with the labels kept. -/
theorem IsInertHom.reindex {a b : LabelledSemiInert (τ.monotone.functor ⋙ σ)} {f : a ⟶ b}
    (hf : IsInertHom f) : IsInertHom ((LabelledSemiInert.reindex σ τ).map f) :=
  ⟨hf.isInert, fun z z' h ↦ congrArg τ (hf.label_eq z z' h),
    hf.lev_eq_or_isNull.imp (congrArg τ) id⟩

variable {σ} in
/-- The restriction of an admissible map along a reindexing is admissible. -/
theorem IsAdmissible.reindex {F : nerve (LabelledSemiInert σ) ⟶ C} (hF : IsAdmissible q F)
    (τ : Fin (m + 1) →o Fin (n + 1)) :
    IsAdmissible q (nerveMap (LabelledSemiInert.reindex σ τ) ≫ F) := by
  refine ⟨by rw [Category.assoc, hF.1]; rfl, fun a b g hg ↦ ?_⟩
  exact (congrArg (fun e ↦ IsCoCartesianEdge q (F.app _ e))
    (nerveMap_app_mk₁ (LabelledSemiInert.reindex σ τ) g)).mpr (hF.2 _ _ _ (hg.reindex σ))

/-- Constant labels and reindexing commute. -/
theorem ofSemiInert_comp_reindex (τ : Fin (m + 1) →o Fin (n + 1)) :
    ofSemiInert (τ.monotone.functor ⋙ σ) ⋙ LabelledSemiInert.reindex σ τ =
      SemiInertOver.reindex σ τ ⋙ ofSemiInert σ :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

end Reindex

variable {σ : ComposableArrows FinPtd.{u} 2} (a : LabelledSemiInert σ)

/-- A map at the position `0` is at the start of the first step. -/
theorem lev_eq_castSucc (ha : SemiInertOver.lev a.base = 0) :
    SemiInertOver.lev a.base = (0 : Fin 2).castSucc :=
  ha

open FinPtd in
/-- The pushout to the position `1`, with the label `1` on the points of the image and the labels
raised to at least `1` elsewhere. -/
noncomputable def pushLabelled (ha : SemiInertOver.lev a.base = 0) : LabelledSemiInert σ where
  base := SemiInertOver.push a.base (j := 0) (lev_eq_castSucc a ha)
  label p := Sum.elim (fun _ ↦ 1) (fun z ↦ max (a.label z.1) 1)
    ((pushoutEquiv (SemiInertOver.step a.base (j := 0) (lev_eq_castSucc a ha))
      a.base.obj.hom).symm p)
  lev_le_label p := by
    rcases (pushoutEquiv _ _).symm p with y | z
    · exact le_rfl
    · exact le_max_right _ _
  label_eq_of_mem_image i p h := by
    change pushoutInl _ _ i = some p at h
    by_cases hi : IsKilled (SemiInertOver.step a.base (j := 0) (lev_eq_castSucc a ha))
      a.base.obj.hom i
    · exact absurd (h.symm.trans (dif_pos hi)) (Option.some_ne_none p)
    · obtain rfl := Option.some.inj (h.symm.trans (dif_neg hi))
      exact congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)

open FinPtd in
/-- The arrow to the pushout. -/
noncomputable def toPushLabelled (ha : SemiInertOver.lev a.base = 0) : a ⟶ pushLabelled a ha :=
  ⟨SemiInertOver.unit a.base (lev_eq_castSucc a ha), fun z p h ↦ by
    change pushoutInr _ _ z = some p at h
    by_cases hz : ∀ i, a.base.obj.hom i ≠ some z
    · obtain rfl := Option.some.inj (h.symm.trans (dif_pos hz))
      change a.label z ≤ Sum.elim _ _ _
      refine le_of_le_of_eq ?_ (congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)).symm
      exact le_max_left _ _
    · obtain ⟨i, hi⟩ := not_forall_not.1 hz
      exact ((a.label_eq_of_mem_image i z hi).trans ha).trans_le (Fin.zero_le _)⟩

open FinPtd in
/-- The pushout is initial among the arrows to maps at the positions `1` and later. -/
theorem existsUnique_pushLabelled (ha : SemiInertOver.lev a.base = 0) {c : LabelledSemiInert σ}
    (hc : 1 ≤ SemiInertOver.lev c.base) (g : a ⟶ c) :
    ∃! k : pushLabelled a ha ⟶ c, toPushLabelled a ha ≫ k = g := by
  obtain ⟨k, hk, huniq⟩ := (SemiInertOver.levelPush σ 0).existsUnique_desc a.base
    (lev_eq_castSucc a ha) g.toHom hc
  refine ⟨⟨k, fun p z' hp ↦ ?_⟩, hom_ext hk, fun k' hk' ↦
    hom_ext (huniq k'.toHom (congrArg Hom.toHom hk'))⟩
  have hr := congrArg (fun φ : a.base ⟶ c.base ↦ φ.hom.right) hk
  change pushoutInr _ _ ≫ k.hom.right = g.toHom.hom.right at hr
  have hw := k.hom.w
  change σ.map k.hom.left ≫ c.base.obj.hom = pushoutInl _ _ ≫ k.hom.right at hw
  obtain ⟨(⟨y, hy⟩ | ⟨z, hz⟩), rfl⟩ := (pushoutEquiv
    (SemiInertOver.step a.base (j := 0) (lev_eq_castSucc a ha)) a.base.obj.hom).surjective p
  · refine (congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)).trans_le ?_
    have e := congrFun hw y
    change (σ.map k.hom.left y).bind _ = (pushoutInl _ _ y).bind k.hom.right at e
    replace e := e.trans (congrArg (Option.bind · k.hom.right) (dif_neg hy))
    obtain ⟨y', -, hy'⟩ := Option.bind_eq_some_iff.1 (e.trans hp)
    exact hc.trans (c.label_eq_of_mem_image y' z' hy').ge
  · refine (congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)).trans_le ?_
    have e := congrFun hr z
    change (pushoutInr _ _ z).bind k.hom.right = _ at e
    replace e := (congrArg (Option.bind · k.hom.right) (dif_pos hz)).symm.trans e
    exact max_le (g.label_le z z' (e.symm.trans hp)) (hc.trans (c.lev_le_label z'))

/-- The map with the label `1` raised to `2`. -/
def raiseLabel (ha : SemiInertOver.lev a.base = 0) : LabelledSemiInert σ where
  base := a.base
  label z := if a.label z = 1 then 2 else a.label z
  lev_le_label z := ha.trans_le (Fin.zero_le _)
  label_eq_of_mem_image i z h := by
    rw [a.label_eq_of_mem_image i z h, ha]
    rfl

/-- The arrow that raises the label `1`. -/
def toRaiseLabel (ha : SemiInertOver.lev a.base = 0) : a ⟶ raiseLabel a ha :=
  ⟨𝟙 a.base, fun z z' h ↦ by
    obtain rfl : z = z' := Option.some.inj h
    change a.label z ≤ if a.label z = 1 then 2 else a.label z
    split_ifs with h1
    · exact Fin.le_last _
    · exact le_rfl⟩

/-- The labels without `1` are reached initially by raising the label `1`. -/
theorem existsUnique_raiseLabel (ha : SemiInertOver.lev a.base = 0) {c : LabelledSemiInert σ}
    (hc : ∀ z, c.label z ≠ 1) (g : a ⟶ c) :
    ∃! k : raiseLabel a ha ⟶ c, toRaiseLabel a ha ≫ k = g := by
  refine ⟨⟨g.toHom, fun z z' h ↦ ?_⟩, hom_ext (Category.id_comp _), fun k hk ↦
    hom_ext ?_⟩
  swap
  · have e : (toRaiseLabel a ha ≫ k).toHom = g.toHom := congrArg (fun f ↦ f.toHom) hk
    exact (Category.id_comp k.toHom).symm.trans e
  have h₁ := g.label_le z z' h
  change (if a.label z = 1 then 2 else a.label z) ≤ c.label z'
  have h₂ := hc z'
  revert h₁ h₂
  generalize a.label z = x
  generalize c.label z' = y
  revert x y
  decide

end InfinityCat.LabelledSemiInert
