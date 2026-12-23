import Canon.InfinityCat.SemiInert
import Canon.Lemmas.InfinityCat.LevelPushExtension
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.Data.Finite.Sum
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Semi-inert maps over a chain of pointed finite sets are pushed by pushouts

A pointed map is semi-inert when every point other than the base point has at most one preimage
in each fibre over it, and null when it sends everything to the base point.  For a chain `σ` of
pointed finite sets the semi-inert maps out of its members form a category graded by the
positions in the chain.  A semi-inert map is pushed to the next position by a pushout, which is
again semi-inert; the pushout of a null map collapses onto a null map.

By `InfinityCat.LevelPush.innerAnodyneExtensions_given` the maps defined on the semi-inert maps
over an inner horn, and on all null maps, extend against inner fibrations.  This replaces, for
the commutative operad, the coherence used by Lurie, Higher Algebra, Theorem 3.3.3.9.

## Main results

* `InfinityCat.SemiInertOver.levelPush`
* `InfinityCat.SemiInertOver.innerAnodyneExtensions_horn_union_null`
* `InfinityCat.SemiInertOver.innerAnodyneExtensions_horn`
-/

universe w v u

open CategoryTheory Simplicial SSet

namespace InfinityCat

namespace FinPtd

variable {m n : FinPtd.{w}}

section Pushout

variable {X Y x : FinPtd.{w}} (f : X ⟶ Y) (α : X ⟶ x)

/-- A point of `Y` comes from a point which `α` sends to the base point. -/
def IsKilled (y : Fin Y.card) : Prop :=
  ∃ i, α i = none ∧ f i = some y

/-- The points of the pushout: the points of `Y` which are not killed, and the points of `x`
outside the image. -/
abbrev PushoutPoint : Type :=
  {y : Fin Y.card // ¬ IsKilled f α y} ⊕ {z : Fin x.card // ∀ i, α i ≠ some z}

/-- The pushout. -/
noncomputable def pushoutObj : FinPtd.{w} :=
  FinPtd.of (Nat.card (PushoutPoint f α))

/-- The numbering of the points of the pushout. -/
noncomputable def pushoutEquiv : PushoutPoint f α ≃ Fin (pushoutObj.{w} f α).card :=
  Finite.equivFin _

/-- The map from `Y`. -/
noncomputable def pushoutInl : Y ⟶ pushoutObj f α := fun y ↦
  haveI := Classical.dec (IsKilled f α y)
  if h : IsKilled f α y then none else some (pushoutEquiv f α (.inl ⟨y, h⟩))

/-- The map from `x`. -/
noncomputable def pushoutInr : x ⟶ pushoutObj f α := fun z ↦
  haveI := Classical.dec (∀ i, α i ≠ some z)
  if h : ∀ i, α i ≠ some z then some (pushoutEquiv f α (.inr ⟨z, h⟩))
  else (f (Classical.choose (not_forall_not.1 h))).bind (pushoutInl f α)

/-- The map out of the pushout given by compatible maps. -/
noncomputable def pushoutDesc {z : FinPtd.{w}} (φ : Y ⟶ z) (h : x ⟶ z) : pushoutObj f α ⟶ z :=
  fun p ↦ Sum.elim (fun y ↦ φ y.1) (fun a ↦ h a.1) ((pushoutEquiv f α).symm p)

/-- The map from `Y` is semi-inert. -/
theorem isSemiInert_pushoutInl : IsSemiInert (pushoutInl f α) := by
  intro y y' hyy' hy
  by_cases h₁ : IsKilled f α y
  · simp [pushoutInl, h₁] at hy
  by_cases h₂ : IsKilled f α y'
  · simp [pushoutInl, h₁, h₂] at hyy'
  simp only [pushoutInl, dif_neg h₁, dif_neg h₂] at hyy'
  exact congrArg Subtype.val
    (Sum.inl_injective ((pushoutEquiv f α).injective (Option.some.inj hyy')))

variable {α} (hα : IsSemiInert α)
include hα

/-- On a point of the image the map from `x` is the map from `Y`. -/
theorem pushoutInr_of_eq {i : Fin X.card} {z : Fin x.card} (h : α i = some z) :
    pushoutInr f α z = (f i).bind (pushoutInl f α) := by
  have h' : ¬ ∀ i, α i ≠ some z := fun h' ↦ h' i h
  have e : Classical.choose (not_forall_not.1 h') = i :=
    hα _ _ ((Classical.choose_spec (not_forall_not.1 h')).trans h.symm)
      (by simp [Classical.choose_spec (not_forall_not.1 h')])
  simp only [pushoutInr, dif_neg h', e]

/-- The square commutes. -/
theorem pushout_comm : α ≫ pushoutInr f α = f ≫ pushoutInl f α := by
  funext i
  change (α i).bind (pushoutInr f α) = (f i).bind (pushoutInl f α)
  cases h : α i with
  | none =>
    cases h' : f i with
    | none => rfl
    | some y => simp [pushoutInl, show IsKilled f α y from ⟨i, h, h'⟩]
  | some z => exact pushoutInr_of_eq f hα h

omit hα in
/-- The map out of the pushout restricts to the map on `Y`. -/
theorem pushoutInl_desc {z : FinPtd.{w}} {φ : Y ⟶ z} {h : x ⟶ z} (e : α ≫ h = f ≫ φ) :
    pushoutInl f α ≫ pushoutDesc f α φ h = φ := by
  funext y
  change (pushoutInl f α y).bind (pushoutDesc f α φ h) = φ y
  by_cases hy : IsKilled f α y
  · obtain ⟨i, hi, hfi⟩ := hy
    have := congrFun e i
    change (α i).bind h = (f i).bind φ at this
    rw [hi, hfi] at this
    simp only [pushoutInl, dif_pos (show IsKilled f α y from ⟨i, hi, hfi⟩), Option.bind_none]
    exact this
  · simp [pushoutInl, dif_neg hy, pushoutDesc]

/-- The map out of the pushout restricts to the map on `x`. -/
theorem pushoutInr_desc {z : FinPtd.{w}} {φ : Y ⟶ z} {h : x ⟶ z} (e : α ≫ h = f ≫ φ) :
    pushoutInr f α ≫ pushoutDesc f α φ h = h := by
  funext a
  change (pushoutInr f α a).bind (pushoutDesc f α φ h) = h a
  by_cases ha : ∀ i, α i ≠ some a
  · simp [pushoutInr, dif_pos ha, pushoutDesc]
  · obtain ⟨i, hi⟩ := not_forall_not.1 ha
    rw [pushoutInr_of_eq f hα hi, Option.bind_assoc]
    have h₁ := congrFun e i
    change (α i).bind h = (f i).bind φ at h₁
    rw [hi] at h₁
    refine (congrArg ((f i).bind ·) ?_).trans h₁.symm
    exact pushoutInl_desc f e

omit hα in
/-- Maps out of the pushout are determined by the two restrictions. -/
theorem pushout_hom_ext {z : FinPtd.{w}} {t t' : pushoutObj f α ⟶ z}
    (h₁ : pushoutInl f α ≫ t = pushoutInl f α ≫ t')
    (h₂ : pushoutInr f α ≫ t = pushoutInr f α ≫ t') : t = t' := by
  funext p
  obtain ⟨(⟨y, hy⟩ | ⟨a, ha⟩), rfl⟩ := (pushoutEquiv f α).surjective p
  · have := congrFun h₁ y
    change (pushoutInl f α y).bind t = (pushoutInl f α y).bind t' at this
    simpa [pushoutInl, hy] using this
  · have := congrFun h₂ a
    change (pushoutInr f α a).bind t = (pushoutInr f α a).bind t' at this
    simpa [pushoutInr, dif_pos ha] using this

end Pushout

end FinPtd

/-- The semi-inert maps out of the members of a chain of pointed finite sets. -/
abbrev SemiInertOver {n : ℕ} (σ : ComposableArrows FinPtd.{w} n) : Type w :=
  ObjectProperty.FullSubcategory
    fun A : Comma σ (𝟭 FinPtd.{w}) ↦ FinPtd.IsSemiInert A.hom

namespace SemiInertOver

variable {n : ℕ} {σ : ComposableArrows FinPtd.{w} n}

/-- The position in the chain. -/
abbrev lev (a : SemiInertOver σ) : Fin (n + 1) :=
  a.obj.left

/-- The map is null. -/
def IsNull (a : SemiInertOver σ) : Prop :=
  FinPtd.IsNull a.obj.hom

/-- The null map with the target of `a` at the next position. -/
def nullPush (a : SemiInertOver σ) (j : Fin n) : SemiInertOver σ :=
  ⟨{ left := j.succ, right := a.obj.right, hom := fun _ ↦ none },
    FinPtd.IsNull.isSemiInert fun _ ↦ rfl⟩

section

variable {j : Fin n} (a : SemiInertOver σ) (ha : lev a = j.castSucc)
include ha

/-- The step of the chain out of the position of `a`. -/
def step : σ.obj a.obj.left ⟶ σ.obj j.succ :=
  σ.map (homOfLE (ha.le.trans j.castSucc_le_succ))

/-- The pushout along the step. -/
noncomputable def push : SemiInertOver σ :=
  ⟨{ left := j.succ
     right := FinPtd.pushoutObj (step a ha) a.obj.hom
     hom := FinPtd.pushoutInl _ _ }, FinPtd.isSemiInert_pushoutInl _ _⟩

/-- The map to the pushout. -/
noncomputable def unit : a ⟶ push a ha :=
  ObjectProperty.homMk
    { left := homOfLE (ha.le.trans j.castSucc_le_succ)
      right := FinPtd.pushoutInr _ _
      w := (FinPtd.pushout_comm (step a ha) a.property).symm }

/-- The collapse of the pushout of a null map. -/
noncomputable def collapse (hN : IsNull a) : push a ha ⟶ nullPush a j :=
  ObjectProperty.homMk
    { left := 𝟙 _
      right := FinPtd.pushoutDesc (step a ha) a.obj.hom (fun _ ↦ none) (𝟙 a.obj.right)
      w := by
        refine ((congrArg (· ≫ (nullPush a j).obj.hom) (σ.map_id j.succ)).trans
          (Category.id_comp _)).trans (FinPtd.pushoutInl_desc _ ?_).symm
        funext i
        change (a.obj.hom i).bind _ = (step a ha i).bind fun _ ↦ none
        rw [hN i]
        cases step a ha i <;> rfl }

/-- An arrow out of the position of `a` to a higher one, as a cocone on the pushout square. -/
theorem comm_of_hom {c : SemiInertOver σ} (g : a ⟶ c) (hc : j.succ ≤ lev c) :
    a.obj.hom ≫ g.hom.right = step a ha ≫ (σ.map (homOfLE hc) ≫ c.obj.hom) := by
  rw [← Category.assoc, step, ← σ.map_comp]
  exact g.hom.w.symm

end

/-- Pushouts push semi-inert maps over a chain from each position to the next. -/
noncomputable def levelPush (σ : ComposableArrows FinPtd.{w} n) (j : Fin n) :
    LevelPush (lev (σ := σ)) j IsNull where
  lev_mono f := leOfHom f.hom.left
  push := push
  unit := unit
  lev_push _ _ := rfl
  existsUnique_desc a ha c g hc := by
    have e := comm_of_hom a ha g hc
    refine ⟨ObjectProperty.homMk
      { left := homOfLE hc
        right := FinPtd.pushoutDesc (step a ha) a.obj.hom
          (σ.map (homOfLE hc) ≫ c.obj.hom) g.hom.right
        w := (FinPtd.pushoutInl_desc _ e).symm }, ?_, fun t ht ↦ ?_⟩
    · exact ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
        (FinPtd.pushoutInr_desc _ a.property e))
    · refine ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
        (FinPtd.pushout_hom_ext _ ?_ ?_))
      · refine Eq.trans ?_ (FinPtd.pushoutInl_desc _ e).symm
        exact t.hom.w.symm.trans (congrArg (σ.map · ≫ c.obj.hom) (Subsingleton.elim _ _))
      · exact (congrArg (fun k : a ⟶ c ↦ k.hom.right) ht).trans
          (FinPtd.pushoutInr_desc _ a.property e).symm
  nullPush a _ _ _ := nullPush a j
  collapse a ha hN _ := collapse a ha hN
  lev_nullPush _ _ _ _ := rfl
  null_nullPush _ _ _ _ := fun _ ↦ rfl
  existsUnique_descNull a ha hN hP c t hNc := by
    let s : a.obj.right ⟶ c.obj.right :=
      FinPtd.pushoutInr (step a ha) a.obj.hom ≫ t.hom.right
    have e₀ : a.obj.hom ≫ (𝟙 a.obj.right) = step a ha ≫ fun _ ↦ none := by
      funext i
      change (a.obj.hom i).bind _ = (step a ha i).bind fun _ ↦ none
      rw [hN i]
      cases step a ha i <;> rfl
    have hnull : ∀ {X : FinPtd.{w}} (p : X ⟶ σ.obj (lev c)),
        p ≫ c.obj.hom = fun _ ↦ none := fun p ↦ by
      funext i
      change (p i).bind c.obj.hom = none
      cases p i with
      | none => rfl
      | some y => exact hNc y
    refine ⟨ObjectProperty.homMk
      { left := t.hom.left
        right := s
        w := (hnull _).trans (funext fun _ ↦ rfl) }, ?_, fun s' hs' ↦ ?_⟩
    · refine ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
        (FinPtd.pushout_hom_ext _ ?_ ?_))
      · change FinPtd.pushoutInl (step a ha) a.obj.hom ≫ FinPtd.pushoutDesc (step a ha) a.obj.hom (fun _ ↦ none)
            (𝟙 a.obj.right) ≫ s = _
        refine ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ s) (FinPtd.pushoutInl_desc _ e₀))).trans ?_
        refine Eq.trans ?_ ((hnull _).symm.trans t.hom.w)
        exact funext fun _ ↦ rfl
      · change FinPtd.pushoutInr (step a ha) a.obj.hom ≫ FinPtd.pushoutDesc (step a ha) a.obj.hom (fun _ ↦ none)
            (𝟙 a.obj.right) ≫ s = _
        exact ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ s) (FinPtd.pushoutInr_desc _ a.property e₀))).trans (Category.id_comp s)
    · refine ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) ?_)
      refine Eq.trans ?_ (congrArg (fun k : push a ha ⟶ c ↦
        FinPtd.pushoutInr (step a ha) a.obj.hom ≫ k.hom.right) hs')
      change _ = FinPtd.pushoutInr (step a ha) a.obj.hom ≫ FinPtd.pushoutDesc (step a ha) a.obj.hom (fun _ ↦ none)
            (𝟙 a.obj.right) ≫ s'.hom.right
      exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s'.hom.right)
        (FinPtd.pushoutInr_desc _ a.property e₀))).trans (Category.id_comp _)).symm

end SemiInertOver

/-- Pushes with no null objects. -/
def LevelPush.forgetNull {E : Type u} [Category.{v} E] {n : ℕ} {lev : E → Fin (n + 1)}
    {j : Fin n} {N : E → Prop} (L : LevelPush lev j N) :
    LevelPush lev j (fun _ : E ↦ False) where
  lev_mono := L.lev_mono
  push := L.push
  unit := L.unit
  lev_push := L.lev_push
  existsUnique_desc := L.existsUnique_desc
  nullPush _ _ h := h.elim
  collapse _ _ h := h.elim
  lev_nullPush _ _ h := h.elim
  null_nullPush _ _ h := h.elim
  existsUnique_descNull _ _ h := h.elim

namespace SemiInertOver

variable {n : ℕ} (σ : ComposableArrows FinPtd.{w} n) {j : Fin n} (hj : j.succ ≠ Fin.last n)
include hj

/-- The semi-inert maps over an inner horn, with all null maps, include into all semi-inert maps
over the chain by an inner anodyne extension. -/
theorem innerAnodyneExtensions_horn_union_null :
    innerAnodyneExtensions (LevelPush.given (lev (σ := σ)) j IsNull).ι :=
  (levelPush σ j).innerAnodyneExtensions_given hj

/-- The semi-inert maps over an inner horn include into all semi-inert maps over the chain by an
inner anodyne extension. -/
theorem innerAnodyneExtensions_horn :
    innerAnodyneExtensions (LevelPush.given (lev (σ := σ)) j fun _ ↦ False).ι :=
  (levelPush σ j).forgetNull.innerAnodyneExtensions_given hj

end SemiInertOver

end InfinityCat
