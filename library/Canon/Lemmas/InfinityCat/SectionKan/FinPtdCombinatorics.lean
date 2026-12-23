import Canon.InfinityCat.SemiInert
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.SectionKan.ActiveParts
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

/-!
# Active parts of pointed finite sets

Every pointed map factors as an inert map followed by an active one, universally among the
semi-inert maps out of the source.  So the objects over a pointed finite set, with semi-inert
maps as arrows, have the active ones as a reflective part, and the active ones over `{*, 1, …, n}`
are the families of `n` active ones over `{*, 1}`: the finite sets and injections, a category
with an initial object (Lurie, *Higher algebra*, 2.1.2 and 3.1.3).

## Main definitions and results

* `InfinityCat.FinPtd.factor`: the factorisation into an inert and an active map.
* `InfinityCat.FinPtd.isEquivalence_split`: active objects over `b` are families over `{*, 1}`.
* `InfinityCat.FinPtd.nonempty_isInitial_active_zero`: the empty set is initial over `{*, 1}`.
-/

universe w

open CategoryTheory

namespace InfinityCat.FinPtd

variable {a b c : FinPtd.{w}}

/-- The value of a composite. -/
theorem comp_apply (f : a ⟶ b) (g : b ⟶ c) (i : Fin a.card) : (f ≫ g) i = (f i).bind g :=
  rfl

/-- The semi-inert maps as a class of maps. -/
def semiInert : MorphismProperty FinPtd.{w} := fun _ _ f ↦ IsSemiInert f

instance : semiInert.{w}.IsMultiplicative where
  id_mem := isSemiInert_id
  comp_mem f g hf hg i i' h hne := by
    rw [comp_apply] at h hne
    rw [comp_apply] at h
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨y, hy, hgy⟩ := Option.bind_eq_some_iff.1 hz
    obtain ⟨y', hy', hgy'⟩ := Option.bind_eq_some_iff.1 (h.symm.trans hz)
    obtain rfl := hg y y' (hgy.trans hgy'.symm) (by simp [hgy])
    exact hf i i' (hy.trans hy'.symm) (by simp [hy])

/-- An inert map is semi-inert. -/
theorem IsInert.semiInert {f : a ⟶ b} (hf : IsInert f) : semiInert f := fun i i' h hne ↦ by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
  exact (hf j).unique hj (h.symm.trans hj)

/-- The active maps as a class of maps: no point but the base point goes to the base point. -/
def active : MorphismProperty FinPtd.{w} := fun _ _ f ↦ ∀ i, f i ≠ none

section Factor

variable (f : a ⟶ b)

/-- The points that do not go to the base point. -/
abbrev Support : Type := {i : Fin a.card // f i ≠ none}

/-- Their numbering. -/
noncomputable def supportEquiv : Support f ≃ Fin (Fintype.card (Support f)) :=
  Fintype.equivFin _

/-- The map which forgets the points that go to the base point. -/
noncomputable def toSupport : a ⟶ FinPtd.of (Fintype.card (Support f)) :=
  fun i ↦ if h : f i ≠ none then some (supportEquiv f ⟨i, h⟩) else none

theorem toSupport_eq_some_iff {i : Fin a.card} {p : Fin (Fintype.card (Support f))} :
    toSupport f i = some p ↔ ((supportEquiv f).symm p).1 = i := by
  unfold toSupport
  split
  · next h =>
    rw [Option.some_inj, ← Equiv.eq_symm_apply, Subtype.ext_iff]
    exact eq_comm
  · next h => exact iff_of_false (by simp) fun e ↦ h (e ▸ ((supportEquiv f).symm p).2)

/-- The map which forgets the points that go to the base point is inert. -/
theorem isInert_toSupport : IsInert (toSupport f) := fun p ↦
  ⟨((supportEquiv f).symm p).1, (toSupport_eq_some_iff f).2 rfl,
    fun _ hi ↦ ((toSupport_eq_some_iff f).1 hi).symm⟩

/-- The universal factorisation into a map forgetting points and an active map. -/
noncomputable def factor : ActiveParts.Factor semiInert active f where
  mid := FinPtd.of (Fintype.card (Support f))
  toMid := toSupport f
  hom := fun p ↦ f ((supportEquiv f).symm p).1
  mem_toMid := (isInert_toSupport f).semiInert
  mem_hom := fun p ↦ ((supportEquiv f).symm p).2
  fac := funext fun i ↦ by
    rw [comp_apply]
    cases hi : toSupport f i with
    | none =>
      by_contra hne
      simp [toSupport, show f i ≠ none from Ne.symm hne] at hi
    | some p => exact congrArg f ((toSupport_eq_some_iff f).1 hi)
  existsUnique_lift := by
    intro c g h hg hh hgh
    refine ⟨fun p ↦ g ((supportEquiv f).symm p).1, ⟨fun p p' e hne ↦ ?_, funext fun i ↦ ?_,
      funext fun p ↦ congrFun hgh ((supportEquiv f).symm p).1⟩, fun k hk ↦ funext fun p ↦ ?_⟩
    · exact (supportEquiv f).symm.injective (Subtype.ext (hg _ _ e hne))
    · rw [comp_apply]
      cases hi : toSupport f i with
      | none =>
        cases hgi : g i with
        | none => rfl
        | some z =>
          have hne : f i ≠ none := by rw [← hgh, comp_apply, hgi]; exact hh z
          simp [toSupport, hne] at hi
      | some p => exact congrArg g ((toSupport_eq_some_iff f).1 hi)
    · refine Eq.trans ?_ (congrFun hk.2.1 ((supportEquiv f).symm p).1)
      rw [comp_apply, (toSupport_eq_some_iff f).2 rfl]
      rfl

end Factor

/-- An arrow of active objects sends no point to the base point. -/
theorem hom_ne_none {A A' : ActiveParts.Active semiInert active b} (g : A ⟶ A')
    (p : Fin A.obj.left.obj.card) : g.hom.left.hom p ≠ none := fun hn ↦ by
  have h : (g.hom.left.hom p).bind A'.obj.hom = A.obj.hom p :=
    congrFun (CostructuredArrow.w g.hom) p
  rw [hn] at h
  exact A.property p h.symm

/-- The splitting of the active objects over `b` into families over `{*, 1}`. -/
noncomputable abbrev split (b : FinPtd.{w}) :
    ActiveParts.Active semiInert active b ⥤
      (Fin b.card → ActiveParts.Active semiInert active (FinPtd.of.{w} 1)) :=
  ActiveParts.split (fun f ↦ factor f) fun j ↦ rho.{w} b.card j

section Parts

variable (A : ActiveParts.Active semiInert active b) (j : Fin b.card)

/-- The map to a part is inert. -/
theorem isInert_part : IsInert (ActiveParts.part (fun f ↦ factor f) (fun j ↦ rho.{w} b.card j) A j) :=
  isInert_toSupport _

/-- A point goes to the base point in the part at `j` unless its image is `j`. -/
theorem part_eq_none_iff {i : Fin A.obj.left.obj.card} :
    ActiveParts.part (fun f ↦ factor f) (fun j ↦ rho.{w} b.card j) A j i = none ↔
      A.obj.hom i ≠ some j := by
  change toSupport (A.obj.hom ≫ rho.{w} b.card j) i = none ↔ _
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 (A.property i)
  have hv : (A.obj.hom ≫ rho.{w} b.card j) i = if l = j then some (0 : Fin 1) else none :=
    congrArg (fun o ↦ Option.bind o (rho.{w} b.card j)) hl
  rw [hl]
  unfold toSupport
  split_ifs at hv with h
  · rw [dif_pos (hv ▸ Option.some_ne_none _)]
    exact iff_of_false (Option.some_ne_none _) fun hne ↦ hne (congrArg some h)
  · rw [dif_neg (fun hne ↦ hne hv)]
    exact iff_of_true rfl fun e ↦ h (Option.some.inj e)

/-- A point with image `j` has a value in the part at `j`. -/
theorem exists_part_eq {i : Fin A.obj.left.obj.card} (h : A.obj.hom i = some j) :
    ∃ p, ActiveParts.part (fun f ↦ factor f) (fun j ↦ rho.{w} b.card j) A j i = some p :=
  Option.ne_none_iff_exists'.1 fun hn ↦ (part_eq_none_iff A j).1 hn h

end Parts

instance faithful_split : (split b).Faithful :=
  ActiveParts.faithful_split _ _ fun A {a} g g' hh hp ↦ funext fun i ↦ by
    have hh' : (g i).bind A.obj.hom = (g' i).bind A.obj.hom := congrFun hh i
    cases hg : g i with
    | none =>
      cases hg' : g' i with
      | none => rfl
      | some z => rw [hg, hg'] at hh'; exact absurd hh'.symm (A.property z)
    | some z =>
      cases hg' : g' i with
      | none => rw [hg, hg'] at hh'; exact absurd hh' (A.property z)
      | some z' =>
        rw [hg, hg'] at hh'
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (A.property z)
        obtain ⟨p, hp'⟩ := exists_part_eq A j hj
        have h := congrFun (hp j) i
        rw [comp_apply, comp_apply, hg, hg'] at h
        exact congrArg some ((isInert_part A j).semiInert z z' h (by simp [hp']))

instance full_split : (split b).Full :=
  ActiveParts.full_split _ _ fun A A' k ↦ by
    let P := fun (B : ActiveParts.Active semiInert active b) j ↦
      ActiveParts.part (fun f ↦ factor f) (fun j ↦ rho.{w} b.card j) B j
    have key : ∀ i, ∃ z, A'.obj.hom z = A.obj.hom i ∧
        ∀ j, A.obj.hom i = some j → P A' j z = (P A j i).bind (k j).hom.left.hom := by
      intro i
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (A.property i)
      obtain ⟨p, hp⟩ := exists_part_eq A j hj
      have hk : (k j).hom.left.hom p ≠ none := hom_ne_none (k j) p
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hk
      obtain ⟨z, hz, -⟩ := isInert_part A' j q
      have hzj : A'.obj.hom z = some j := by
        by_contra hne
        have := (part_eq_none_iff A' j).2 hne
        rw [this] at hz
        cases hz
      refine ⟨z, hzj.trans hj.symm, fun j' hj' ↦ ?_⟩
      obtain rfl := Option.some.inj (hj.symm.trans hj')
      exact (show P A' j z = some q from hz).trans
        (hq.symm.trans (congrArg (fun o ↦ Option.bind o (k j).hom.left.hom)
          (show P A j i = some p from hp)).symm)
    choose g hg hgk using key
    refine ⟨fun i ↦ some (g i), fun i i' h _ ↦ ?_, funext hg, fun j ↦ funext fun i ↦ ?_⟩
    · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (A.property i)
      have hj' : A.obj.hom i' = some j := by
        rw [← hg i', ← Option.some.inj h, hg i, hj]
      obtain ⟨p, hp⟩ := exists_part_eq A j hj
      obtain ⟨p', hp'⟩ := exists_part_eq A j hj'
      have e := (hgk i j hj).symm.trans
        ((congrArg (P A' j) (Option.some.inj h)).trans (hgk i' j hj'))
      rw [show P A j i = some p from hp, show P A j i' = some p' from hp'] at e
      have hne : (k j).hom.left.hom p ≠ none := hom_ne_none (k j) p
      obtain rfl := (k j).hom.left.property p p' e hne
      exact (isInert_part A j).semiInert i i' (hp.trans hp'.symm) (by simp [hp])
    · by_cases hj : A.obj.hom i = some j
      · exact hgk i j hj
      · change P A' j (g i) = (P A j i).bind _
        rw [show P A j i = none from (part_eq_none_iff A j).2 hj]
        exact (part_eq_none_iff A' j).2 (hg i ▸ hj)

/-- Objects over `{*, 1}` with as many points are isomorphic. -/
theorem nonempty_iso_of_equiv {A A' : ActiveParts.Active semiInert active (FinPtd.of.{w} 1)}
    (e : Fin A.obj.left.obj.card ≃ Fin A'.obj.left.obj.card) : Nonempty (A ≅ A') := by
  have hw : ∀ {X Y : ActiveParts.Active semiInert active (FinPtd.of.{w} 1)}
      (g : Fin X.obj.left.obj.card → Fin Y.obj.left.obj.card),
      ((fun i ↦ some (g i) : X.obj.left.obj ⟶ Y.obj.left.obj) ≫ Y.obj.hom) = X.obj.hom := by
    intro X Y g
    funext i
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (X.property i)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (Y.property (g i))
    exact hy.trans ((congrArg some (Subsingleton.elim (α := Fin 1) y x)).trans hx.symm)
  exact ⟨{
    hom := ObjectProperty.homMk (ActiveParts.Below.homMk (fun i ↦ some (e i))
      (fun i i' h _ ↦ e.injective (Option.some.inj h)) (hw e))
    inv := ObjectProperty.homMk (ActiveParts.Below.homMk (fun i ↦ some (e.symm i))
      (fun i i' h _ ↦ e.symm.injective (Option.some.inj h)) (hw e.symm))
    hom_inv_id := ObjectProperty.hom_ext _ (ActiveParts.Below.hom_ext
      (funext fun i ↦ congrArg some (e.symm_apply_apply i)))
    inv_hom_id := ObjectProperty.hom_ext _ (ActiveParts.Below.hom_ext
      (funext fun i ↦ congrArg some (e.apply_symm_apply i))) }⟩

instance essSurj_split : (split b).EssSurj where
  mem_essImage F := by
    let n : Fin b.card → ℕ := fun j ↦ (F j).obj.left.obj.card
    let e := Fintype.equivFin (Σ j, Fin (n j))
    let A : ActiveParts.Active semiInert active b :=
      ⟨ActiveParts.Below.mk (a := FinPtd.of (Fintype.card (Σ j, Fin (n j))))
        (fun i ↦ some (e.symm i).1), fun i ↦ Option.some_ne_none _⟩
    have hmem : ∀ j (i : Fin (Fintype.card (Σ j, Fin (n j)))),
        (A.obj.hom ≫ rho.{w} b.card j) i ≠ none ↔ (e.symm i).1 = j := fun j i ↦ by
      change (if (e.symm i).1 = j then some (0 : Fin 1) else none) ≠ none ↔ _
      split_ifs with h <;> simp [h]
    have h : ∀ j, Nonempty ((split b).obj A j ≅ F j) := fun j ↦
      nonempty_iso_of_equiv ((supportEquiv (A.obj.hom ≫ rho.{w} b.card j)).symm.trans
        ((e.symm.subtypeEquiv (hmem j)).trans (Equiv.sigmaSubtype j)))
    exact ⟨A, ⟨Pi.isoMk fun j ↦ (h j).some⟩⟩

/-- The active objects over `b` are the families of active objects over `{*, 1}`. -/
theorem isEquivalence_split (b : FinPtd.{w}) : (split b).IsEquivalence where

/-- The empty set is initial over `{*, 1}`. -/
theorem nonempty_isInitial_active_zero :
    Nonempty (Limits.IsInitial (⟨ActiveParts.Below.mk (a := FinPtd.of.{w} 0) Fin.elim0,
      fun i ↦ i.elim0⟩ : ActiveParts.Active semiInert active (FinPtd.of.{w} 1))) :=
  ⟨Limits.IsInitial.ofUniqueHom
    (fun _ ↦ ObjectProperty.homMk (ActiveParts.Below.homMk Fin.elim0
      (fun i ↦ i.elim0) (funext fun i ↦ i.elim0)))
    fun _ _ ↦ ObjectProperty.hom_ext _ (ActiveParts.Below.hom_ext (funext fun i ↦ i.elim0))⟩

end InfinityCat.FinPtd
