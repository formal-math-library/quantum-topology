import Canon.Lemmas.InfinityCat.CommutativeModules.Admissible
import Canon.Lemmas.InfinityCat.CommutativeModules.Keep

/-!
# Forgetting points of labelled maps

Forgetting the points outside a class gives a labelled map, reached by an inert arrow that keeps
the labels.

## Main definitions

* `InfinityCat.LabelledSemiInert.keepLabelled`, `InfinityCat.LabelledSemiInert.toKeepLabelled`
-/

universe u

open CategoryTheory

namespace InfinityCat

/-- The point that a kept point comes from. -/
noncomputable abbrev FinPtd.keptPoint {n : FinPtd.{u}} (S : Fin n.card → Prop)
    (p : Fin (FinPtd.keepObj S).card) : Fin n.card :=
  ((FinPtd.keepEquiv S).symm p).1

namespace LabelledSemiInert

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} n} (a : LabelledSemiInert σ)
  (S : Fin a.base.obj.right.card → Prop)

/-- The labelled map on the kept points. -/
noncomputable def keepLabelled : LabelledSemiInert σ where
  base := ⟨{ left := a.base.obj.left, right := FinPtd.keepObj S,
             hom := a.base.obj.hom ≫ FinPtd.toKeep S },
    FinPtd.isSemiInert_comp_toKeep S a.base.property⟩
  label p := a.label (FinPtd.keptPoint S p)
  lev_le_label p := a.lev_le_label _
  label_eq_of_mem_image i p h := by
    obtain ⟨z, hz, hzp⟩ := Option.bind_eq_some_iff.1 h
    exact (congrArg a.label ((FinPtd.toKeep_eq_some S).1 hzp)).trans
      (a.label_eq_of_mem_image i z hz)

/-- Forgetting the other points. -/
noncomputable def toKeepLabelled : a ⟶ keepLabelled a S :=
  ⟨ObjectProperty.homMk
    { left := 𝟙 _
      right := FinPtd.toKeep S
      w := (congrArg (· ≫ _) (σ.map_id _)).trans (Category.id_comp _) },
    fun _ _ h ↦ (congrArg a.label ((FinPtd.toKeep_eq_some S).1 h)).ge⟩

/-- Forgetting is inert and keeps the labels. -/
theorem isInertHom_toKeepLabelled : IsInertHom (toKeepLabelled a S) :=
  ⟨FinPtd.isInert_toKeep S, fun _ _ h ↦ (congrArg a.label ((FinPtd.toKeep_eq_some S).1 h)).symm,
    Or.inl rfl⟩

/-- A null map stays null. -/
theorem isNull_keepLabelled (h : SemiInertOver.IsNull a.base) :
    SemiInertOver.IsNull (keepLabelled a S).base := fun i ↦ by
  change (a.base.obj.hom i).bind _ = none
  rw [h i]
  rfl

/-- A map that is not null stays so if the kept points contain its image. -/
theorem not_isNull_keepLabelled (h : ¬ SemiInertOver.IsNull a.base)
    (hS : ∀ i z, a.base.obj.hom i = some z → S z) :
    ¬ SemiInertOver.IsNull (keepLabelled a S).base := fun hn ↦ h fun i ↦ by
  cases hi : a.base.obj.hom i with
  | none => rfl
  | some z =>
    have e : (a.base.obj.hom i).bind (FinPtd.toKeep S) = none := hn i
    rw [hi] at e
    exact absurd ((FinPtd.toKeep_of_mem S (hS i z hi)).symm.trans e) (Option.some_ne_none _)

end LabelledSemiInert

end InfinityCat
