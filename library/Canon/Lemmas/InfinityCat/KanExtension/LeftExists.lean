import Canon.Lemmas.InfinityCat.KanExtension.LeftUnique
import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone

/-!
# Left Kan extensions from full subcategories exist

A map from the nerve of the full subcategory on a class `Y`, over a map to the base of an inner
fibration, extends to the nerve of the category if its diagrams at the objects outside `Y` have
colimit cones (Lurie, *Higher topos theory*, 4.3.2.13).

## Main results

* `InfinityCat.KanExtension.exists_leftKanExtension`
-/

universe u

open CategoryTheory Simplicial SSet Opposite InfinityCat.NerveCone

noncomputable section

namespace InfinityCat.KanExtension

variable {Q : Type u} [Category.{0} Q] {Y : ObjectProperty Q} {X S : SSet.{u}} {q : X ⟶ S}

/-- **Left Kan extensions from a full subcategory exist** if there are colimit cones. -/
theorem exists_leftKanExtension [InnerFibration q] {D : nerve Y.FullSubcategory ⟶ X}
    {v : nerve Q ⟶ S}
    (hD : D ≫ q = nerveMap Y.ι ≫ v)
    (hcone : ∀ b, ¬ Y b → ∃ F : nerve (Join (Below Y b) (Fin 1)) ⟶ X,
      nerveMap (Join.inclLeft _ _) ≫ F = nerveMap (CostructuredArrow.proj Y.ι b) ≫ D ∧
        F ≫ q = nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ v ∧ IsColimitOver q F) :
    ∃ G : nerve Q ⟶ X, nerveMap Y.ι ≫ G = D ∧ G ≫ q = v ∧
      ∀ b, ¬ Y b → IsColimitOver q (nerveMap (cone Y (ComposableArrows.mk₀ b)) ≫ G) := by
  obtain ⟨G, hG, hGq, hGc⟩ := exists_extension_single (Y := Y) (q := q)
    (chainsIn fun b : Qᵒᵖ ↦ Y b.unop) (fun x hx ↦ hx) (fun r x hx hxR ↦ absurd (hxR 0) hx)
    ((chainsInIso Y).hom ≫ D) v (by rw [Category.assoc, hD]; rfl) fun b hb ↦ by
      obtain ⟨F, hFl, hFq, hF⟩ := hcone b hb
      refine ⟨F, hFq, hF, fun d x hx ↦ ?_⟩
      obtain ⟨y, rfl⟩ := exists_comp_inclLeft_eq
        (x : ComposableArrows (Join (Below Y b) (Fin 1)) d.unop.len) fun i ↦ by
          rcases hxi : (x : ComposableArrows _ d.unop.len).obj i with c | j
          · exact ⟨c, rfl⟩
          · refine absurd ?_ hb
            obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
            have h := hx i
            change Y ((cone _ _).obj ((x : ComposableArrows _ d.unop.len).obj i)) at h
            rw [hxi] at h
            exact h
      exact (congrArg (fun φ ↦ φ.app d y) hFl).trans
        (congrArg (D.app d) (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl))
  refine ⟨G, ?_, hGq, hGc⟩
  rw [← cancel_epi (chainsInIso Y).hom, ← hG]
  rfl

end InfinityCat.KanExtension
