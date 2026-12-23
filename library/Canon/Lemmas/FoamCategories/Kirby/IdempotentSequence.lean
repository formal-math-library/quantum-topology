import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Retracts as colimits of sequences

A retract is the colimit of the sequence that repeats its idempotent, in every category to which
it is carried by a functor.

## Main results

* `FoamCat.exists_isColimit_idempotent_sequence`: the colimit.
-/

namespace FoamCat

open CategoryTheory CategoryTheory.Limits

variable {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {P X : C}

/-- A retract `P` of `X` is carried to the colimit of the sequence `X ⟶ X ⟶ ⋯` of its
idempotent. -/
theorem exists_isColimit_idempotent_sequence (e : X ⟶ X) (i : P ⟶ X) (p : X ⟶ P)
    (hip : i ≫ p = 𝟙 P) (hpi : p ≫ i = e) :
    ∃ c : Cocone (Functor.ofSequence (X := fun _ : ℕ => X) (fun _ => e) ⋙ G),
      Nonempty (IsColimit c) ∧ c.pt = G.obj P := by
  let F := Functor.ofSequence (X := fun _ : ℕ => X) fun _ => e
  have hmap : ∀ n : ℕ, F.map (homOfLE n.le_succ) = e := Functor.ofSequence_map_homOfLE_succ _
  have hep : e ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
  let c : Cocone (F ⋙ G) :=
    { pt := G.obj P
      ι := NatTrans.ofSequence (fun _ => G.map p) fun n => by
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
          Functor.const_obj_map]
        rw [hmap]
        erw [Category.comp_id, ← G.map_comp, hep] }
  have hw : ∀ (s : Cocone (F ⋙ G)) (n : ℕ), s.ι.app n = G.map e ≫ s.ι.app 0 := by
    intro s n
    have step : ∀ m : ℕ, G.map e ≫ s.ι.app (m + 1) = s.ι.app m := fun m => by
      rw [← hmap m]
      exact s.w (homOfLE m.le_succ)
    have hee : G.map e ≫ G.map e = G.map e := by
      rw [← G.map_comp]
      exact congrArg G.map (by rw [← hpi, Category.assoc, reassoc_of% hip])
    have key : ∀ m : ℕ, G.map e ≫ s.ι.app m = s.ι.app m := fun m => by
      conv_lhs => rw [← step m]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hee).trans (step m))
    induction n with
    | zero => exact (key 0).symm
    | succ n ih => rw [← ih, ← step n]; exact (key _).symm
  refine ⟨c, ⟨{
    desc := fun s => G.map i ≫ s.ι.app 0
    fac := fun s n => ?_
    uniq := fun s m hm => ?_ }⟩, rfl⟩
  · show G.map p ≫ G.map i ≫ s.ι.app 0 = s.ι.app n
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) ((G.map_comp p i).symm.trans (congrArg G.map hpi))).trans (hw s n).symm
  · show m = G.map i ≫ s.ι.app 0
    rw [← hm 0]
    show m = G.map i ≫ G.map p ≫ m
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact ((congrArg (· ≫ m) ((G.map_comp i p).symm.trans
      ((congrArg G.map hip).trans (G.map_id P)))).trans (Category.id_comp m)).symm

end FoamCat
