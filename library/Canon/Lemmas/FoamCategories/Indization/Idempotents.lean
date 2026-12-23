import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Filtered

/-!
# Idempotents split when sequential colimits exist

In a category with filtered colimits an idempotent `p` on `X` splits through the colimit of the
sequence `X ⟶ X ⟶ ⋯` of copies of `p`.

## Main results

* `FoamCat.Indization.isIdempotentComplete_of_hasFilteredColimits`.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits

namespace FoamCat.Indization

/-- A category with filtered colimits is idempotent complete. -/
theorem isIdempotentComplete_of_hasFilteredColimits (C : Type u) [Category.{v} C]
    [HasFilteredColimitsOfSize.{0, 0} C] : IsIdempotentComplete C := by
  refine ⟨fun X p hp => ?_⟩
  let F : ℕ ⥤ C := Functor.ofSequence (X := fun _ => X) fun _ => p
  have hstep : ∀ n, F.map (homOfLE (Nat.le_add_right n 1)) = p :=
    Functor.ofSequence_map_homOfLE_succ (X := fun _ => X) fun _ => p
  let inj (n : ℕ) : X ⟶ colimit F := colimit.ι F n
  have w : ∀ n, inj n = p ≫ inj (n + 1) := fun n => by
    refine (colimit.w F (homOfLE (Nat.le_add_right n 1))).symm.trans ?_
    exact congrArg (· ≫ inj (n + 1)) (hstep n)
  have absorb : ∀ n, p ≫ inj n = inj n := fun n => by
    rw [w n, ← Category.assoc, hp]
  have const : ∀ n, inj n = inj 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, w n, absorb]
  let t : Cocone F :=
    { pt := X
      ι := NatTrans.ofSequence (fun _ => p) fun n =>
        (congrArg (· ≫ p) (hstep n)).trans (hp.trans (Category.comp_id p).symm) }
  refine ⟨colimit F, colimit.desc F t, colimit.ι F 0,
    colimit.hom_ext fun n => ?_, colimit.ι_desc t 0⟩
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ colimit.ι F 0) (colimit.ι_desc t n))).trans ?_
  exact ((absorb 0).trans (const n).symm).trans (Category.comp_id _).symm

end FoamCat.Indization
