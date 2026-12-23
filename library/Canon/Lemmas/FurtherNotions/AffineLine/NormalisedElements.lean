import Canon.Lemmas.DerivedGeometry.AnimatedDG.MooreFilling

/-!
# Maps of simplicial abelian groups on normalised elements

A map of simplicial abelian groups that is bijective on vertices, and on the simplices all of whose
faces but the zeroth vanish, is bijective.

## Main results

* `FurtherNotions.bijective_of_normalised`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace FurtherNotions

variable {A B : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ B)

/-- The faces of an image. -/
theorem δ_app {n : ℕ} (i : Fin (n + 2)) (x : A _⦋n + 1⦌) :
    B.δ i (f.app (op ⦋n + 1⦌) x) = f.app (op ⦋n⦌) (A.δ i x) :=
  (NatTrans.naturality_apply f (SimplexCategory.δ i).op x).symm

/-- **A map of simplicial abelian groups is bijective if it is on normalised elements.** -/
theorem bijective_of_normalised (h₀ : Function.Bijective (f.app (op ⦋0⦌)))
    (hinj : ∀ (n : ℕ) (x : A _⦋n + 1⦌), (∀ i : Fin (n + 1), A.δ i.succ x = 0) →
      f.app (op ⦋n + 1⦌) x = 0 → x = 0)
    (hsurj : ∀ (n : ℕ) (y : B _⦋n + 1⦌), (∀ i : Fin (n + 1), B.δ i.succ y = 0) →
      ∃ x, f.app (op ⦋n + 1⦌) x = y) (n : ℕ) : Function.Bijective (f.app (op ⦋n⦌)) := by
  have hI : ∀ n : ℕ, Function.Injective (f.app (op ⦋n⦌)) := fun n => by
    induction n with
    | zero => exact h₀.1
    | succ n ih =>
      refine (injective_iff_map_eq_zero (f.app (op ⦋n + 1⦌)).hom).2 fun x hx => hinj n x
        (fun i => ih ?_) hx
      exact (δ_app f i.succ x).symm.trans ((congrArg (B.δ i.succ) hx).trans
        ((map_zero _).trans (map_zero _).symm))
  refine ⟨hI n, ?_⟩
  induction n with
  | zero => exact h₀.2
  | succ n ih =>
    intro y
    choose x hx using fun i => ih (B.δ i y)
    have hhorn : DerivedGeometry.IsHorn (0 : Fin (n + 2)) x := by
      refine DerivedGeometry.IsSphere.isHorn ?_ _
      cases n with
      | zero => trivial
      | succ m =>
        refine fun i j hij => hI m ?_
        rw [← δ_app, ← δ_app, hx, hx]
        exact DerivedGeometry.isSphere_faces y i j hij
    obtain ⟨z, hz⟩ := DerivedGeometry.exists_horn_eq hhorn
    obtain ⟨w, hw⟩ := hsurj n (y - f.app (op ⦋n + 1⦌) z) fun i => by
      rw [map_sub, δ_app, hz _ (Fin.succ_ne_zero i), hx, sub_self]
    exact ⟨z + w, by rw [map_add, hw, add_sub_cancel]⟩

end FurtherNotions
