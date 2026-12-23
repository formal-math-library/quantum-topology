import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.Contractible

/-!
# Levels of hybrid and monoidal Segal spaces in the first direction

Each level in the first direction of an (m+1)-hybrid Segal space is m-hybrid, and the level at
`⦋1⦌` of a (k+1)-monoidal one, its loop object, is k-monoidal. Hybrid and monoidal Segal spaces
pass along a renumbering of the places that keeps their order.

## Main results

* `HigherCat.IsHybrid.curry_obj`: levels in the first direction of hybrid Segal spaces.
* `HigherCat.IsKMonoidal.curry_obj_one`: the loop object of a monoidal Segal space.
* `HigherCat.IsKMonoidal.reindex`: renumbering the places of a monoidal Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory

namespace HigherCat

variable {n : ℕ}

/-- The discreteness condition at place `j + 1` gives the discreteness condition at place `j`
of each level in the first direction. -/
theorem SatisfiesSC.curry_obj {X : NUpleSimplicialSpace.{u} (n + 1)} {j : Fin n}
    (h : SatisfiesSC X j.succ) (a : SimplexCategory) :
    SatisfiesSC (X.curry.obj (op a)) j := by
  intro k
  obtain ⟨S, α, hα⟩ := h ((consAt n a).obj k)
  rw [NUpleSimplicialSpace.freeze_curry_obj]
  exact ⟨S, Functor.whiskerLeft (consAt n ⦋0⦌).op α, fun x => hα _⟩

/-- An (m+1)-hybrid (n+1)-fold Segal space is, level by level in its first direction, an
m-hybrid n-fold Segal space: for every `a` the diagram `X_{a, •, …, •}` is m-hybrid. -/
theorem IsHybrid.curry_obj {X : NUpleSimplicialSpace.{u} (n + 1)} {m : ℕ}
    (h : IsHybrid (m + 1) X) (a : SimplexCategory) :
    IsHybrid m (X.curry.obj (op a)) :=
  ⟨h.1.curry_obj a, fun _ => h.2.1 _,
    fun i hi => (h.2.2.1 i.succ (Nat.succ_le_succ hi)).curry_obj a,
    fun j hj => (h.2.2.2 j.succ (Nat.succ_lt_succ hj)).curry_obj a⟩

/-- If `X` is (j+1)-connected, then its level `X_{1, •, …, •}` is j-connected. -/
theorem IsJConnected.curry_obj_one {X : NUpleSimplicialSpace.{u} (n + 1)} {j : ℕ}
    (h : IsJConnected (j + 1) X) :
    IsJConnected j (X.curry.obj (op ⦋1⦌)) := by
  intro i hi y
  have e : (consAt n ⦋1⦌).obj ((freezeFunctor i fun _ => ⦋1⦌).obj y) =
      (freezeFunctor i.succ fun _ => ⦋1⦌).obj ((consAt n ⦋0⦌).obj y) := by
    have h1 : (consAt n ⦋1⦌).obj (fun _ => ⦋1⦌) = fun _ => ⦋1⦌ :=
      funext (Fin.cases rfl fun _ => rfl)
    have := congrArg (fun F : (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) =>
      F.obj y) (freezeFunctor_comp_consAt i (fun _ => ⦋1⦌) ⦋1⦌ ⦋0⦌)
    rw [h1] at this
    exact this
  show IsWeakEquivalence (toUnit (X.obj (op ((consAt n ⦋1⦌).obj
    ((freezeFunctor i fun _ => ⦋1⦌).obj y)))))
  rw [e]
  exact h i.succ (by simp [hi]) _

/-- The loop object of a monoidal Segal space: if `X` is (k+1)-monoidal m-hybrid, then its
level `X_{1, •, …, •}` in the first delooping direction is k-monoidal m-hybrid. -/
theorem IsKMonoidal.curry_obj_one {X : NUpleSimplicialSpace.{u} (n + 1)} {k m : ℕ}
    (h : IsKMonoidal (k + 1) m X) :
    IsKMonoidal k m (X.curry.obj (op ⦋1⦌)) :=
  ⟨IsHybrid.curry_obj (m := m + k) h.1 ⦋1⦌, fun j hj => by
    subst hj
    exact (h.2 (j + 1) rfl).curry_obj_one⟩

/-- The functor that renumbers the places of a multi-index along an equality of their numbers,
keeping their order. -/
def castIndexFunctor {a b : ℕ} (h : a = b) :
    (Fin a → SimplexCategory) ⥤ (Fin b → SimplexCategory) :=
  Functor.pi' fun i => Pi.eval (fun _ : Fin a => SimplexCategory) (Fin.cast h.symm i)

/-- Renumbering along a reflexive equality does nothing. -/
theorem castIndexFunctor_rfl (a : ℕ) : castIndexFunctor (rfl : a = a) = 𝟭 _ :=
  Functor.pi_ext _ _ fun _ => rfl

/-- A monoidal Segal space stays one when its places are renumbered. -/
theorem IsKMonoidal.reindex {a b k m : ℕ} (h : a = b) {X : NUpleSimplicialSpace.{u} b}
    (hX : IsKMonoidal k m X) : IsKMonoidal k m ((castIndexFunctor h).op ⋙ X) := by
  subst h
  rw [castIndexFunctor_rfl]
  exact hX

end HigherCat
