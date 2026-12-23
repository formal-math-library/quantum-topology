import Canon.AlgebraicTopology.LoopSpace.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Maps out of an iterated reduced suspension

The `k`-fold reduced suspension of a pointed space `X` is a quotient of `[0, 1]^k × X`.  A
continuous map out of `[0, 1]^k × X` that takes one value on the boundary of the cube and on the
base point of `X` descends to a pointed map out of the suspension.

## Main results

* `FurtherProofs.ReflectionComparison.cubeSuspend`: the quotient map `[0, 1]^k × X → Σ^k X`.
* `FurtherProofs.ReflectionComparison.exists_cubeSuspend_eq`: maps out of the suspension.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

namespace FurtherProofs.ReflectionComparison

open PointedTopCat (iteratedSuspension suspension loop SuspensionCollapsed)

/-- The quotient map `[0, 1]^k × X → Σ^k X`; the first coordinate of the cube is that of the
outermost suspension. -/
def cubeSuspend (X : PointedTopCat.{u}) :
    (k : ℕ) → C((Fin k → I) × X.right, ((iteratedSuspension k).obj X).right)
  | 0 => ⟨Prod.snd, continuous_snd⟩
  | k + 1 => ⟨fun p => Quot.mk _ (cubeSuspend X k (fun i => p.1 i.succ, p.2), p.1 0),
      continuous_quot_mk.comp (by fun_prop)⟩

variable {X : PointedTopCat.{u}}

/-- The outermost suspension coordinate is the first coordinate of the cube. -/
theorem cubeSuspend_succ (k : ℕ) (s : Fin (k + 1) → I) (x : X.right) :
    cubeSuspend X (k + 1) (s, x) =
      (Quot.mk _ (cubeSuspend X k (fun i => s i.succ, x), s 0) :
        (suspension.obj ((iteratedSuspension k).obj X)).right) :=
  rfl

/-- Every point of the suspension comes from the product of the cube with the space. -/
theorem surjective_cubeSuspend (k : ℕ) : Function.Surjective (cubeSuspend X k) := by
  induction k with
  | zero => exact fun x => ⟨(default, x), rfl⟩
  | succ k ih =>
    intro z
    induction z using Quot.ind with
    | mk p =>
      obtain ⟨w, t⟩ := p
      obtain ⟨⟨s, x⟩, rfl⟩ := ih w
      exact ⟨(Fin.cons t s, x), rfl⟩

/-- The boundary of the cube goes to the base point, and so does the base point. -/
theorem cubeSuspend_eq_pt (k : ℕ) (s : Fin k → I) (x : X.right)
    (h : s ∈ Cube.boundary (Fin k) ∨ x = X.pt) :
    cubeSuspend X k (s, x) = ((iteratedSuspension k).obj X).pt := by
  induction k with
  | zero =>
    rcases h with ⟨i, -⟩ | rfl
    · exact i.elim0
    · rfl
  | succ k ih =>
    have key : SuspensionCollapsed ((iteratedSuspension k).obj X).pt
        (cubeSuspend X k (fun i => s i.succ, x), s 0) := by
      rcases h with ⟨i, hi⟩ | hx
      · induction i using Fin.cases with
        | zero => exact Or.inr hi
        | succ j => exact Or.inl (ih _ (Or.inl ⟨j, hi⟩))
      · exact Or.inl (ih _ (Or.inr hx))
    exact Quot.sound ⟨key, Or.inr (Or.inl rfl)⟩

/-- The suspension of a pointed map acts on the second factor. -/
theorem map_cubeSuspend {Y : PointedTopCat.{u}} (f : X ⟶ Y) (k : ℕ) (s : Fin k → I)
    (x : X.right) :
    ((iteratedSuspension k).map f).right.hom (cubeSuspend X k (s, x)) =
      cubeSuspend Y k (s, f.right.hom x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun z => (Quot.mk _ (z, s 0) :
      (suspension.obj ((iteratedSuspension k).obj Y)).right)) (ih fun i => s i.succ)

/-- **Maps out of a suspension.**  A continuous map out of `[0, 1]^k × X` that takes the value
`Y.pt` on the boundary of the cube and on the base point of `X` descends to the suspension. -/
theorem exists_cubeSuspend_eq (k : ℕ) {Y : PointedTopCat.{u}}
    (N : C((Fin k → I) × X.right, Y.right))
    (hN : ∀ s x, s ∈ Cube.boundary (Fin k) ∨ x = X.pt → N (s, x) = Y.pt) :
    ∃ g : (iteratedSuspension k).obj X ⟶ Y,
      ∀ s x, g.right.hom (cubeSuspend X k (s, x)) = N (s, x) := by
  induction k generalizing Y with
  | zero =>
    refine ⟨Under.homMk (TopCat.ofHom ⟨fun x => N (default, x), by fun_prop⟩) ?_, fun s x => ?_⟩
    · ext ⟨⟩
      exact hN _ _ (Or.inr rfl)
    · exact congrArg (fun t => N (t, x)) (Subsingleton.elim _ _)
  | succ k ih =>
    let γ : (Fin k → I) × X.right → Path Y.pt Y.pt := fun p =>
      { toFun := fun t => N (Fin.cons t p.1, p.2)
        continuous_toFun := N.continuous.comp (by fun_prop)
        source' := hN _ _ (Or.inl ⟨0, Or.inl rfl⟩)
        target' := hN _ _ (Or.inl ⟨0, Or.inr rfl⟩) }
    have hγ : Continuous γ := Path.continuous_uncurry_iff.1 (N.continuous.comp (by fun_prop))
    obtain ⟨g, hg⟩ := ih (Y := loop.obj Y) ⟨γ, hγ⟩ (fun s x h => Path.ext (funext fun t =>
      hN _ _ (h.imp (fun ⟨i, hi⟩ => ⟨i.succ, hi⟩) id)))
    refine ⟨(PointedTopCat.suspensionLoopAdjunction.homEquiv _ _).symm g, fun s x => ?_⟩
    have h : (g.right.hom (cubeSuspend X k (fun i => s i.succ, x)) :) = γ (fun i => s i.succ, x) :=
      hg _ _
    exact (congrArg (fun p : Path Y.pt Y.pt => p (s 0)) h).trans
      (congrArg (fun t => N (t, x)) (Fin.cons_self_tail s))

end FurtherProofs.ReflectionComparison
