/-
The invariant of a movie of surfaces at a level of a marked diagram.
-/
import Canon.Lemmas.Grid.Torsion.ArcOp
import Canon.Lemmas.Grid.Torsion.LevelEquiv
import Canon.Lemmas.Grid.Torsion.LevelState
import Canon.Lemmas.Grid.Torsion.MovieState

/-!
# The state of a movie at a level

A validly labelled diagram with a marked column of every label and a partition of the labels
into clusters has the state of a movie if its collapsed homology has it, with the common
variable, the operators of the labels and, as arcs, the operators of the weights on the cells,
whose parity in a cluster is the sum of those at its labels.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `Grid.Diagram.clusterParity`: the parities of a weight in the clusters.
* `Grid.Diagram.LevelMovieState`: the state at a level.

## Main results

* `Grid.Diagram.levelMovieState_base`: the bottom of a movie.
* `Grid.Diagram.LevelEquiv.levelMovieState`: equivalent levels have the same states.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {M₀ : Type*} [AddCommGroup M₀] [Module (ZMod 2) M₀] {v₀ fK : Module.End (ZMod 2) M₀}
  {n n' l q d k : ℕ}

/-- The parities of a function on the cells in the clusters other than `none`. -/
def clusterParity (G : Diagram n) (lab : Fin n → Fin (l + 1))
    (cl : Fin (l + 1) → Option (Fin q)) :
    (Fin n × Fin n → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2) :=
  (AddMonoidHom.mk' (fun c i => ∑ t with cl t = some i, G.labelParity lab c t) fun c d =>
    funext fun i => by simp [labelParity_add, Finset.sum_add_distrib]).toZModLinearMap 2

theorem clusterParity_apply (G : Diagram n) (lab : Fin n → Fin (l + 1))
    (cl : Fin (l + 1) → Option (Fin q)) (c : Fin n × Fin n → ZMod 2) (i : Fin q) :
    G.clusterParity lab cl c i = ∑ t with cl t = some i, G.labelParity lab c t :=
  rfl

/-- The collapsed homology with the common variable, the operators of the labels and those of
the cell weights has the state of a movie with `d` deaths counted and `k` steps raising the
power. -/
def LevelMovieState (v₀ fK : Module.End (ZMod 2) M₀) (G : Diagram n)
    (lab : Fin n → Fin (l + 1)) (m : Fin (l + 1) → Fin n) (cl : Fin (l + 1) → Option (Fin q))
    (d k : ℕ) : Prop :=
  ∀ f : Fin (l + 1) → Module.End (ZMod 2) (G.collapsedHomology m),
    (∀ t, IsInduced G m G m (G.oneXOp (univ.filter fun c => lab c = t)) (f t)) →
      MovieState v₀ fK (G.collapsedVar m) cl (G.clusterParity lab cl) f
        (fun c => G.cellMap m c) d k

/-- **The bottom of a movie**: one label, with the operator of its columns. -/
theorem levelMovieState_base {G : Diagram n} {lab : Fin n → Fin 1} {m : Fin 1 → Fin n}
    (cl : Fin 1 → Option (Fin 0)) {g : Module.End (ZMod 2) (G.collapsedHomology m)}
    (hg : IsInduced G m G m (G.oneXOp univ) g) :
    LevelMovieState (G.collapsedVar m) g G lab m cl 0 0 := by
  intro f hf
  obtain rfl : f = fun _ => g := funext fun t => (hf t).unique (by
    rwa [Finset.filter_true_of_mem fun c _ => Subsingleton.elim (lab c) t])
  exact movieState_base cl _ _

/-- **Equivalent levels have the same states.** -/
theorem LevelEquiv.levelMovieState {G : Diagram n} {G' : Diagram n'} {lab : Fin n → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} {lab' : Fin n' → Fin (l + 1)} {m' : Fin (l + 1) → Fin n'}
    (h : G.LevelEquiv lab m G' lab' m') (e : G.Component ≃ Fin (l + 1))
    (he : ∀ c, e (G.comp c) = lab c) {cl : Fin (l + 1) → Option (Fin q)}
    (hs : LevelMovieState v₀ fK G lab m cl d k) :
    LevelMovieState v₀ fK G' lab' m' cl d k := by
  obtain ⟨u, hv, hu, hR⟩ := h
  obtain ⟨f, hf⟩ := G.exists_labelOps e he m
  intro f' hf'
  have hlab : Function.Surjective lab := fun t => by
    obtain ⟨c, hc⟩ := G.comp_surjective (e.symm t)
    exact ⟨c, by rw [← he, hc, e.apply_symm_apply]⟩
  choose π _ hπ using fun c => G.exists_labelParity_eq hlab (m 0) (G'.sum_labelParity lab' c)
  refine (hs f hf).transport (Equiv.refl _) π (fun c => funext fun i => ?_) u.toLinearMap
    u.symm.toLinearMap (LinearMap.ext u.symm_apply_apply) (LinearMap.ext hv)
    (LinearMap.ext fun y => u.injective ?_) (fun t => LinearMap.ext ?_)
    fun c => LinearMap.ext (hR (π c) c (hπ c))
  · simp only [clusterParity_apply, hπ]
  · show u (u.symm (G'.collapsedVar m' y)) = u (G.collapsedVar m (u.symm y))
    rw [u.apply_symm_apply, hv, u.apply_symm_apply]
  · exact hu t (f t) (f' t) (hf t) (hf' t)

end Diagram

end Grid
