/-
The braid cobordism of a cable without copies.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Lasagna.EmptyFilling

/-!
# The empty braid

A cable without copies is the empty link, and the empty surface outside the ball of radius `1/2` is
a braid cobordism of it.

## Main results

* `Lasagna.EmptyBraid.exists_isBraid_zero`: this diagram, the cobordism of every braid.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna.EmptyBraid

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- A cable without copies has a braid cobordism: the empty surface outside the shrunk ball. -/
theorem exists_isBraid_zero (T : Knot.Tube L) :
    ∃ E : Diagram (fun _ : Unit => cable T (0, 0)) (cable T (0, 0)),
      ∀ b, E.IsBraid T b := by
  have : IsEmpty (Strand ((0, 0) : (Fin m → ℕ) × (Fin m → ℕ))) :=
    ⟨fun a => a.2.elim (fun j : Fin 0 => j.elim0) fun j : Fin 0 => j.elim0⟩
  have hc : (cable T (0, 0)).carrier = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, h, _⟩ => isEmptyElim h.choose
  let b := Ball.affine 0 (1 / 2) (by norm_num)
  refine ⟨{
    ball := fun _ => b
    surface := Surface.empty
    disjoint' := fun i j h => (h (Subsingleton.elim i j)).elim
    inter_image' := fun i => by simp [Surface.empty, hc]
    crosses' := fun i => ⟨by simp [Surface.empty, hc], fun v hv => isEmptyElim hv.choose,
      Set.image_subset_iff.2 fun v hv => isEmptyElim hv.choose⟩
    image_subset' := fun i => by
      rintro x ⟨p, hp, rfl⟩
      simp [b, Ball.affine, norm_smul] at hp ⊢
      linarith
    carrier_subset' := Set.empty_subset _
    crosses_standard' := ⟨by simp [Surface.empty, hc], fun v hv => isEmptyElim hv.choose,
      Set.image_subset_iff.2 fun v hv => isEmptyElim hv.choose⟩
    boundary_eq' := by simp [Surface.empty, hc] }, fun β => ⟨fun p _ => by simp [b, Ball.affine],
    ?_, ?_⟩⟩
  · exact Eq.symm (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)
  · exact Eq.symm (Set.eq_empty_iff_forall_notMem.2 fun _ h => isEmptyElim h.choose)

end Lasagna.EmptyBraid

end
