/-
The standard 4-ball of the skein lasagna modules and the closed ball as a manifold with boundary.
-/
import Canon.Lasagna.Transport
import Canon.Lemmas.Manifold.HalfSpaceImageUnique
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# The standard 4-ball

`Lasagna.IsUnitBall` gives the standard 4-ball by its inclusion in `ℝ⁴`.  For a manifold with
boundary this inclusion is the same as a diffeomorphism with the closed unit ball of `ℝ⁴` that
preserves orientation.

## Main result

* `Lasagna.isUnitBall_iff_exists_diffeomorph`
-/

open Set Function Metric
open scoped Manifold ContDiff

namespace Lasagna

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {j : W → EuclideanSpace ℝ (Fin 4)}

/-- **The standard 4-ball.**  An oriented manifold with boundary `W` is the standard 4-ball with
inclusion `j` exactly when `j` is an orientation-preserving diffeomorphism of `W` with the closed
unit ball of `ℝ⁴`, as a manifold with boundary with the orientation of `ℝ⁴`. -/
theorem isUnitBall_iff_exists_diffeomorph :
    IsUnitBall o j ↔ ∃ e : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Manifold.ClosedBall 4,
      o.Preserves (Manifold.ClosedBall.orientation 4) e ∧ ∀ x, (e x).val = j x := by
  constructor
  · rintro ⟨hW, hs, hi, hr, ho⟩
    have hn : ∀ x, ‖j x‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 (hr ▸ mem_range_self x)
    set f : W → Manifold.ClosedBall 4 := fun x => Manifold.ClosedBall.mk (j x) (hn x) with hf
    have hfs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f := Manifold.ClosedBall.contMDiff_mk hs hn
    have hvf : Manifold.ClosedBall.val ∘ f = j := rfl
    have hfo : o.Preserves (Manifold.ClosedBall.orientation 4) f := fun x =>
      Manifold.Orientation.PreservesAt.of_comp_left (Manifold.ClosedBall.preserves_val (f x)) (ho x)
        (Manifold.ClosedBall.contMDiff_val.mdifferentiable (by simp) _)
        (hfs.mdifferentiable (by simp) x)
    have hfd : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x) := fun x => by
      obtain ⟨A, hA, -⟩ := hfo x
      exact fun u v h => A.injective ((hA u).trans (h.trans (hA v).symm))
    obtain ⟨d, hd, hde⟩ := Manifold.HalfSpace.exists_diffeomorph_of_range_eq (j := f) (e := id)
      (oX := Manifold.ClosedBall.orientation 4) (o' := Manifold.ClosedBall.orientation 4) hfs
      (fun x y h => hi (congrArg Manifold.ClosedBall.val h)) hfd hfo contMDiff_id injective_id
      (fun x => by rw [mfderiv_id]; exact injective_id) (Manifold.Orientation.Preserves.id _) (by
        rw [range_id]
        refine eq_univ_of_forall fun y => ?_
        obtain ⟨x, hx⟩ : y.val ∈ range j := hr ▸ mem_closedBall_zero_iff.2 y.norm_val_le
        exact ⟨x, Manifold.ClosedBall.ext hx⟩)
    exact ⟨d, hd, fun x => congrArg Manifold.ClosedBall.val (hde x)⟩
  · rintro ⟨e, he, hej⟩
    obtain rfl : (fun x => (e x).val) = j := funext hej
    refine ⟨e.toHomeomorph.symm.compactSpace, Manifold.ClosedBall.contMDiff_val.comp e.contMDiff,
      fun x y h => e.injective (Manifold.ClosedBall.ext h), ?_, fun x => ?_⟩
    · ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact mem_closedBall_zero_iff.2 (e x).norm_val_le
      · intro hy
        obtain ⟨x, hx⟩ := e.surjective (Manifold.ClosedBall.mk y (mem_closedBall_zero_iff.1 hy))
        exact ⟨x, congrArg Manifold.ClosedBall.val hx⟩
    · exact Manifold.Orientation.PreservesAt.comp (Manifold.ClosedBall.preserves_val (e x)) (he x)
        (Manifold.ClosedBall.contMDiff_val.mdifferentiable (by simp) _)
        (e.mdifferentiable (by simp) x)

end Lasagna
