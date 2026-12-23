/-
Maps of surfaces that are smooth and preserve orientation at a point.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.SphereMaps
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Maps of surfaces that preserve orientation at a point

`IsOrientedAt` is a property of germs, stable under composition, and seen through the inclusions of
a disjoint union.

## Main results

* `FurtherTheory.FRSGluing.IsOrientedAt.comp`, `FurtherTheory.FRSGluing.IsOrientedAt.congr`.
* `FurtherTheory.FRSGluing.isOrientedAt_inl_comp_iff`, `isOrientedAt_inr_comp_iff`.
-/

open BordismB Manifold Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FRSGluing

variable {M N P Q : ClosedOrientedManifold 2}

theorem IsOrientedAt.mdifferentiableAt {g : M.carrier → N.carrier} {x : M.carrier}
    (h : IsOrientedAt (M := M) (N := N) g x) : MDifferentiableAt (𝓡 2) (𝓡 2) g x :=
  h.1.mdifferentiableAt (by simp)

theorem IsOrientedAt.comp {g : N.carrier → P.carrier} {f : M.carrier → N.carrier} {x : M.carrier}
    (hg : IsOrientedAt (M := N) (N := P) g (f x)) (hf : IsOrientedAt (M := M) (N := N) f x) :
    IsOrientedAt (M := M) (N := P) (g ∘ f) x :=
  ⟨hg.1.comp x hf.1, hg.2.comp hf.2 hg.mdifferentiableAt hf.mdifferentiableAt⟩

theorem IsOrientedAt.congr {f g : M.carrier → N.carrier} {x : M.carrier}
    (hf : IsOrientedAt (M := M) (N := N) f x) (h : f =ᶠ[𝓝 x] g) :
    IsOrientedAt (M := M) (N := N) g x :=
  ⟨hf.1.congr_of_eventuallyEq h.symm, hf.2.congr_of_eventuallyEq h⟩

/-- Orientation is seen through the inclusion of the left summand. -/
theorem isOrientedAt_inl_comp_iff {g : M.carrier → N.carrier} {x : M.carrier} :
    IsOrientedAt (M := M) (N := N.sum P) (fun y => Sum.inl (g y)) x ↔
      IsOrientedAt (M := M) (N := N) g x := by
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩
    (Orientation.preservesAt_inl_comp_iff N.orientation P.orientation M.orientation g x)
  · have h' : ContMDiffAt (𝓡 2) (𝓡 2) ∞
        (Sum.elim id fun _ => g x : N.carrier ⊕ P.carrier → N.carrier) (Sum.inl (g x)) :=
      (contMDiff_id.sumElim contMDiff_const) _
    exact ContMDiffAt.comp (f := fun y => Sum.inl (g y)) x h' h
  · exact ContMDiff.inl.contMDiffAt.comp x h

/-- Orientation is seen through the inclusion of the right summand. -/
theorem isOrientedAt_inr_comp_iff {g : M.carrier → P.carrier} {x : M.carrier} :
    IsOrientedAt (M := M) (N := N.sum P) (fun y => Sum.inr (g y)) x ↔
      IsOrientedAt (M := M) (N := P) g x := by
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩
    (Orientation.preservesAt_inr_comp_iff N.orientation P.orientation M.orientation g x)
  · have h' : ContMDiffAt (𝓡 2) (𝓡 2) ∞
        (Sum.elim (fun _ => g x) id : N.carrier ⊕ P.carrier → P.carrier) (Sum.inr (g x)) :=
      (contMDiff_const.sumElim contMDiff_id) _
    exact ContMDiffAt.comp (f := fun y => Sum.inr (g y)) x h' h
  · exact ContMDiff.inr.contMDiffAt.comp x h

end FurtherTheory.FRSGluing

end
