import Canon.Bridge.Proofs.Surface.ClosedModelOrientation
import Canon.Surface.Wajnryb.Proofs.Relations.RoundBand

/-!
# Automorphisms of the loop group of the standard surface

An automorphism of the fundamental group of the standard surface is determined by its values on
the loops about and across the holes, as these generate.

## Main results

* `FurtherProofs.DInvariant.SurfaceGroup.loopGroup_aut_ext`: automorphisms that agree there are
  equal. -/

open Canon Canon.CharacterVariety.HandlebodyDensity Canon.SurfaceWord Canon.StandardSurface

open Canon.HandlebodyProfile Canon.RegularFunction

namespace FurtherProofs.DInvariant.SurfaceGroup

/-- Automorphisms that agree on the loops about and across the holes are equal. -/
theorem loopGroup_aut_ext {g : ℕ} {a b : MulAut (FundamentalGroup (Surface g) (base g))}
    (hx : ∀ l < g, a ((loops g).x l) = b ((loops g).x l))
    (hs : ∀ l < g, a ((loops g).s l) = b ((loops g).s l)) : a = b := by
  let E : Subgroup (FundamentalGroup (Surface g) (base g)) := a.toMonoidHom.eqLocus b.toMonoidHom
  have hp : ∀ k ≤ g, prefixProd (loops g).x k ∈ E := by
    intro k
    induction k with
    | zero => exact fun _ => by rw [prefixProd_zero]; exact E.one_mem
    | succ k ih =>
      intro hk
      rw [prefixProd_succ]
      exact E.mul_mem (ih (by omega)) (hx k hk)
  have h : (⊤ : Subgroup (PresentedGroup {orientableWord g})) ≤ E.comap (presentation g) := by
    rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨l, rfl⟩
    have hl : presentation g (PresentedGroup.of l) = (loops g).standard g l :=
      (FreeGroup.lift_apply_of (f := (loops g).standard g) (x := l) :)
    show presentation g (PresentedGroup.of l) ∈ E
    rw [hl]
    refine E.mul_mem (E.mul_mem (hp _ l.1.2.le) ?_) (E.inv_mem (hp _ l.1.2.le))
    split_ifs
    exacts [hs _ l.1.2, hx _ l.1.2]
  ext w
  obtain ⟨u, rfl⟩ := presentation_surjective w
  exact h (Subgroup.mem_top u)

end FurtherProofs.DInvariant.SurfaceGroup
