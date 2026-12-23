/-
Cobordisms of the bare ball whose surface stays away from both spheres.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.Lemmas.FoamCategories.Ball.BareShell
import Canon.Lemmas.FoamCategories.Ball.EmptySurface

/-!
# Bare cobordisms

A closed surface in the shell between the half ball and the unit sphere, away from both spheres,
is a morphism of the unit ball with no link to itself.

## Main definitions

* `FoamCat.BareShell.cobordism`: that morphism.
* `FoamCat.BareShell.noLink3`: the link of `ℝ³` without components.
* `FoamCat.BareShell.emptyCobordism`, `FoamCat.BareShell.sphereCobordism`,
  `FoamCat.BareShell.quarterCobordism`: three examples.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Manifold

noncomputable section

namespace FoamCat.BareShell

open FoamCat.UnitBall

/-- A closed surface between the radii `9/16` and `15/16`, as a morphism of the bare ball. -/
def cobordism (S : OrientedSurface (𝓡∂ 4) Pt)
    (hS : ∀ q ∈ S.carrier, 9 / 16 ≤ ‖(q : EuclideanSpace ℝ (Fin 4))‖ ∧
      ‖(q : EuclideanSpace ℝ (Fin 4))‖ ≤ 15 / 16)
    (hb : S.boundary = ∅) : BallCobordism ball ball where
  embedding := half
  contMDiff_embedding' := contMDiff_half
  injective_embedding' := half_injective
  preserves_embedding' := preserves_half
  range_subset_interior' := range_half_subset
  surface := S
  surface_subset' := fun q hq h => by
    obtain ⟨h1, -⟩ := hS q hq
    have h' : ‖val q‖ < 1 / 2 := image_half_interior.le h
    linarith [show 9 / 16 ≤ ‖val q‖ from h1]
  boundary_eq' := by
    rw [hb]
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro x (hx | ⟨y, hy, -⟩)
    · exact (mem_iUnion.1 hx).elim fun i _ => i.elim0
    · exact (mem_iUnion.1 hy).elim fun i _ => i.elim0
  collar_outer' := by
    obtain ⟨ε, c, hε, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_outer_collar (r := 1 / 2) le_rfl (S := S.carrier) fun q hq => (hS q hq).2
    refine ⟨ε, c, hε, h1, h2, h3, h4.trans boundary_eq.symm,
      h5.trans_eq (congrArg _ image_half_interior.symm), fun x hx => ?_, ?_,
      fun p i => i.elim0⟩
    · exact image_half_interior.symm ▸ h6 x (boundary_eq.le hx)
    · refine h7.trans (eq_empty_of_forall_notMem ?_).symm
      rintro _ ⟨q, ⟨-, i, -⟩, -⟩
      exact i.elim0
  collar_inner' := by
    obtain ⟨ε, c, hε, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_inner_collar (r := 1 / 2) (by norm_num) le_rfl (S := S.carrier)
        fun q hq => by linarith [(hS q hq).1]
    refine ⟨ε, c, hε, h1, h2, h3, h4.trans image_half_boundary.symm,
      h5.trans_eq (congrArg _ image_half_interior.symm), fun x hx => ?_, ?_,
      fun p i => i.elim0⟩
    · exact image_half_interior.symm ▸ h6 x (image_half_boundary.le hx)
    · refine h7.trans (eq_empty_of_forall_notMem ?_).symm
      rintro _ ⟨q, ⟨-, i, -⟩, -⟩
      exact i.elim0

/-- The morphism with no surface. -/
def emptyCobordism : BallCobordism ball ball :=
  cobordism (emptySurface _ _) (fun _ h => h.elim) rfl

/-- The morphism whose surface is a small sphere. -/
def sphereCobordism : BallCobordism ball ball :=
  cobordism sphereSurface
    (fun _ ⟨p, hp⟩ => hp ▸ ⟨by linarith [(norm_sphereEmb p).1], by linarith [(norm_sphereEmb p).2]⟩)
    rfl

/-- The quartered ball with no surface, as a morphism. -/
def quarterCobordism : BallCobordism ball ball where
  embedding := quarter
  contMDiff_embedding' := contMDiff_half.comp contMDiff_half
  injective_embedding' := half_injective.comp half_injective
  preserves_embedding' := preserves_quarter
  range_subset_interior' := (range_comp_subset_range half half).trans range_half_subset
  surface := emptySurface _ _
  surface_subset' := fun _ h => h.elim
  boundary_eq' := by
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro x (hx | ⟨y, hy, -⟩)
    · exact (mem_iUnion.1 hx).elim fun i _ => i.elim0
    · exact (mem_iUnion.1 hy).elim fun i _ => i.elim0
  collar_outer' := by
    obtain ⟨ε, c, hε, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_outer_collar (r := 1 / 4) (by norm_num) (S := ∅) fun q hq => hq.elim
    refine ⟨ε, c, hε, h1, h2, h3, h4.trans boundary_eq.symm,
      h5.trans_eq (congrArg _ image_quarter_interior.symm), fun x hx => ?_, ?_,
      fun p i => i.elim0⟩
    · exact image_quarter_interior.symm ▸ h6 x (boundary_eq.le hx)
    · refine h7.trans (eq_empty_of_forall_notMem ?_).symm
      rintro _ ⟨q, ⟨-, i, -⟩, -⟩
      exact i.elim0
  collar_inner' := by
    obtain ⟨ε, c, hε, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_inner_collar (r := 1 / 4) (by norm_num) (by norm_num) (S := ∅) fun q hq => hq.elim
    refine ⟨ε, c, hε, h1, h2, h3, h4.trans image_quarter_boundary.symm,
      h5.trans_eq (congrArg _ image_quarter_interior.symm), fun x hx => ?_, ?_,
      fun p i => i.elim0⟩
    · exact image_quarter_interior.symm ▸ h6 x (image_quarter_boundary.le hx)
    · refine h7.trans (eq_empty_of_forall_notMem ?_).symm
      rintro _ ⟨q, ⟨-, i, -⟩, -⟩
      exact i.elim0

/-- The link of `ℝ³` without components. -/
def noLink3 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0

end FoamCat.BareShell

end
