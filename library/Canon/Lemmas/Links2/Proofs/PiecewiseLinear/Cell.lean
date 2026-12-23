import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Basic
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.Bijection
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut
import Canon.Published2.Polyhedra.Ball
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Piecewise-linear cells and piecewise-linear balls

The cells `Canon.Ends.IsPLCell n` of the proofs are images of the cube `[-1, 1]ⁿ⁺¹` under piecewise
affine maps that are injective on it.  They are the piecewise-linear balls of positive dimension.

## Main results

* `isPiecewiseAffineBijOn_iff_exists_plHomeo'`: the piecewise affine bijections from a compact
  polyhedron onto a subset of a normed space of any dimension are piecewise-linear homeomorphisms.
* `isPLCell_iff_isBall`: the cells are the balls.
-/

open Set Metric

namespace Published2.Links.PiecewiseLinear

/-- Let `X` be a compact polyhedron. A map to a normed space, which may have infinite dimension, is
a piecewise affine bijection from `X` to `Y` exactly when it restricts to a piecewise-linear
homeomorphism from `X` to `Y`. -/
theorem isPiecewiseAffineBijOn_iff_exists_plHomeo' {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set E} {Y : Set F} (hX : Geometry.SimplicialComplex.IsCompactPolyhedron X) (f : E → F) :
    Canon.IsPiecewiseAffineBijOn f X Y ↔ ∃ e : PLBlob.PLHomeo X Y, ∀ x, (e x : F) = f x := by
  constructor
  · intro hf
    have hc : IsCompact X := by
      obtain ⟨T, hT, rfl⟩ := hX
      exact hT.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
    obtain ⟨A, hA, hsel⟩ := hf.isPiecewiseAffineOn.exists_finite_selection hc
    have := hA.to_subtype
    -- the image lies in a subspace of finite dimension, and there is a projection to it
    let S : Submodule ℝ F := ⨆ a : A, a.1.contLinear.range ⊔ ℝ ∙ a.1 0
    obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
    have hS : ∀ y ∈ Y, (p y : F) = y := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hf.bijOn.surjOn hy
      obtain ⟨a, ha, hax⟩ := hsel x hx
      have hxS : f x ∈ S := by
        rw [hax, a.decomp]
        exact Submodule.mem_iSup_of_mem ⟨a, ha⟩ (Submodule.add_mem_sup ⟨x, rfl⟩
          (Submodule.mem_span_singleton_self _))
      exact congrArg Subtype.val (hp ⟨f x, hxS⟩)
    have hpY : BijOn p Y (p '' Y) := InjOn.bijOn_image fun y hy z hz h => by
      rw [← hS y hy, h, hS z hz]
    obtain ⟨e, he⟩ := (isPiecewiseAffineBijOn_iff_exists_plHomeo hX _).1
      ((Canon.IsPiecewiseAffineBijOn.of_affine p.toContinuousAffineMap hpY).comp hf)
    refine ⟨e.trans (.ofAffine S.subtype.toAffineMap p.toLinearMap.toAffineMap
      continuous_subtype_val p.continuous ?_ (mapsTo_image p Y) (fun x _ => hp x) hS),
      fun x => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ((hS y hy).symm ▸ hy : (p y : F) ∈ Y)
    · exact (congrArg Subtype.val (he x)).trans (hS _ (hf.bijOn.mapsTo x.2))
  · rintro ⟨e, he⟩
    refine ⟨(isPL_iff_isPiecewiseAffineOn he).1 e.isPL, fun x hx => he ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2,
      fun x hx x' hx' h => ?_, fun y hy => ⟨_, (e.symm ⟨y, hy⟩).2, ?_⟩⟩
    · rw [← he ⟨x, hx⟩, ← he ⟨x', hx'⟩] at h
      exact congrArg Subtype.val ((EquivLike.injective e) (Subtype.ext h))
    · rw [← he, e.apply_symm_apply]

/-- The standard piecewise-linear ball of the proofs is the cube `[-1, 1]ⁿ`. -/
theorem plBall_eq_ball (n : ℕ) : Canon.plBall n = Polyhedra.ball n := by
  ext x
  simp [Canon.plBall, Polyhedra.ball, abs_le, Pi.le_def, forall_and]

/-- The standard piecewise-linear sphere of the proofs is the boundary of the cube. -/
theorem plSphere_eq_frontier (n : ℕ) :
    Canon.plSphere n = frontier (Polyhedra.ball (n + 1)) := by
  rw [← plBall_eq_ball, Canon.plBall_eq_closedBall, frontier_closedBall _ one_ne_zero,
    Canon.plSphere_eq_sphere]

/-- The piecewise-linear cells that the proofs call cells of dimension `n`, with their boundaries,
are the piecewise-linear balls of dimension `n + 1` with their boundaries, in every normed space. -/
theorem isPLCell_iff_isBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
    (B S : Set E) : Canon.Ends.IsPLCell n B S ↔ Polyhedra.IsBall (n + 1) B S := by
  have key {f : (Fin (n + 1) → ℝ) → E} {e : PLBlob.PLHomeo (Polyhedra.ball (n + 1)) B}
      (he : ∀ x, (e x : E) = f x) :
      (fun x => (e x : E)) '' {x | ↑x ∈ frontier (Polyhedra.ball (n + 1))} =
        f '' frontier (Polyhedra.ball (n + 1)) := by
    simp only [he]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, isClosed_Icc.frontier_subset hx⟩, hx, rfl⟩
  have hbij := isPiecewiseAffineBijOn_iff_exists_plHomeo' (F := E) (Y := B)
    (Geometry.SimplicialComplex.isCompactPolyhedron_Icc (-1 : Fin (n + 1) → ℝ) 1)
  rw [Canon.Ends.IsPLCell, plBall_eq_ball, plSphere_eq_frontier]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨e, he⟩ := (hbij f).1 hf
    exact ⟨e, key he⟩
  · rintro ⟨e, rfl⟩
    have he := fun x => (Subtype.val_injective.extend_apply (fun x => (e x : E)) 0 x).symm
    exact ⟨_, (hbij _).2 ⟨e, he⟩, (key he).symm⟩

end Published2.Links.PiecewiseLinear
