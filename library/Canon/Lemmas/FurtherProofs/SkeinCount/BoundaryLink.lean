/-
The boundary link of a surface is determined by the surface.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop

/-!
# The boundary link of a surface

The framed points of a link that is the boundary of a surface in the sense of
`SkeinCount.IsBoundaryLink` depend on the surface only, and so does its class in the skein.

## Main results

* `SkeinCount.IsBoundaryLink.points_eq`: the framed points.
* `SkeinCount.IsBoundaryLink.mk_eq`: the class in the skein.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {R : Set ℂ}

/-- The framed points of the boundary of the surface `u`, framed by `v`: a point, a positive
multiple of the direction of the boundary, and a positive multiple of `v` plus any multiple of the
direction of the boundary. -/
def boundaryPoints {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (i : thickening R → X) (v : ∀ m : thickening R, TangentSpace (𝓡 3) m) (u : S → X) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ p ∈ (𝓡∂ 2).boundary S, ∃ (m : thickening R) (w : EuclideanSpace ℝ (Fin 3)) (a e b : ℝ),
    i m = u p ∧ 0 < a ∧ 0 < e ∧
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m w) =
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p (EuclideanSpace.single 1 (1 : ℝ))) ∧
      q = ((m : EuclideanSpace ℝ (Fin 3)), a • w,
        e • (show EuclideanSpace ℝ (Fin 3) from v m) + b • w)}

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]
  {i : thickening R → X} {v : ∀ m : thickening R, TangentSpace (𝓡 3) m} {u : S → X}
  {D D' : Homfly.ClosedLink R}

/-- The framed points of a boundary link are those of the boundary of the surface. -/
theorem IsBoundaryLink.points_eq (hi : MDifferentiable (𝓡 3) 𝓘(ℝ, E) i)
    (hi1 : Function.Injective i) (hi2 : ∀ m, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) i m))
    (hu : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) u) (h : IsBoundaryLink i v u D) :
    D.1.points = boundaryPoints (E := E) i v u := by
  obtain ⟨γ, hγ, hb, hex, hm⟩ := h
  choose c hc1 hc2 hc3 using hm
  have hd : ∀ j t, deriv (fun t => (c j t : EuclideanSpace ℝ (Fin 3))) t =
      deriv (D.1.2.2.2 j).1 t := fun j t => by
    rw [show (fun t => (c j t : EuclideanSpace ℝ (Fin 3))) = (D.1.2.2.2 j).1 from
      funext fun t => (hc2 j t).symm]
  have key : ∀ j t, (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j t) (deriv (D.1.2.2.2 j).1 t)) =
      BorderedRiemannSurface.boundarySpeed (γ j) univ t •
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (γ j t) (EuclideanSpace.single 1 (1 : ℝ))) :=
    fun j t => by
      have hcd : Differentiable ℝ fun t => (c j t : EuclideanSpace ℝ (Fin 3)) := by
        rw [show (fun t => (c j t : EuclideanSpace ℝ (Fin 3))) = (D.1.2.2.2 j).1 from
          funext fun t => (hc2 j t).symm]
        exact (D.2.2.1 j).1.differentiable (by norm_num)
      exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j t)) (hd j t)).symm.trans
        (mfderiv_of_boundaryLoop hi hu ((hγ j).1.mdifferentiable (by norm_num))
          (fun t => (hb j t).1) hcd (hc1 j) t)
  have harc : IsEmpty (Fin D.1.1) := by
    obtain ⟨-, -, -, -, -, -, -, h0, -⟩ := D.2
    exact range_eq_empty_iff.1 (h0.trans (image_empty _))
  ext q
  constructor
  · rintro (hq | hq)
    · obtain ⟨k, -⟩ := mem_iUnion.1 hq
      exact harc.elim k
    · obtain ⟨j, t, -, a, e, b, ha, he, rfl⟩ := mem_iUnion.1 hq
      have hr := (hb j t).2
      set r := BorderedRiemannSurface.boundarySpeed (γ j) univ t
      refine ⟨γ j t, (hb j t).1, c j t, r⁻¹ • deriv (D.1.2.2.2 j).1 t, a * r, e, b * r, hc1 j t,
        mul_pos ha hr, he, ?_, ?_⟩
      · refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j t)) _ _).trans
          ((congrArg (r⁻¹ • ·) (key j t)).trans ?_)
        exact inv_smul_smul₀ hr.ne' _
      · rw [smul_smul, smul_smul, mul_assoc, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one, mul_one,
          hc2, hc3]
  · rintro ⟨p, hp, m, w, a, e, b, hmp, ha, he, hw, rfl⟩
    obtain ⟨⟨j, t⟩, ⟨-, rfl⟩, -⟩ := hex p hp
    have hr := (hb j t).2
    set r := BorderedRiemannSurface.boundarySpeed (γ j) univ t
    obtain rfl : m = c j t := hi1 (hmp.trans (hc1 j t).symm)
    have hw' : deriv (D.1.2.2.2 j).1 t = r • w := hi2 (c j t) ((key j t).trans
      ((congrArg (r • ·) hw.symm).trans (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j t)) _ _).symm))
    refine Or.inr (mem_iUnion.2 ⟨j, t, mem_univ _, a / r, e, b / r, div_pos ha hr, he, ?_⟩)
    rw [hw', smul_smul, smul_smul, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne', hc2, hc3]

/-- Two links that are the boundary of one surface have the same class in the skein. -/
theorem IsBoundaryLink.mk_eq (hi : MDifferentiable (𝓡 3) 𝓘(ℝ, E) i)
    (hi1 : Function.Injective i) (hi2 : ∀ m, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) i m))
    (hu : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) u) (h : IsBoundaryLink i v u D)
    (h' : IsBoundaryLink i v u D') {K : Type*} [CommRing K] (x y : Kˣ) (z : K) :
    Homfly.ClosedSkein.mk x y z D = Homfly.ClosedSkein.mk x y z D' := by
  rw [Homfly.ClosedSkein.mk, Homfly.ClosedSkein.mk, Homfly.AnnulusLoop.mk_eq_of_points_eq
    ((h.points_eq hi hi1 hi2 hu).trans (h'.points_eq hi hi1 hi2 hu).symm)]

end SkeinCount
