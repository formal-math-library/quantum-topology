/-
The radial cylinder over a link as a morphism of linked balls.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.Lemmas.FoamCategories.Ball.LinkBall

/-!
# The radial cylinder

The ball of half the radius and the radial annuli over a link form a morphism of the unit ball
with that link to itself.

## Main definitions

* `FoamCat.BallCobordism.radial K`: the morphism.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Manifold Metric

noncomputable section

namespace FoamCat

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

namespace BallCobordism

/-- The radial cylinder over a link: the ball of half the radius and the radial annuli. -/
def radial : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K) where
  embedding := UnitBall.half
  contMDiff_embedding' := UnitBall.contMDiff_half
  injective_embedding' := UnitBall.half_injective
  preserves_embedding' := UnitBall.preserves_half
  range_subset_interior' := UnitBall.range_half_subset
  surface := radialSurface K
  surface_subset' := UnitBall.range_annuliMap_subset K
  boundary_eq' := UnitBall.image_annuliMap_boundary K
  collar_outer' := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      UnitBall.exists_radialCollar_annuli K (a := 1) (b := -(1 / 2)) (ε := 1) (s := -1)
        (γ := fun i t => UnitBall.link K i t) (by norm_num) one_pos (by norm_num)
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        (fun r hr => div_nonneg_of_nonpos (by linarith [hr.2]) (by norm_num))
        (fun i => (UnitBall.link K).contMDiff i) fun i t => by
          rw [one_smul]
          rfl
    change IsCollaredAlong _ _ _ _ (radialSurface K)
    rw [UnitBall.compl_image_half_interior,
      show (𝓡∂ 4).boundary UnitBall.Pt = _ from Set.ext UnitBall.isBoundaryPoint_iff]
    exact ⟨1, UnitBall.radialCollar 1 (-(1 / 2)), one_pos, h1, h2, h3, h4, h5, h6, h7, h8⟩
  collar_inner' := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      UnitBall.exists_radialCollar_annuli K (a := 1 / 2) (b := 1 / 2) (ε := 1) (s := 1)
        (γ := fun i t => UnitBall.half (UnitBall.link K i t)) (by norm_num) one_pos (by norm_num)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (fun r hr => div_nonneg (by linarith [hr.1]) (by norm_num))
        (fun i => UnitBall.contMDiff_half.comp ((UnitBall.link K).contMDiff i))
        fun _ _ => UnitBall.coe_half _
    change IsCollaredAlong _ _ _ _ (radialSurface K)
    rw [UnitBall.compl_image_half_interior, UnitBall.image_half_boundary]
    exact ⟨1, UnitBall.radialCollar (1 / 2) (1 / 2), one_pos, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The radial coordinates at the bottom, over a point of the link. -/
theorem radialCollar_zero_stereoInv (i : Fin n) (s : ℝ) :
    UnitBall.radialCollar (1 / 2) (1 / 2) (Knot.stereoInv (K i s), 0) =
      UnitBall.half (UnitBall.link K i s) := by
  refine UnitBall.val_injective ?_
  rw [UnitBall.coe_radialCollar (by norm_num) (by norm_num), UnitBall.coe_half]
  simp
  rfl

/-- The radial coordinates at the top, over a point of the link. -/
theorem radialCollar_one_stereoInv (i : Fin n) (s : ℝ) :
    UnitBall.radialCollar (1 / 2) (1 / 2) (Knot.stereoInv (K i s), 1) = UnitBall.link K i s := by
  refine UnitBall.val_injective ?_
  rw [UnitBall.coe_radialCollar (by norm_num) (by norm_num)]
  norm_num
  rfl

/-- In radial coordinates the surface is the product over each of the two links. -/
theorem radial_mem_iff (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (UnitBall.radialCollar (1 / 2) (1 / 2) (p, t) ∈ (radial K).surface.carrier ↔
        UnitBall.radialCollar (1 / 2) (1 / 2) (p, 0) ∈
          UnitBall.half '' (UnitBall.link K).carrier) ∧
      (UnitBall.radialCollar (1 / 2) (1 / 2) (p, t) ∈ (radial K).surface.carrier ↔
        UnitBall.radialCollar (1 / 2) (1 / 2) (p, 1) ∈ (UnitBall.link K).carrier) := by
  have h2 : InjOn (UnitBall.radialCollar (1 / 2) (1 / 2)) (univ ×ˢ Icc (0 : ℝ) 1) :=
    UnitBall.injOn_radialCollar (by norm_num) fun _ h => UnitBall.shell_radius h
  refine ⟨?_, ?_⟩
  · refine (UnitBall.radialCollar_mem_annuli_iff K p ht).trans ?_
    constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨UnitBall.link K i s, mem_iUnion.2 ⟨i, s, rfl⟩,
        (radialCollar_zero_stereoInv K i s).symm⟩
    · rintro ⟨z, hz, e⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
      have e' := h2 ⟨mem_univ _, le_rfl, zero_le_one⟩
        ⟨mem_univ _, le_rfl, zero_le_one⟩ ((radialCollar_zero_stereoInv K i s).trans e)
      exact ⟨i, s, congrArg Prod.fst e'⟩
  · refine (UnitBall.radialCollar_mem_annuli_iff K p ht).trans ?_
    constructor
    · rintro ⟨i, s, rfl⟩
      exact mem_iUnion.2 ⟨i, s, (radialCollar_one_stereoInv K i s).symm⟩
    · intro hz
      obtain ⟨i, s, e⟩ := mem_iUnion.1 hz
      have e' := h2 ⟨mem_univ _, zero_le_one, le_rfl⟩
        ⟨mem_univ _, zero_le_one, le_rfl⟩ ((radialCollar_one_stereoInv K i s).trans e)
      exact ⟨i, s, congrArg Prod.fst e'⟩

end BallCobordism

end FoamCat

end
