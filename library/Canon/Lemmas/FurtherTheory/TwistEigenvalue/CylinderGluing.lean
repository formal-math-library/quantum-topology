/-
Gluing the mapping cylinder of a diffeomorphism which extends over the 3-manifold.
-/
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.CGP.RightUnit

/-!
# Mapping cylinders of diffeomorphisms which extend over a 3-manifold

If a diffeomorphism `f` of a surface extends over a 3-manifold `H` with this boundary and keeps the
Lagrangian subspace, gluing the mapping cylinder of `f` to `H` gives `H` back.  The weights add up,
and the extension moves the subsets of the inside of `H`.

## Main results

* `FurtherTheory.TwistEigenvalue.exists_isGluing_mappingCylinder`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- **Gluing a mapping cylinder to a 3-manifold over which the diffeomorphism extends.**  The
extension `φ` of `f` moves the set `L`, which is away from the boundary. -/
theorem exists_isGluing_mappingCylinder {E S : ExtendedSurface} [IsEmpty E.surface.carrier]
    {H : BordismB E.surface S.surface} {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hlag : S.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian)
    (φ : H.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ H.carrier)
    (hφ : H.orientation.Preserves H.orientation φ)
    (hφf : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < ε →
      φ (H.outCollar q) = H.outCollar (q.1, f q.2)) {L : Set H.carrier}
    (hL : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < ε →
      H.outCollar q ∉ L) (m n : ℤ) :
    ∃ (j₁ : H.carrier → H.carrier) (j₂ : (BordismB.cylinder S.surface).carrier → H.carrier),
      (⟨H, m⟩ : ExtendedBordismB E S).IsGluing
        { ExtendedBordismB.mappingCylinder f hf with weight := n } ⟨H, m + n⟩ j₁ j₂ ∧
      j₁ '' L = φ '' L := by
  -- the gluing is `H` with the boundary read through `f`
  obtain ⟨i₁, i₂, hi, hi'⟩ : ∃ (i₁ : H.carrier → H.carrier)
      (i₂ : (BordismB.cylinder S.surface).carrier → H.carrier),
      BordismB.IsGluing (H.relabelOut f hf) (BordismB.cylinder S.surface) (H.relabelOut f hf)
        i₁ i₂ ∧ i₁ '' L = L := by
    obtain ⟨ε, hε, h⟩ := hL
    obtain ⟨i₁, i₂, hi, hi'⟩ := exists_isGluing_cylinder_of_product (H.relabelOut f hf)
      (L := L) (C := ∅) ⟨ε, hε, fun q hq => iff_of_false (h (q.1, f.symm q.2) hq) id⟩
    refine ⟨i₁, i₂, hi, ?_⟩
    rwa [show i₂ '' {w | (cylinderDiffeomorph S.surface w).2 ∈ (∅ : Set S.surface.carrier)} = ∅
      from image_empty i₂, union_empty] at hi'
  have hpull : (ExtendedBordismB.mappingCylinder (S' := S) f hf).toBordismB.pullLagrangian
      S.lagrangian = S.lagrangian :=
    (map_comap_map_outEnd_relabelIn_cylinder f hf S.lagrangian).trans hlag
  obtain ⟨ε, hε, h⟩ := hφf
  obtain ⟨β, hβ, hβL⟩ := S.isLagrangian
  refine ⟨φ ∘ i₁, φ ∘ i₂, ⟨((IsGluing.relabelOut_left_iff f hf).1 hi).of_equiv_target φ hφ
    ⟨1, one_pos, fun q _ => isEmptyElim q.2⟩ ⟨ε, hε, fun q hq => ?_⟩, β, hβ, ?_⟩, ?_⟩
  · refine (h (q.1, f.symm q.2) hq).trans ?_
    rw [f.apply_symm_apply]
  · show m + n = m + n - β.maslovIndexB _ S.lagrangian
      ((ExtendedBordismB.mappingCylinder (S' := S) f hf).toBordismB.pullLagrangian S.lagrangian)
    rw [hpull, LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right β _ hβL.1, sub_zero]
  · rw [image_comp, hi']

end FurtherTheory.TwistEigenvalue
