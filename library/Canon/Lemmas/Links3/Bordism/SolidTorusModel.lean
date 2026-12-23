/-
The half-space of dimension three as the product of the half-line and two lines.
-/
import Canon.Manifold.ModelChange
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Two model spaces for 3-manifolds with boundary a product of two circles

The half-space `{x ∈ ℝ³ | 0 ≤ x 0}` is the product `[0, ∞) × (ℝ × ℝ)`, with the coordinates in the
same order.

## Main definitions and results

* `Published3.Links.halfSpaceThree`: the homeomorphism of model spaces.
* `Published3.Links.contMDiffOn_halfSpaceThree`, `Published3.Links.contMDiffOn_halfSpaceThree_symm`:
  it is smooth in both directions.
* `Published3.Links.OverHalfLine`: a 3-manifold with boundary, with its charts read in the product.
-/

open scoped Manifold ContDiff
open Manifold Set

noncomputable section

namespace Published3.Links

/-- The half-space of dimension three as the product `[0, ∞) × (ℝ × ℝ)`, with the coordinates in the
same order. -/
def halfSpaceThree : EuclideanHalfSpace 3 ≃ₜ
    ModelProd (EuclideanHalfSpace 1)
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) where
  toFun z := (⟨WithLp.toLp 2 fun _ => z.val 0, z.property⟩,
    (WithLp.toLp 2 fun _ => z.val 1, WithLp.toLp 2 fun _ => z.val 2))
  invFun p := ⟨WithLp.toLp 2 ![p.1.val 0, p.2.1 0, p.2.2 0], p.1.property⟩
  left_inv z := Subtype.ext (by ext i; fin_cases i <;> rfl)
  right_inv p := Prod.ext (Subtype.ext (by ext i; rw [Subsingleton.elim i 0]; rfl))
    (Prod.ext (by ext i; rw [Subsingleton.elim i 0]; rfl)
      (by ext i; rw [Subsingleton.elim i 0]; rfl))
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
        (continuous_subtype_val.comp continuous_fst)
    · exact (PiLp.continuous_apply 2 _ (0 : Fin 1)).comp (continuous_fst.comp continuous_snd)
    · exact (PiLp.continuous_apply 2 _ (0 : Fin 1)).comp (continuous_snd.comp continuous_snd)

/-- The identification of the half-space with the product is smooth. -/
theorem contMDiffOn_halfSpaceThree (k : WithTop ℕ∞) (s : Set (EuclideanHalfSpace 3)) :
    ContMDiffOn (𝓡∂ 3) ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) k halfSpaceThree s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun z : EuclideanSpace ℝ (Fin 3) =>
      ((WithLp.toLp 2 fun _ => z 0 : EuclideanSpace ℝ (Fin 1)),
        ((WithLp.toLp 2 fun _ => z 1 : EuclideanSpace ℝ (Fin 1)),
          (WithLp.toLp 2 fun _ => z 2 : EuclideanSpace ℝ (Fin 1)))))
    halfSpaceThree.continuous.continuousOn ?_ (subset_univ _) fun _ _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_))
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2

/-- The identification of the product with the half-space is smooth. -/
theorem contMDiffOn_halfSpaceThree_symm (k : WithTop ℕ∞)
    (s : Set (ModelProd (EuclideanHalfSpace 1)
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) :
    ContMDiffOn ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) (𝓡∂ 3) k halfSpaceThree.symm s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : EuclideanSpace ℝ (Fin 1) ×
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =>
      (WithLp.toLp 2 ![p.1 0, p.2.1 0, p.2.2 0] : EuclideanSpace ℝ (Fin 3)))
    halfSpaceThree.symm.continuous.continuousOn ?_ (subset_univ _) fun _ _ => rfl
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  fin_cases i
  · exact (contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp contDiff_fst
  · exact (contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp (contDiff_fst.comp contDiff_snd)
  · exact (contDiff_piLp_apply 2 (i := (0 : Fin 1))).comp (contDiff_snd.comp contDiff_snd)

/-- The identification of model spaces is defined everywhere, so it applies to every chart. -/
theorem chartAt_mem_source_halfSpaceThree (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (x : M) :
    chartAt (EuclideanHalfSpace 3) x x ∈ halfSpaceThree.toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A 3-manifold `M` with boundary, with its charts read in `[0, ∞) × (ℝ × ℝ)`. -/
abbrev OverHalfLine (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] :
    Type _ :=
  ModelChange halfSpaceThree.toOpenPartialHomeomorph M (chartAt_mem_source_halfSpaceThree M)

namespace OverHalfLine

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

instance : IsManifold ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) ∞ (OverHalfLine M) :=
  ModelChange.isManifold (𝓡∂ 3) _ (contMDiffOn_halfSpaceThree ∞ _)
    (contMDiffOn_halfSpaceThree_symm ∞ _) _ _

/-- The identity of `M`, as a diffeomorphism. -/
def diffeomorph : M ≃ₘ^∞⟮𝓡∂ 3, (𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))⟯ OverHalfLine M :=
  ModelChange.diffeomorph (𝓡∂ 3) _ (contMDiffOn_halfSpaceThree ∞ _)
    (contMDiffOn_halfSpaceThree_symm ∞ _) _ _

/-- The boundary is the same. -/
theorem boundary_eq : ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))).boundary (OverHalfLine M) =
    ModelChange.equiv _ M _ '' (𝓡∂ 3).boundary M :=
  ModelChange.boundary_eq (contMDiffOn_halfSpaceThree ∞ _) (contMDiffOn_halfSpaceThree_symm ∞ _)
    (by simp) _ _

end OverHalfLine

end Published3.Links
