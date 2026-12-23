import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Supplements.FilledBordism.SegmentInclusion
import Canon.Lemmas.FurtherNotions.FilledBordism.EmbeddedStructure
import Canon.Lemmas.FurtherNotions.FilledBordism.SlabBasis

/-!
# Positive bases of the cylinder over a closed manifold

The cylinder is the product of an interval and the manifold, interval first.  So the direction of
the interval, followed by a positive basis of the manifold, is a positive basis of the cylinder.
-/

open Bundle Module Set Function BordismB HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {m : ℕ} (S : ClosedOrientedManifold m) (c d : ℝ)

/-- The cylinder over `S` as the part of the product of the real line and `S` between the heights
`c` and `d`. -/
def cylinderIncl (z : (cylinder S).carrier) : ℝ × S.carrier :=
  Supplements.segmentIncl c d (cylinderDiffeomorph S z)

theorem contMDiff_cylinderIncl :
    ContMDiff (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ (cylinderIncl S c d) :=
  Supplements.contMDiff_segmentIncl.comp (cylinderDiffeomorph S).contMDiff

variable {c d} (hcd : c < d)

include hcd

/-- The inclusion preserves orientation. -/
theorem preserves_cylinderIncl :
    (cylinder S).orientation.Preserves (Manifold.lineOrientation.prod S.orientation)
      (cylinderIncl S c d) := fun z =>
  (Supplements.preserves_segmentIncl S.orientation hcd _).comp
    (preserves_cylinderDiffeomorph S z)
    (Supplements.contMDiff_segmentIncl.mdifferentiableAt (by simp))
    ((cylinderDiffeomorph S).contMDiff.mdifferentiable (by simp) z)

/-- At every point of the cylinder the direction of the interval, followed by a positive basis of
`S`, is a positive basis. -/
theorem exists_basis_cylinder (z : (cylinder S).carrier)
    (e : Basis (Fin m) ℝ (TangentSpace (𝓡 m) (cylinderIncl S c d z).2))
    (he : (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      S.orientation.toFun (cylinderIncl S c d z).2) :
    ∃ b : Basis (Fin (m + 1)) ℝ (TangentSpace (𝓡∂ (m + 1)) z),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (cylinder S).orientation.toFun z ∧
      mfderiv (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) (cylinderIncl S c d) z (b 0) =
        ((1, 0) : ℝ × EuclideanSpace ℝ (Fin m)) ∧
      ∀ i : Fin m, mfderiv (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) (cylinderIncl S c d) z (b i.succ) =
        ((0, e i) : ℝ × EuclideanSpace ℝ (Fin m)) := by
  have hl : ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation =
      Manifold.lineOrientation.toFun (cylinderIncl S c d z).1 := rfl
  obtain ⟨B, hB, hB0, hBs⟩ := exists_basis_cons_prod (finrank_self ℝ) finrank_euclideanSpace_fin
    (finrank_real_prod_euclideanSpace m) (Basis.singleton (Fin 1) ℝ)
    (e : Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
  obtain ⟨A, hA, -⟩ := preserves_cylinderIncl S hcd z
  refine ⟨Basis.map (M' := TangentSpace (𝓡∂ (m + 1)) z) B A.symm,
    orientation_map_symm_of_preservesAt (finrank_real_prod_euclideanSpace m)
      (preserves_cylinderIncl S hcd z) A hA (hB.trans (congrArg₂ Orientation.prod hl he)), ?_,
    fun i => ?_⟩
  · exact (hA _).symm.trans ((congrArg A (Basis.map_apply _ _ _)).trans
      ((A.apply_symm_apply _).trans (hB0.trans (Prod.ext (Basis.singleton_apply _ _ _) rfl))))
  · exact (hA _).symm.trans ((congrArg A (Basis.map_apply _ _ _)).trans
      ((A.apply_symm_apply _).trans (hBs i)))

end FurtherNotions
