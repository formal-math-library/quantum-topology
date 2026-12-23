/-
The thickened surface as the interior of the cylinder.
-/
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Skein.BigonCharts
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The thickened surface in the cylinder

The thickened surface `Σ × ℝ` is carried onto the interior of the cylinder `[0, 1] × Σ` by the
map `(x, t) ↦ (σ(t), x)`, where `σ` is the logistic function, an increasing diffeomorphism from
the line to the open segment.  As `Σ` has dimension two, exchanging the factors preserves the
orientation.

## Main definitions

* `FurtherNotions.QuantumAction.squeeze S`: this map.

## Main results

* `FurtherNotions.QuantumAction.preserves_squeeze`: it preserves the orientation.
-/

open scoped Manifold ContDiff
open BordismB Function Set

noncomputable section

namespace FurtherNotions.QuantumAction

variable (S : ClosedOrientedManifold 2)

/-- The map `(x, t) ↦ (σ(t), x)` from the thickened surface to the cylinder over the surface, `σ`
being the logistic function. -/
def squeeze (q : S.carrier × ℝ) : (BordismB.cylinder S).carrier :=
  (cylinderDiffeomorph S).symm (projIcc 0 1 zero_le_one (Real.sigmoid q.2), q.1)

/-- The logistic function has values in the open unit segment. -/
theorem sigmoid_mem_Ioo (t : ℝ) : Real.sigmoid t ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩

/-- The derivative of the logistic function is positive. -/
theorem deriv_sigmoid_pos (t : ℝ) : 0 < deriv Real.sigmoid t := by
  rw [Real.deriv_sigmoid]
  exact mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))

/-- The logistic function is a smooth map to the unit segment. -/
theorem contMDiff_projIcc_sigmoid :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.sigmoid t) :=
  (contMDiffOn_projIcc (x := 0) (y := 1)).comp_contMDiff
    (contDiff_sigmoid.of_le le_top).contMDiff fun t => Ioo_subset_Icc_self (sigmoid_mem_Ioo t)

/-- The embedding of the thickened surface into the cylinder is smooth. -/
theorem contMDiff_squeeze : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ (squeeze S) :=
  (cylinderDiffeomorph S).symm.contMDiff.comp
    ((contMDiff_projIcc_sigmoid.comp contMDiff_snd).prodMk contMDiff_fst)

/-- The embedding of the thickened surface into the cylinder is injective. -/
theorem injective_squeeze : Injective (squeeze S) := by
  intro q q' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj ((cylinderDiffeomorph S).symm.injective h)
  have h3 := congrArg Subtype.val h1
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self (sigmoid_mem_Ioo _)),
    projIcc_of_mem _ (Ioo_subset_Icc_self (sigmoid_mem_Ioo _))] at h3
  exact Prod.ext h2 (Real.sigmoid_injective h3)

/-- The embedding of the thickened surface into the cylinder preserves the orientation. -/
theorem preserves_squeeze : (Skein.thickenedOrientation S.orientation).Preserves
    (BordismB.cylinder S).orientation (squeeze S) := by
  have h1 : (S.orientation.prod Manifold3.realLine).Preserves
      (S.orientation.prod (Manifold.Orientation.icc 0 1))
      (Prod.map id fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.sigmoid t)) :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _)
      (Skein.Bigon.preserves_projIcc_comp (contDiff_sigmoid.of_le le_top) sigmoid_mem_Ioo
        deriv_sigmoid_pos)
      mdifferentiable_id (contMDiff_projIcc_sigmoid.mdifferentiable (by simp))
  have h2 : (S.orientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      ((Manifold.Orientation.icc 0 1).prod S.orientation) Prod.swap :=
    Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simp)
  have hd : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡∂ 1)) ∞
      (Prod.map (id : S.carrier → S.carrier)
        fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.sigmoid t)) :=
    contMDiff_id.prodMap contMDiff_projIcc_sigmoid
  have hs : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (Prod.swap : S.carrier × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 × S.carrier) :=
    contMDiff_snd.prodMk contMDiff_fst
  exact fun q => Manifold.Orientation.PreservesAt.comp (g := (cylinderDiffeomorph S).symm)
    (preserves_cylinderDiffeomorph_symm S _)
    (Manifold.Orientation.PreservesAt.comp (h2 _) (h1 q) (hs.mdifferentiable (by simp) _)
      (hd.mdifferentiable (by simp) q))
    ((cylinderDiffeomorph S).symm.mdifferentiable (by simp) _)
    ((hs.comp hd).mdifferentiable (by simp) q)

end FurtherNotions.QuantumAction
