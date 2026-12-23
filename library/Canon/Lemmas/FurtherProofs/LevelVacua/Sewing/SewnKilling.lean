/-
The coefficients of the series sewn from a vacuum are killed by the families of smoothed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.SewnKilling
import Canon.Lemmas.FurtherProofs.LevelVacua.Germ.SewnCoefficients

/-!
# The sewn series and the functions of smoothed curves

For a vacuum of a curve at the node the coefficients of the sewn series form a formal series of
forms of the glued surface.  It pairs to zero with the relations of the families of functions of
the smoothed curves.

## Main results

* `LevelVacua.curvePairing_sewnCoeff_eq_zero`.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent FarTopology.ConformalBlocks
  ModularFunctor

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

attribute [local instance] parameterCommRing

variable {D : LevelData}

/-- Sewing elements read in modules of equal weights exchange the modes and start at degree
zero. -/
theorem map_moduleCast_exchanges {w w' v v' : D.Label} (hw : w = v) (hw' : w' = v')
    {γ : ℤ → D.module w ⊗[ℂ] D.module w'} (h : IsSewingElements D w w' γ) :
    (∀ d < 0, TensorProduct.map (moduleCast D hw).toLinearMap (moduleCast D hw').toLinearMap
      (γ d) = 0) ∧
    ∀ n d x, (modeMap (D.rep v) n x).rTensor (D.module v')
        (TensorProduct.map (moduleCast D hw).toLinearMap (moduleCast D hw').toLinearMap
          (γ (d + n))) +
      (modeMap (D.rep v') (-n) x).lTensor (D.module v)
        (TensorProduct.map (moduleCast D hw).toLinearMap (moduleCast D hw').toLinearMap
          (γ d)) = 0 := by
  subst hw hw'
  simp only [moduleCast, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_coe,
    id_eq]
  exact ⟨h.1, h.2.2.2⟩

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ} [DecidableEq (PointIndex S' m)]

/-- **The sewn series is killed by the functions of the smoothed curves.**  The formal series of
the coefficients sewn from a vacuum pairs to zero with the relations of the families. -/
theorem curvePairing_sewnCoeff_eq_zero (G : S.Glueing p q g S') (γ : SewingFamily D)
    (hγ : ∀ a, IsSewingElements D a (LabelSet.dual a) (γ a)) (l : S'.points → D.Label) (μ : D.Label)
    (c : PointedCurve S m) {r s r₀ : ℝ}
    (hr : IsDiscRadius (c.insertion.reindex (branchPointEquiv G)) r) (hs : 0 ≤ s) (hr₀ : 0 < r₀)
    (hr₀s : r₀ * s < 1) {Ψ : Module.Dual ℂ (StateSpace D (G.label l μ) m)}
    (hΨ : Ψ ∈ vacua D c (G.label l μ)) {F : StateSpace D l m →ₗ[ℂ] PowerSeries ℂ}
    (hF : ∀ w (d : ℕ), PowerSeries.coeff d (F w) = sewnCoeff G γ l μ d Ψ w) :
    ∀ f ∈ nodalFamilies (c.insertion.reindex (branchPointEquiv G)) r s r₀, ∀ x v,
      curvePairing (taylorHom hr₀) F
        (familyAction (ι := PointIndex S' m) (ρ := fun i : PointIndex S' m => D.rep
            (pointWeight D l i))
          (fun _ => D.isSmoothModule_rep _) x f (constCurve _ v)) = 0 := by
  obtain ⟨hneg, hsew⟩ := map_moduleCast_exchanges (branchWeight_some_none (m := m) G l μ).symm
    (branchWeight_none (m := m) G l μ).symm (hγ μ)
  have hφ := mem_dualAnnihilator_conformalRelations_congr
    (H := fun j => D.module (branchWeight (m := m) G l μ j)) _ inferInstance _ _
    (branchValue_mem G c l μ hΨ)
  have key := @fun F' => curvePairing_branchForm_eq_zero
    (H := fun j => D.module (branchWeight (m := m) G l μ j))
    (W := fun i : PointIndex S' m => D.module (pointWeight D l i))
    (e := fun i => moduleCast D (branchWeight_some_some G l μ i))
    (τ := fun i : PointIndex S' m => D.rep (pointWeight D l i))
    (ρ := fun j => D.rep (branchWeight (m := m) G l μ j))
    (fun _ => D.isSmoothModule_rep _)
    (fun i => moduleCast_apply_rep (branchWeight_some_some G l μ i)) hφ
    (D.isSmoothModule_rep _) (D.isSmoothModule_rep _) hneg hsew hr hs hr₀ hr₀s (F := F')
  refine key F fun v d => (hF v d).trans ?_
  rw [sewnCoeff]
  congr!

end LevelVacua

end
