/-
The cylinder over an extended surface in the outgoing collar of a bordism.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.FurtherNotions.QuantumAction.Squeeze

/-!
# The cylinder in the outgoing collar

An extended bordism is the gluing of itself and the cylinder over its outgoing surface, which fills
a part of the outgoing collar.

## Main results

* `FurtherNotions.QuantumAction.exists_isGluing_cylinder_outCollar`
-/

open scoped Manifold ContDiff
open BordismB Function Set

noncomputable section

namespace FurtherNotions.QuantumAction

/-- An increasing smooth function from the line to the open unit segment is the composite of an
increasing smooth function from the line to itself and the logistic function. -/
theorem exists_sigmoid_eq {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ t, 0 < deriv h t)
    (h01 : ∀ t, h t ∈ Ioo (0 : ℝ) 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ ∀ t, Real.sigmoid (g t) = h t := by
  have h0 : ∀ t, 0 < h t := fun t => (h01 t).1
  have h1 : ∀ t, 0 < 1 - h t := fun t => sub_pos.2 (h01 t).2
  refine ⟨fun t => Real.log (h t) - Real.log (1 - h t),
    (hh.log fun t => (h0 t).ne').sub ((contDiff_const.sub hh).log fun t => (h1 t).ne'),
    fun t => ?_, fun t => ?_⟩
  · have hD : HasDerivAt h (deriv h t) t := (hh.differentiable (by simp) t).hasDerivAt
    refine lt_of_lt_of_eq ?_ ((hD.log (h0 t).ne').sub ((hD.const_sub 1).log (h1 t).ne')).deriv.symm
    rw [neg_div, sub_neg_eq_add]
    exact add_pos (div_pos (hd t) (h0 t)) (div_pos (hd t) (h1 t))
  · rw [Real.sigmoid_def, neg_sub, Real.exp_sub, Real.exp_log (h1 t), Real.exp_log (h0 t)]
    have := (h0 t).ne'
    field_simp
    ring

/-- The cylinder over an extended surface. -/
abbrev cylinder (S : ExtendedSurface) : ExtendedBordismB S S :=
  ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian

/-- **The cylinder in the outgoing collar.**  The cylinder glued behind a bordism gives the bordism
again: it fills a part of the outgoing collar below the height `ε`. -/
theorem exists_isGluing_cylinder_outCollar {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ β : ℝ → ℝ, IsCylinderReparam β ∧ W.IsGluing (cylinder S') W
      (Manifold.collarTwist (Manifold.shrunkCollar W.toBordismB.outCollar ε) σ)
      (fun w => W.toBordismB.outCollar (Manifold.halfLineMap (SmoothReparam.shrink ε)
        (Manifold.halfLineMk (1 - β (cylinderDiffeomorph S'.surface w).1)),
          (cylinderDiffeomorph S'.surface w).2)) := by
  obtain ⟨σ, β, -, hβ, hg⟩ := exists_isGluing_cylinder_shrink W.toBordismB hε
  obtain ⟨B, hB, hT⟩ := S'.isLagrangian
  refine ⟨σ, β, hβ, hg, B, hB, ?_⟩
  have hpull : (BordismB.cylinder S'.surface).pullLagrangian S'.lagrangian = S'.lagrangian :=
    map_comap_map_outEnd_cylinder _ _
  show W.weight = W.weight + 0 - B.maslovIndexB _ _
    ((BordismB.cylinder S'.surface).pullLagrangian S'.lagrangian)
  rw [hpull, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem B hT.1
    fun x _ y hy hxy => by simpa using S'.lagrangian.sub_mem hxy hy]
  ring

end FurtherNotions.QuantumAction
