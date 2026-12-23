/-
The coordinate of the line on its tangent families.
-/
import Canon.Lemmas.Supergeometry.OddPathGlobal
import Canon.Lemmas.Supergeometry.TangentPath

/-!
# Values on the tangent families of the line

The coordinate `t` of the line pulls back to `x + θ η` along the tangent family at `x` over the
superpoint with coordinate `η`, and `η` has no torsion.
-/

noncomputable section

open Supermanifold TopologicalSpace
open scoped Manifold ContDiff

namespace FurtherTheorems.StolzTeichner

/-- The coefficient of `θ` in the coordinate of the line is the coordinate of the superpoint. -/
theorem coeff_onGlobal_tangent (x : ℝ) :
    ((OddPath.tangent x).onGlobal ⟨fun t : ℝ => t, contMDiff_id⟩).coeff = oddCoord ⊤ := by
  have e : extendZero (V := (⊤ : Opens ℝ)) (fun t => t.1) = id := funext fun t => by
    simp [extendZero, valueAt]
  change (oddPoint.restrict _).toAlgHom (deriv (extendZero fun t => t.1) x • oddCoord _) = _
  rw [e, deriv_id, one_smul]
  rfl

/-- Different multiples of the coordinate of the superpoint are different. -/
theorem smul_oddCoord_injective : Function.Injective fun c : ℝ => c • oddCoord ⊤ := by
  intro c d h
  rw [← sub_eq_zero]
  refine (smul_eq_zero.1 ((sub_smul c d (oddCoord ⊤)).trans (sub_eq_zero.2 h))).resolve_right
    fun h0 => ?_
  have h1 := congrFun (congrArg Subtype.val h0) ⟨0, ⟨⟨0, trivial⟩, trivial, rfl⟩⟩
  exact one_ne_zero (congrFun ((ExteriorAlgebra.ι_eq_zero_iff _).1 h1) 0)

/-- Different constants on the superpoint are different. -/
theorem algebraMap_oddPoint_injective :
    Function.Injective (algebraMap ℝ (oddPoint.functions ⊤)) := by
  intro c d h
  have e := congrArg (ExteriorAlgebra.algebraMapInv (R := ℝ) (M := Fin 1 → ℝ))
    (congrFun (congrArg Subtype.val h) ⟨0, ⟨⟨0, trivial⟩, trivial, rfl⟩⟩)
  exact (AlgHom.commutes _ c).symm.trans (e.trans (AlgHom.commutes _ d))

end FurtherTheorems.StolzTeichner
