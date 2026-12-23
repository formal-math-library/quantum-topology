/-
The derivative of the residues at all vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.GraphFibres
import Canon.Lemmas.GromovWitten.BehrendFantechi.ResidueDerivative
import Canon.Lemmas.GromovWitten.BehrendFantechi.SideLimit
import Canon.Lemmas.GromovWitten.BehrendFantechi.VertexVectors

/-!
# The derivative of the chart of the residues

The chart of the residues at a fixed stable map has the vectors at its vertices as deformations,
and linear forms on the differentials of the curves there as obstructions.  The derivative of its
section is the family of the derivatives of the residues at the vertices.

## Main definitions

* `GromovWitten.FixedMaps.residueVectors`: the derivative as a homomorphism.

## Main results

* `GromovWitten.FixedMaps.tendsto_residueVectors`: it is the derivative of the section.
-/

open Filter Topology StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open scoped Nat

noncomputable section

namespace GromovWitten.FixedMaps

open CurveBundle

variable {g d a b e : ℕ} {hd : 0 < d} {Γ : FixedGraph g d 0 a b e}
  {ρ : ∀ v, (graphVertex hd Γ v).FibreResidue}
  {δ : ∀ v C, (graphVertex hd Γ v).bundle.fibre C →ₗ[ℂ]
    ((hodgeBundle (Γ.genus v) (numPoints Γ ![] v)).dual.power (d !)).fibre C}
  (hδ : ∀ v, (ρ v).IsDerivative (δ v))

/-- **The derivative of the residues** at all vertices. -/
def residueVectors :
    (vertexVectors (vertexAction hd Γ)).Hom (vertexVectors (vertexFormAction Γ)) :=
  vertexHom _ _ δ (fun v C _ => (hδ v).apply_eq _ _ ((ρ v).dilate_toFun C _))
    (fun v _ _ => (hδ v).map) fun v => (hδ v).tendsToVector

/-- **It is the derivative of the section** of the chart of the residues. -/
theorem tendsto_residueVectors (D : AssembledMap Γ ![])
    (x : (deformationFibres hd Γ).bundle.fibre D.part) :
    Tendsto (fun z : ℂ => (residueObstructionChart hd Γ).obstructions.unweighted.scale z⁻¹
      ((residueObstructionChart hd Γ).toFun ((deformationFibres hd Γ).toTotal (.mk (z • x)))))
        (𝓝[≠] 0) (𝓝 ((obstructionFibres hd Γ).toTotal
          (.mk ((residueVectors hδ).ofSides.toSides D x)))) := by
  set y := sidesEquiv (vertexAction hd Γ) D.part x
  have h1 (z : ℂ) : (residueObstructionChart hd Γ).toFun
      ((deformationFibres hd Γ).toTotal (.mk (z • x))) =
        sidesMap (fun v => (graphVertex hd Γ v).weight_pos)
          (fun _ _ => Nat.mul_pos d.factorial_pos one_pos) (two_lt_numPoints Γ ![])
          (fun v => (ρ v).total (two_lt_numPoints Γ ![] v))
            (sidesTotal _ _ _ fun v => .mk (z • y v)) :=
    (VertexChart.sideResidue_eq_sidesMap ρ _ _ _).trans (congrArg (sidesMap _ _ _ _)
      (congrArg (sidesTotal _ _ _) (funext fun v => congrArg Total.mk
        (congrFun (map_smul (sidesEquiv (vertexAction hd Γ) D.part) z x) v))))
  have h2 : (obstructionFibres hd Γ).toTotal (.mk ((residueVectors hδ).ofSides.toSides D x)) =
      sidesTotal _ _ _ fun v => .mk (δ v _ (y v)) :=
    congrArg (sidesTotal _ _ _) (funext fun v => congrArg Total.mk
      (congrFun ((sidesEquiv (vertexFormAction Γ) D.part).apply_symm_apply _) v))
  simp only [h1, h2]
  exact tendsto_scale_sidesMap _ _ _ (fun v => (ρ v).toFibreMap) fun v => (hδ v).tendsto (y v)

end GromovWitten.FixedMaps
