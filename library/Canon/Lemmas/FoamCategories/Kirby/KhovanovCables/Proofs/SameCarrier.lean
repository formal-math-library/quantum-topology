/-
Formal values of cobordisms with the same points.
-/
import Canon.Bridge.Proofs.KhRTwo.Agreement
import Canon.Bridge.Proofs.KhRTwo.Clauses.RecordClasses
import Canon.Lasagna.KhovanovTheory.Proofs.Recolour

/-!
# Cobordisms with the same points

The formal value of a cobordism does not see its orientation: on homology the values of cobordisms
with the same points agree up to one sign.  So a foam map that agrees with one of them agrees with
the others.

## Main results

* `KhRTwo.exists_sign_of_carrier_eq`: the formal values.
* `KhRTwo.Agrees.of_carrier_eq`: the foam maps.
-/

noncomputable section

open CategoryTheory FoamCat
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology
open Lasagna (DrawnRecord StateOrders)
open FurtherProofs.LasagnaAlgebra (heightMirror mirrorCobordism)

namespace KhRTwo

variable {M N : DrawnRecord} {S T : Knot.LinkCobordism M.link N.link}
  {ψ χ : drawnBracket M.frame.drawnDiagram ⟶ drawnBracket N.frame.drawnDiagram}

/-- **Cobordisms with the same points** have the same formal values on the cycles of labelled
states, up to boundaries and one sign. -/
theorem exists_sign_of_carrier_eq (h : S.carrier = T.carrier)
    (hψ : S.toSlab.IsFormalValue M.frame.toDrawing N.frame.toDrawing ((toKobUpToSign ℤ).map ψ))
    (hχ : T.toSlab.IsFormalValue M.frame.toDrawing N.frame.toDrawing ((toKobUpToSign ℤ).map χ)) :
    ∃ ε : ℤˣ, ∀ r, ∀ v ∈ heightChains ℤ M.frame.drawnDiagram.diagram r,
      khovanovDifferential ℤ M.frame.drawnDiagram.diagram v = 0 →
        formalChains ℤ ψ v - (ε : ℤ) • formalChains ℤ χ v ∈
          LinearMap.range (khovanovDifferential ℤ N.frame.drawnDiagram.diagram) := by
  let so : StateOrders := fun _ => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨α, hα⟩ := exists_sign_khMap_cycleClass (so := so) hψ
  obtain ⟨β, hβ⟩ := exists_sign_khMap_cycleClass (so := so) hχ
  obtain ⟨δ, hδ⟩ := DrawnRecord.exists_khMap_eq_smul (so := so) S T h
  refine ⟨α * δ * β, fun r v hv hd => ?_⟩
  have hcyc : ∀ φ : drawnBracket M.frame.drawnDiagram ⟶ drawnBracket N.frame.drawnDiagram,
      ∃ w, cycleStates so N r w = formalChains ℤ φ v := fun φ =>
    exists_cycleStates_eq (formalChains_mem_heightChains φ hv) (by
      have := LinearMap.congr_fun (khovanovDifferential_comp_formalChains φ) v
      rwa [LinearMap.comp_apply, LinearMap.comp_apply, hd, map_zero] at this)
  obtain ⟨z, hz⟩ := exists_cycleStates_eq (so := so) hv hd
  obtain ⟨w, hw⟩ := hcyc ψ
  obtain ⟨w', hw'⟩ := hcyc χ
  have e := hα r 1 z w (by rw [hz, hw, sub_self, smul_zero]; exact zero_mem _)
  have e' := hβ r 1 z w' (by rw [hz, hw', sub_self, smul_zero]; exact zero_mem _)
  rw [one_smul, sub_eq_zero] at e e'
  have key : cycleClass so N r (w - ((α * δ * β : ℤˣ) : ℤ) • w') = 0 := by
    have hββ : (β : ℤ) * β = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [map_sub, map_zsmul, e, e', hδ r, smul_smul, Units.val_mul, mul_assoc, hββ, mul_one,
      Units.val_mul, mul_smul]
    exact sub_self _
  rw [cycleClass_eq_zero_iff, map_sub, map_zsmul, hw, hw'] at key
  exact key

/-- **Foam maps that agree with a cobordism** agree with every other one with the same points. -/
theorem Agrees.of_carrier_eq {X Y : DrawnLink} {d : ℤ} {S T : Knot.LinkCobordism X.link Y.link}
    {F : GradedChainMap 2 X.diagram Y.diagram d} (h : Agrees S F) (hST : S.carrier = T.carrier) :
    Agrees T F := by
  obtain ⟨φ, φ', ψ, hφ, hφ', hψ, ε, m, hm, hF⟩ := h
  obtain ⟨_, V, J, χ, hV, hJ, rfl⟩ := (mirrorCobordism T).toSlab.exists_isFormalValue
    (mirrorRecord X).frame.toDrawing (mirrorRecord Y).frame.toDrawing
  have hχ : (mirrorCobordism T).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
      (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map χ) := ⟨V, J, χ, hV, hJ, rfl⟩
  obtain ⟨δ, hδ⟩ := exists_sign_of_carrier_eq (M := mirrorRecord X) (N := mirrorRecord Y)
    (congrArg (heightMirror ⁻¹' ·) hST) hψ hχ
  refine ⟨φ, φ', χ, hφ, hφ', hχ, ε * δ, m, hm, fun i x hx => ?_⟩
  convert add_mem (hF i x hx) (zsmul_mem (hδ i _ ((hφ.mem_range_iff i _).1 ⟨x, rfl⟩) hx)
    (m * ε : ℤ)) using 1
  push_cast
  module

end KhRTwo

end
