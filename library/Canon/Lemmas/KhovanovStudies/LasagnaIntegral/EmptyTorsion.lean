/-
The class of the empty foam has no torsion.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.EmptyClass

/-!
# The class of the empty foam has no torsion

A functional takes the value `1` on the chain of the empty foam, and the empty diagram has no
differentials, so over every commutative ring only zero annihilates the class of the empty foam.

## Main results

* `KhovanovStudies.LasagnaIntegral.smul_emptyUnit_eq_zero`
-/

open GlFoam GlFoam.Witness FoamCat
open FurtherProofs.SplitProduct (cycles classOf mk_smul)
open KhovanovStudies.LasagnaAlgebra (emptyState emptyStateFoam emptyFoamInto_spec emptyCycle emptyUnit
  classOf_smul)
open scoped TensorProduct DirectSum

noncomputable section

namespace KhovanovStudies.LasagnaIntegral

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {D : DrawnDiagram} {i : ℤ}

/-- A chain on which a functional takes the value `1` is annihilated by zero alone. -/
theorem smul_foamChain_eq_zero (r : {r : D.State // D.stateDegree r = i})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1))
    (φ : StateSpace N ℤ (D.resolution r.1) →ₗ[SymPoly N ℤ] SymPoly N ℤ)
    (hφ : φ (StateSpace.foamClass N ℤ F) = 1) {a : k} (h : a • foamChain N k r F = 0) : a = 0 := by
  classical
  let χ : SymPoly N ℤ →+* ℤ := (MvPolynomial.constantCoeff (R := ℤ) (σ := Fin N)).comp
    (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.toRingHom
  let φ' := φ.comp (LinearMap.proj (R := SymPoly N ℤ)
    (φ := fun s : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution s.1)) r)
  let ψ : D.ReducedChain N ℤ i →+ ℤ := QuotientAddGroup.lift _
    (χ.toAddMonoidHom.comp φ'.toAddMonoidHom) fun z hz => by
      refine Submodule.smul_induction_on (p := fun y => χ (φ' y) = 0) hz (fun b hb y _ => ?_)
        fun y z hy hz => ?_
      · rw [map_smul, smul_eq_mul, map_mul, show χ b = 0 from hb, zero_mul]
      · rw [map_add, map_add, hy, hz, add_zero]
  have h' := congrArg (fun t => TensorProduct.AlgebraTensorModule.rid ℤ k k
    (ψ.toIntLinearMap.baseChange k t)) h
  have h1 : ψ (Submodule.Quotient.mk (LinearMap.single (SymPoly N ℤ)
      (fun s : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution s.1)) r
      (StateSpace.foamClass N ℤ F))) = 1 := by
    show χ (φ' (LinearMap.single _ _ r (StateSpace.foamClass N ℤ F))) = 1
    rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, Pi.single_eq_same, hφ,
      map_one]
  rw [LinearMap.single_apply] at h1
  simpa [foamChain, TensorProduct.smul_tmul', h1] using h'

/-- **Zero alone annihilates the class of the empty foam.** -/
theorem smul_emptyUnit_eq_zero {a : k} (h : a • emptyUnit N k = 0) : a = 0 := by
  obtain ⟨-, -, φ, hφ, -, -⟩ :=
    emptyFoamInto_spec (N := N) (Crossingless.emptyDiagram_resolution emptyState.1)
  rw [emptyUnit, ← classOf_smul] at h
  have h1 : (Submodule.Quotient.mk (a • emptyCycle N k) :
      (emptyDiagram.specialHomology N ℤ k 0 0 : Type)) = 0 :=
    KhR.of_injective 0 0 (h.trans (map_zero _).symm)
  obtain ⟨w, -, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
  rw [Crossingless.specialDifferential_of_crossingless N ℤ emptyDiagram k rfl,
    LinearMap.zero_apply] at hw
  exact smul_foamChain_eq_zero emptyState emptyStateFoam φ hφ hw.symm

end KhovanovStudies.LasagnaIntegral

end
