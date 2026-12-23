/-
Chains of foams at zero and their split products.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.FoamCategories.CrossinglessChains

/-!
# Chains of foams

## Main results

* `FoamCat.foamChain_mem_specialPart`: the chain of a foam has the degree of its class.
* `FoamCat.foamChain_ne_zero`: it is not zero when a functional takes the value `1` on the class.
* `FoamCat.isSplitProduct_smul`: multiples of the classes of single foams multiply by their factors.
-/

open GlFoam
open scoped DirectSum TensorProduct

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {D : DrawnDiagram} {i : ℤ}

/-- The chain of a foam has the degree of its class. -/
theorem foamChain_mem_specialPart (r : {r : D.State // D.stateDegree r = i})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1)) {j : ℤ}
    (h : StateSpace.foamClass N ℤ F ∈ StateSpace.part N ℤ (D.resolution r.1) (j - D.stateShift N r.1)) :
    foamChain N k r F ∈ D.specialPart N ℤ k i j := by
  classical
  unfold foamChain
  refine Submodule.tmul_mem_baseChange_of_mem _ ⟨_, fun s _ => ?_, rfl⟩
  rw [LinearMap.single_apply]
  by_cases hs : s = r
  · subst hs
    rw [Pi.single_eq_same]
    exact h
  · rw [Pi.single_eq_of_ne hs]
    exact zero_mem _

/-- A chain on which a functional takes the value `1` stays nonzero at zero in every nontrivial
ring. -/
theorem foamChain_ne_zero [Nontrivial k] (r : {r : D.State // D.stateDegree r = i})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1))
    (φ : StateSpace N ℤ (D.resolution r.1) →ₗ[SymPoly N ℤ] SymPoly N ℤ)
    (hφ : φ (StateSpace.foamClass N ℤ F) = 1) :
    foamChain N k r F ≠ 0 := by
  classical
  let χ : SymPoly N ℤ →+* ℤ := (MvPolynomial.constantCoeff (R := ℤ) (σ := Fin N)).comp
    (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.toRingHom
  let φ' := φ.comp (LinearMap.proj (R := SymPoly N ℤ)
    (φ := fun s : {r : D.State // D.stateDegree r = i} => StateSpace N ℤ (D.resolution s.1)) r)
  unfold foamChain
  refine Crossingless.one_tmul_ne_zero k
    (QuotientAddGroup.lift _ (χ.toAddMonoidHom.comp φ'.toAddMonoidHom) fun z hz => ?_) ?_
  · refine Submodule.smul_induction_on (p := fun y => χ (φ' y) = 0) hz (fun a ha y _ => ?_)
      fun y z hy hz => ?_
    · rw [map_smul, smul_eq_mul, map_mul, show χ a = 0 from ha, zero_mul]
    · rw [map_add, map_add, hy, hz, add_zero]
  · show χ (φ' (LinearMap.single _ _ r (StateSpace.foamClass N ℤ F))) = 1
    rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, Pi.single_eq_same, hφ,
      map_one]

/-- Multiples of a class multiply as their factors do, when the foam is its own union with
itself. -/
theorem isSplitProduct_smul {D' D'' : DrawnDiagram} {i' j j' : ℤ}
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (t : {r : D''.State // D''.stateDegree r = i + i'})
    (F : FoamBetween PlaneWeb.empty (D.resolution r.1))
    (G : FoamBetween PlaneWeb.empty (D'.resolution r'.1))
    (W : FoamBetween PlaneWeb.empty (D''.resolution t.1))
    (ht : IsJointState r.1 r'.1 t.1) (hW : IsFoamUnion F G W)
    (cx : ↥(D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1))))
    (cy : ↥(D'.specialPart N ℤ k i' j' ⊓
      LinearMap.ker (D'.specialDifferential N ℤ k i' (i' + 1))))
    (cz : ↥(D''.specialPart N ℤ k (i + i') (j + j') ⊓
      LinearMap.ker (D''.specialDifferential N ℤ k (i + i') (i + i' + 1))))
    (hx : cx.1 = foamChain N k r F) (hy : cy.1 = foamChain N k r' G)
    (hz : cz.1 = foamChain N k t W) (a b : k) :
    IsSplitProduct N k
      (a • KhR.of N k D i j (Submodule.Quotient.mk cx))
      (b • KhR.of N k D' i' j' (Submodule.Quotient.mk cy))
      ((a * b) • KhR.of N k D'' (i + i') (j + j') (Submodule.Quotient.mk cz)) := by
  refine ⟨i, j, i', j', a • cx, b • cy, (a * b) • cz, 1, 1, fun _ => a, fun _ => b, fun _ => r,
    fun _ => r', fun _ _ => t, fun _ => F, fun _ => G, fun _ _ => W, fun _ _ => ⟨ht, hW⟩,
    ?_, ?_, ?_, (map_smul _ a _).symm, (map_smul _ b _).symm, (map_smul _ (a * b) _).symm⟩
  · simp [hx]
  · simp [hy]
  · simp [hz]
end FoamCat
