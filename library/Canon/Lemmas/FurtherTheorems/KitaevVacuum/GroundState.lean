import Canon.Lemmas.Quantum.KitaevMapSpectrum
import Canon.FurtherTheorems.KitaevVacuum

/-!
# The ground state of the quantum double model grown from the vacuum: first properties

The vector `ξ₀ = ∏_v A_v |e⟩` is fixed by all the terms of the Hamiltonian, is constant on the pure
gauge labellings, vanishes elsewhere and has coefficients with the sum `1`.

## Main results

* `FurtherTheorems.KitaevVacuum.groundState_mem_groundSpace`: it is a ground vector.
* `FurtherTheorems.KitaevVacuum.groundState_apply_of_isPureGauge`,
  `FurtherTheorems.KitaevVacuum.groundState_apply_of_not_isPureGauge`: its coefficients.
* `FurtherTheorems.KitaevVacuum.sum_groundState`: the sum of its coefficients.
-/

namespace FurtherTheorems.KitaevVacuum

open CombinatorialMapB Quantum Quantum.GaugeCut

variable {D V E F : Type*} [Finite D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (M : CombinatorialMapB D V E F) (o : {dir : E → D // ∀ e, M.edge (dir e) = e})
  {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Every vertex term fixes `ξ₀`. -/
theorem quantumDoubleVertexTerm_groundState (v : V) :
    M.quantumDoubleVertexTerm o G v (groundState M o G) = groundState M o G := by
  have h := Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ v)
    (M.quantumDoubleVertexTerm o G) (fun v _ w _ _ => M.commute_quantumDoubleVertexTerm o v w)
  have h' : M.quantumDoubleVertexTerm o G v * Finset.univ.noncommProd (M.quantumDoubleVertexTerm o G)
      (fun v _ w _ _ => M.commute_quantumDoubleVertexTerm o v w) =
      Finset.univ.noncommProd (M.quantumDoubleVertexTerm o G)
        (fun v _ w _ _ => M.commute_quantumDoubleVertexTerm o v w) := by
    rw [← h, ← mul_assoc, quantumDoubleVertexTerm_mul_self]
  exact congrArg (fun T : EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G) =>
    T (EuclideanSpace.single 1 1)) h'

/-- The coefficients of `ξ₀` at the pure gauge labellings are equal. -/
theorem groundState_apply_of_isPureGauge {x : E → G}
    (hx : IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x) :
    (groundState M o G).ofLp x = (groundState M o G).ofLp 1 :=
  apply_eq_of_isPureGauge _ _ _ (fun g y => invariant_gauge _ _ (groundState M o G).ofLp
    (fun v h z => (M.quantumDoubleVertexTerm_apply_eq_self_iff o v _).1
      (quantumDoubleVertexTerm_groundState M o v) h z) g y) hx

/-- The coefficients of `ξ₀` at the other labellings vanish. -/
theorem groundState_apply_of_not_isPureGauge {x : E → G}
    (hx : ¬IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x) :
    (groundState M o G).ofLp x = 0 := by
  let P : (EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G)) → Prop := fun T =>
    ∀ φ, (∀ x, ¬IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x →
        φ.ofLp x = 0) →
      ∀ x, ¬IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x →
        (T φ).ofLp x = 0
  have hP : P (Finset.univ.noncommProd (M.quantumDoubleVertexTerm o G)
      (fun v _ w _ _ => M.commute_quantumDoubleVertexTerm o v w)) := by
    refine Finset.noncommProd_induction _ _ _ P (fun S T hS hT φ hφ => hS _ (hT φ hφ))
      (fun φ hφ => hφ) fun v _ φ hφ x hx => ?_
    rw [quantumDoubleVertexTerm_apply, Finset.sum_eq_zero, mul_zero]
    refine fun g _ => hφ _ fun hp => hx ?_
    have h' := hp.gauge (Pi.mulSingle v g)⁻¹
    rwa [gauge_gauge, inv_mul_cancel, show GaugeCut.gauge _ _ (1 : V → G) x = x from
      funext fun e => by simp [GaugeCut.gauge]] at h'
  refine hP _ (fun y hy => ?_) x hx
  rw [PiLp.single_apply, if_neg]
  rintro rfl
  exact hy ⟨1, fun e => by simp⟩

/-- The coefficients of `ξ₀` have the sum `1`. -/
theorem sum_groundState : ∑ x, (groundState M o G).ofLp x = 1 := by
  let P : (EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G)) → Prop := fun T =>
    ∀ φ, ∑ x, (T φ).ofLp x = ∑ x, φ.ofLp x
  have hP : P (Finset.univ.noncommProd (M.quantumDoubleVertexTerm o G)
      (fun v _ w _ _ => M.commute_quantumDoubleVertexTerm o v w)) := by
    refine Finset.noncommProd_induction _ _ _ P (fun S T hS hT φ => (hS _).trans (hT φ))
      (fun φ => rfl) fun v _ φ => ?_
    simp only [quantumDoubleVertexTerm_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hg : ∀ g : G, ∑ y : E → G, φ.ofLp (GaugeCut.gauge (fun e => M.vert (o.1 e))
        (fun e => M.vert (M.flip (o.1 e))) (Pi.mulSingle v g) y) = ∑ x, φ.ofLp x := fun g =>
      Fintype.sum_bijective _ ⟨fun y z h => funext fun e => by simpa [GaugeCut.gauge] using congrFun h e,
        fun y => ⟨GaugeCut.gauge _ _ (Pi.mulSingle v g)⁻¹ y, by
          rw [gauge_gauge, mul_inv_cancel]
          exact funext fun e => by simp [GaugeCut.gauge]⟩⟩ _ _ fun _ => rfl
    rw [Finset.sum_congr rfl fun g _ => hg g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  refine (hP _).trans ?_
  simp

/-- `ξ₀` is not zero. -/
theorem groundState_ne_zero : groundState M o G ≠ 0 := fun h => by
  simpa [h] using sum_groundState M o (G := G)

variable [DecidableEq D] [Fintype F]

/-- `ξ₀` is a ground vector, on every surface. -/
theorem groundState_mem_groundSpace :
    groundState M o G ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G) :=
  (M.mem_groundSpace_quantumDouble_iff_fixed o _).2
    ⟨quantumDoubleVertexTerm_groundState M o, fun f =>
      (M.quantumDoubleFaceTerm_apply_eq_self_iff o f _).2 fun _ ⟨d, _, hd⟩ =>
        groundState_apply_of_not_isPureGauge M o fun hp =>
          hd (M.faceHolonomy_eq_one_of_isPureGauge o hp d)⟩

end FurtherTheorems.KitaevVacuum
