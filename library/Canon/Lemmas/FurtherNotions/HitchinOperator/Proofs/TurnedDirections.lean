/-
The turned coordinate directions of Teichmüller space.
-/
import Canon.Lemmas.FloerAnalysis.CR.MatrixSmooth
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.HolomorphicFrame

/-!
# The turned coordinate directions

The complex structures of the moduli space turn their derivatives in the coordinate directions of
Teichmüller space into combinations of these derivatives.  The coefficients are smooth functions if
no combination of the derivatives is zero.

## Main results

* `FurtherNotions.HitchinOperator.contDiff_of_sum_mul_eq`: smooth solutions of linear equations.
* `FurtherNotions.HitchinOperator.exists_turned_directions`
-/

open FurtherTheory.Faithful Matrix QuantumRep.SUn Set
open scoped ContDiff

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- **The solution of a smooth family of linear equations** is smooth when it is unique. -/
theorem contDiff_of_sum_mul_eq {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {a : ι → E → Fin N → ℝ} {b : ι → E → ℝ} {r : E → Fin N → ℝ}
    (ha : ∀ s j, ContDiff ℝ ∞ fun y => a s y j) (hb : ∀ s, ContDiff ℝ ∞ (b s))
    (h : ∀ s y, ∑ j, a s y j * r y j = b s y)
    (h0 : ∀ y (v : Fin N → ℝ), (∀ s, ∑ j, a s y j * v j = 0) → v = 0) (j : Fin N) :
    ContDiff ℝ ∞ fun y => r y j := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  have hspan : Submodule.span ℝ (range fun s => a s y) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h1 : ∀ v : Fin N → ℝ, f v = ∑ k, v k * f fun j => if k = j then 1 else 0 :=
      f.pi_apply_eq_sum_univ
    have h2 := h0 y _ fun s => (h1 (a s y)).symm.trans (hf (Submodule.subset_span ⟨s, rfl⟩))
    refine hf0 (LinearMap.ext fun v => ?_)
    rw [h1, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [congrFun h2 k, Pi.zero_apply, mul_zero]
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range fun s => a s y)
  have hk : Module.finrank ℝ (Submodule.span ℝ (range fun s => a s y)) = N := by
    rw [hspan, finrank_top, Module.finrank_fin_fun]
  choose s hs using fun k : Fin N => hf (Fin.cast hk.symm k)
  let M : E → Matrix (Fin N) (Fin N) ℝ := fun y => Matrix.of fun k j => a (s k) y j
  have hM : ∀ k j, ContDiff ℝ ∞ fun y => M y k j := fun k j => ha (s k) j
  have hd : (M y).det ≠ 0 := by
    have h1 : (M y).row = f ∘ Fin.cast hk.symm := funext hs
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1
      (h1 ▸ hli.comp _ (Fin.cast_injective _)))).ne_zero
  have h1 : ∀ y, (M y).det ≠ 0 →
      r y j = (M y).det⁻¹ * ∑ k, (M y).adjugate j k * b (s k) y := fun y hy => by
    have h2 : M y *ᵥ r y = fun k => b (s k) y := funext fun k => h (s k) y
    have h3 := congrFun (congrArg ((M y).adjugate *ᵥ ·) h2) j
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at h3
    rw [eq_inv_mul_iff_mul_eq₀ hy]
    exact h3
  have h2 := FloerAnalysis.CR.contDiff_matrix_det hM
  have h3 : ContDiff ℝ ∞ fun y => ∑ k, (M y).adjugate j k * b (s k) y := ContDiff.sum fun k _ =>
    (FloerAnalysis.CR.contDiff_matrix_adjugate hM j k).mul (hb (s k))
  refine ((h2.contDiffAt.inv hd).mul h3.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [h2.continuous.continuousAt.eventually_ne hd] with y hy using h1 y hy

variable {g n N : ℕ} {d : ZMod n}

/-- **The turned coordinate directions** of Teichmüller space depend smoothly on the point, if every
direction changes the complex structures of the moduli space. -/
theorem exists_turned_directions (Q : QuantumModuli g n d) (C : TeichmullerCoordinates g N)
    (hsep : ∀ y (v : Fin N → ℝ), v ≠ 0 → ∃ x X, ∑ i, v i • coordVariation Q C y i x X ≠ 0) :
    ∃ R : EuclideanSpace ℝ (Fin N) → Fin N → Fin N → ℝ, (∀ i j, ContDiff ℝ ∞ fun y => R y i j) ∧
      ∀ y i x X, ∑ j, R y i j • coordVariation Q C y j x X =
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) x
          (coordVariation Q C y i x X) := by
  choose R hR using fun y (i : Fin N) =>
    exists_turned_direction Q C y (EuclideanSpace.single i 1)
  have hR : ∀ y i x X, ∑ j, R y i j • coordVariation Q C y j x X =
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) x (coordVariation Q C y i x X) :=
    fun y i x X => by simpa [Pi.single_apply] using hR y i x X
  refine ⟨fun y i => R y i, fun i j => ?_, hR⟩
  have hV : ∀ i x X k, ContDiff ℝ ∞ fun y => coordVariation Q C y i x X k := fun i x X k =>
    contDiff_euclidean.1 (contDiff_coordVariation i x X) k
  refine contDiff_of_sum_mul_eq (ι := irreducibleModuli g n d ×
    EuclideanSpace ℝ (Fin (moduliDim g n)) × Fin (moduliDim g n)) (r := fun y => R y i)
    (a := fun s y j => coordVariation Q C y j s.1 s.2.1 s.2.2) (b := fun s y => ∑ k,
      coordVariation Q C y i s.1 s.2.1 k * Q.complexStructure (C.lift y)
        (C.isTeichmullerPoint_lift y) s.1 (EuclideanSpace.single k 1) s.2.2)
    (fun s j => hV j _ _ _) (fun s => ContDiff.sum fun k _ => (hV i _ _ _).mul
      (contDiff_euclidean.1 (contDiff_complexStructure_lift Q C _ _) _)) (fun s y => ?_)
    (fun y v hv => ?_) j
  · let L := (isLinearMap_complexStructure (Q := Q) (C.isTeichmullerPoint_lift y) s.1).mk'
    have h1 := congrArg L ((EuclideanSpace.basisFun (Fin (moduliDim g n)) ℝ).sum_repr
      (coordVariation Q C y i s.1 s.2.1))
    rw [map_sum] at h1
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin (moduliDim g n)) => v s.2.2)
      ((hR y i s.1 s.2.1).trans h1.symm)
    simpa [mul_comm, L] using h2
  · by_contra hne
    obtain ⟨x, X, h⟩ := hsep y v hne
    refine h (PiLp.ext fun k => ?_)
    simpa [mul_comm] using hv (x, X, k)

end FurtherNotions.HitchinOperator

end
