/-
The products of formula (27) for the conjugate structure and under maps of the coefficients.
-/
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.HeegaardFloer.Reversal.Restriction
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ConjugateSquare
import Canon.FurtherNotions.QuadraticCorrection

/-!
# Products under conjugation and division

The conjugate of a complex spin structure has the opposite Chern class.  A map of the coefficients
`ℂ/aℤ → ℂ/bℤ` induced by the multiplication by a number multiplies the lifts by this number.

## Main results

* `FurtherNotions.HasSurgeryProducts.conj`
* `FurtherNotions.HasSurgeryProducts.map`
-/

open scoped Manifold ContDiff
open AlgebraicTopology Metric

noncomputable section

namespace FurtherNotions.HasSurgeryProducts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {σ : SmoothEulerStructure (𝓡 3) M}
  {a p r : ℂ} {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}

/-- Conjugation changes the sign of the product with the Chern class. -/
protected theorem conj [TopologicalSpace.MetrizableSpace M] (h : HasSurgeryProducts o σ u p r) :
    HasSurgeryProducts o σ.conj u p (-r) := by
  obtain ⟨n, L, W, _, _, _, oW, j, S, c, x, z, hW, hj, hσ, hc, hx, hz, hp, rfl⟩ := h
  refine ⟨n, L, W, _, _, _, oW, j, S.conjugate, -c, x, z, hW, hj, ?_, hc.conjugate, hx, hz, hp, ?_⟩
  · have := hσ.conjugate.neg
    rwa [Manifold.Orientation.neg_neg] at this
  · rw [show (fun s => (((-c).1 s : ℤ) : ℂ)) = -fun s => ((c.1 s : ℤ) : ℂ) from
      funext fun s => Int.cast_neg _, map_neg, linearCombination_neg_cochain]

/-- The products of the image `u'` of a class under the map `ℂ/aℤ → ℂ/bℤ` that multiplies by `k`
are `k² p` and `k r`. -/
theorem map {b k : ℂ} {f : ℂ ⧸ AddSubgroup.zmultiples a →+ ℂ ⧸ AddSubgroup.zmultiples b}
    (hf : ∀ t : ℂ, f t = ((k * t : ℂ) : ℂ ⧸ AddSubgroup.zmultiples b))
    {u' : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples b) 1}
    (hu : ∀ (x : M) (γ : Path x x),
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples b) γ u' =
        f (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples a) γ u))
    (h : HasSurgeryProducts o σ u p r) : HasSurgeryProducts o σ u' (k ^ 2 * p) (k * r) := by
  obtain ⟨n, L, W, _, _, _, oW, j, S, c, x, z, hW, hj, hσ, hc, hx, hz, rfl, rfl⟩ := h
  obtain ⟨g, v, hg, rfl, hx⟩ := hx
  have hcob : ∀ {X : Type} [TopologicalSpace X]
      (φ : singularCochain X (ℂ ⧸ AddSubgroup.zmultiples a) 1),
      singularCoboundary ℤ X _ 1 (fun s => f (φ s)) = fun s => f (singularCoboundary ℤ X _ 1 φ s) :=
    fun φ => singularCoboundary_comp_addMonoidHom_ringChange ℤ ℤ f φ
  let v' : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples b) 1 :=
    ⟨fun s => f (v.1 s), mem_singularCocycles_iff.2 (by
      rw [hcob, mem_singularCocycles_iff.1 v.2]
      exact funext fun _ => map_zero f)⟩
  refine ⟨n, L, W, _, _, _, oW, j, S, c, k • x, z, hW, hj, hσ, hc,
    ⟨fun s => f (g s), v', ?_, ?_, ?_⟩, hz, ?_, ?_⟩
  · exact funext fun s => congrArg f (congrFun hg s)
  · exact sub_eq_zero.1 (singularCohomologyB.eq_zero_of_forall_evalLoop_eq_zero ℤ M _ _ fun y γ =>
      (map_sub _ _ u').trans (sub_eq_zero.2 (hu y γ).symm))
  · intro s
    rw [hcob]
    exact (congrArg f (hx s)).trans (hf _)
  · show _ = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 (k • x.1) (k • x.1)) z
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, linearCombination_smul_cochain,
      smul_eq_mul, sq]
  · show _ = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 (k • x.1) _) z
    rw [map_smul, LinearMap.smul_apply, linearCombination_smul_cochain, smul_eq_mul]

end FurtherNotions.HasSurgeryProducts

end
