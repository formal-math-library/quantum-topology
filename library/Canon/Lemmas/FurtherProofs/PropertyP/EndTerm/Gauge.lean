/-
End terms of gauge transforms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Translates
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTransform

/-!
# End terms of gauge transforms

On a product end let a perturbation be a term of the connections on the slices.  Then on each slice
its values only depend on the class of the connection on this slice.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.toFun_eq_of_gaugeTransform`: the values on a slice.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {P : Perturbation (I := I) e q} {S : SliceTerm hf q}
  {ρ : ℝ → ℝ}

/-- **The values of an end term on a slice** only depend on the class of the connection there. -/
theorem IsProductEnd.toFun_eq_of_gaugeTransform (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hP : P.IsEndTerm S τ R j ρ) {A A' : Fin 4 → M → ℍ[ℝ]} {u : M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hA' : IsConnection I q A') (hu : IsTwisted q u) {x : M} (hx : 0 < τ x)
    (hux : ∀ z, τ z = τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u z ∧ ‖u z‖ = 1 ∧
      ∀ i, A' i z = gaugeTransform e u A i z) (i : Fin 3) :
    P.toFun A' i x = (u x)⁻¹ * P.toFun A i x * u x := by
  obtain ⟨y, hy⟩ := h.exists_eq hx
  have hj : ∀ y, τ (j (τ x, y)) = τ x := fun y => h.height (τ x, y) hx
  set v : N → ℍ[ℝ] := fun y => u (j (τ x, y))
  have hv : v ∈ gaugeGroup J q := by
    refine ⟨fun y => (hux _ (hj y)).1.comp y ((h.contMDiffAt (p := (τ x, y)) hx).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)), fun y => (hux _ (hj y)).2.1, fun g y => ?_⟩
    show u (j (τ x, g • y)) * q g = _
    rw [h.smul g _ y hx, hu g, mul_assoc, inv_mul_cancel₀ (ht.ne_zero g), mul_one]
  have h1 : sliceForm R j A' (τ x) = gaugeTransform f v (sliceForm R j A (τ x)) := by
    funext i y
    have hud := (hux _ (hj y)).1.mdifferentiableAt (by simp)
    have h2 := h.isProductPart.gaugeTransform_productForm hf (p := (τ x, y)) hx hud A i.succ
    have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => u (j p)) (τ x, y) :=
      hud.comp (τ x, y) ((h.contMDiffAt hx).mdifferentiableAt (by simp))
    rw [gaugeTransform, frameDeriv_cylinderFrame_succ h3] at h2
    refine Eq.trans ?_ h2.symm
    simp only [sliceForm, productForm, (hux _ (hj y)).2.2]
  have h2 := S.toFun_gaugeTransform ht' ((h.isConnectionPath he ht ht' hA (φ := fun _ => τ x)
    contDiff_const fun _ => hx).isConnection 0) hv
  have h3 := eq_zero_of_sum_selfDualTurn (h.turn_mem y)
    (w := fun k => P.toFun A' k x - (u x)⁻¹ * P.toFun A k x * u x) fun i => by
      have h4 := hP.toFun_eq i y hA' hx
      have h5 := hP.toFun_eq i y hA hx
      rw [hy] at h4 h5
      simp only [smul_sub, Finset.sum_sub_distrib, h4, h1]
      rw [sub_eq_zero]
      have h6 : ∑ k, selfDualTurn (R y) i k • ((u x)⁻¹ * P.toFun A k x * u x) =
          (u x)⁻¹ * (∑ k, selfDualTurn (R y) i k • P.toFun A k x) * u x := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      have h7 : v y = u x := congrArg u hy
      rw [h6, h5, mul_smul_comm, smul_mul_assoc, ← h7]
      exact congrArg (ρ (τ x) • ·) (h2 i y)
  exact sub_eq_zero.1 (congrFun h3 i)

end FurtherProofs.PropertyP
