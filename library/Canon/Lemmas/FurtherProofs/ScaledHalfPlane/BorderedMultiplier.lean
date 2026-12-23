/-
Bordered operators in another frame.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Bordered
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.MultiplierEquiv
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Regularity

/-!
# Bordered operators and multipliers

A complex linear multiplier with an inverse carries a bordered operator to another one.  If the
first is invertible, so is the second.

## Main results

* `ScaledHalfPlane.BorderedOperator.IsInvertible.of_multiplier`: the second operator.
-/

open MeasureTheory Set
open scoped ContDiff
open KnotContact (upperHalf)
open FloerAnalysis (GLUA.IsBoundedField)

noncomputable section

namespace ScaledHalfPlane.BorderedOperator

/-- **Another frame.**  The multiplier `m` carries the operator with the term `B`, the boundary
condition `F`, the right-hand sides `ψ` and the equations `f` to the second operator. -/
theorem IsInvertible.of_multiplier {d : ℕ} {U U' Q : Type*} [Fintype U] [Fintype U'] [Fintype Q]
    {X : Finset ℂ} {w : ℂ → ℝ} {F F' : ℝ → Submodule ℝ (Fin d → ℂ)}
    {B B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {ψ : U → ℂ → Fin d → ℂ} {ψ' : U' → ℂ → Fin d → ℂ}
    {f f' : Q → ℂ →₀ ((Fin d → ℂ) →L[ℝ] ℝ)} {M : ℝ}
    (h : (⟨X, w, F, B, ψ, f⟩ : BorderedOperator d U Q).IsInvertible M) (hX : IsMarking X) {C : ℝ}
    (hw : IsWeight X C w) {m m' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {c c' : ℝ}
    (hm : IsMultiplier X w F X w F' c m) (hm' : IsMultiplier X w F' X w F c' m')
    (hmm : ∀ z ∈ upperHalf \ X, (m' z).comp (m z) = .id ℝ _ ∧ (m z).comp (m' z) = .id ℝ _)
    (hB : GLUA.IsBoundedField (area X w) (symbol X B))
    (hB' : GLUA.IsBoundedField (area X w) (symbol X B'))
    (hBB : ∀ z ∈ upperHalf \ X, ∀ v, m z (Complex.I • v) = Complex.I • m z v ∧
      fderivWithin ℝ m upperHalf z 1 v + Complex.I • fderivWithin ℝ m upperHalf z Complex.I v +
        B' z (m z v) = m z (B z v))
    (σ : U' ≃ U) (hψ : ∀ j, ∀ z ∈ upperHalf \ X, ψ' j z = m z (ψ (σ j) z))
    (hf : ∀ i (v : ℂ → Fin d → ℂ),
      ((f i).sum fun z ℓ => ℓ (m' z (v z))) = (f' i).sum fun z ℓ => ℓ (v z)) :
    ∃ M', (⟨X, w, F', B', ψ', f'⟩ : BorderedOperator d U' Q).IsInvertible M' := by
  obtain ⟨e, -, h1, h2⟩ := h
  obtain ⟨S, N, hS, hN, hSN⟩ := exists_multiplierEquiv hX hw hm hm' hmm
  let R : (U' → ℝ) ≃L[ℝ] (U → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ σ.symm).toContinuousLinearEquiv
  have hR (y : U' → ℝ) (j : U') : R y (σ j) = y j := congrArg y (σ.symm_apply_apply j)
  let E := ((S.symm.prodCongr R).trans e).trans (N.prodCongr (.refl ℝ (Q → ℝ)))
  refine ⟨_, E, le_rfl, fun x => ?_, fun v hv ξ hξ y i => ?_⟩
  · have h3 := hSN B B' hB hB' hBB (S.symm x.1)
    rw [S.apply_symm_apply] at h3
    filter_upwards [hN (e (S.symm x.1, R x.2)).1, h1 (S.symm x.1, R x.2),
      hN (operator X w F B (S.symm x.1)), ae_mem_area X w] with z h4 h5 h6 hz
    refine h4.trans ?_
    rw [h5, map_add, ← h6, ← h3, map_smul, map_sum, ← σ.sum_comp]
    simp only [map_smul, hR, hψ _ z hz]
  · have h3 : ((S.symm ξ).1 : ℂ → _) =ᵐ[area X w] jet X fun z => m' z (v z) := by
      refine ae_eq_jet hX hw ?_ fun z hz => ?_
      · have h4 := hS (S.symm ξ)
        rw [S.apply_symm_apply] at h4
        filter_upwards [h4, hξ, ae_mem_area X w] with z h4 h5 hz
        rw [h5] at h4
        refine Eq.trans ?_ (congrArg (m' z) h4.symm)
        exact (DFunLike.congr_fun (hmm z hz).1 _).symm
      · exact (hm'.isTest hX hv).contDiffOn.contDiffAt (Filter.mem_of_superset
          ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
            fun y (hy : 0 < y.im) => hy.le)
    exact (h2 _ (hm'.isTest hX hv) _ h3 _ i).trans (hf i v)

end ScaledHalfPlane.BorderedOperator

end
