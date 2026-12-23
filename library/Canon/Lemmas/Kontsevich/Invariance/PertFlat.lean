/-
Almost every perturbation of a family of knots has only cubic flat critical points of the
height, which unfold at nonzero speed.
-/
import Canon.Lemmas.Kontsevich.Invariance.PertHeight
import Canon.Lemmas.Tangle.HeightEvents

/-!
# Flat critical points of the perturbed height

A critical point of the height of a knot is *flat* when the second derivative of the height
vanishes there.  Along a family of knots perturbed by a polynomial field
(`Kontsevich.Invariance.pertHeight`), for almost every coefficient vector every flat critical
point at a time strictly between `0` and `1` is a nondegenerate zero of the map that records
the first two derivatives of the height.  Hence the third derivative of the height does not
vanish there, and the derivative of the height at the point changes with the time at a nonzero
rate.

## Main results

* `Kontsevich.Invariance.fderiv_flatPair_apply`: the derivative of the map that records the
  first two derivatives of a moving function.
* `Kontsevich.Invariance.ae_pertHeight_flat`: almost every perturbation has only cubic flat
  critical points, unfolding at nonzero speed.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The derivative of the map that records the first two derivatives of a moving function `h`
at the time `s` and the parameter `t`: in the direction of the time it records the rates of
change of the first two derivatives, and in the direction of the parameter the second and the
third derivative. -/
theorem fderiv_flatPair_apply {h : ℝ → ℝ → ℝ} (hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 q.2)
    (s t a b : ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => (deriv (h z.1) z.2, iteratedDeriv 2 (h z.1) z.2)) (s, t) (a, b) =
      (a * deriv (fun σ => deriv (h σ) t) s + b * iteratedDeriv 2 (h s) t,
        a * deriv (fun σ => iteratedDeriv 2 (h σ) t) s + b * iteratedDeriv 3 (h s) t) := by
  have hV : ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (h q.1) q.2 := contDiff_deriv_moving hh
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => iteratedDeriv 2 (h q.1) q.2 :=
    TangleB.contDiff_iteratedDeriv_two_moving hh
  have h3 := (hasFDerivAt_moving (γ := fun u τ => deriv (h u) τ) hV (s, t)).prodMk
    (hasFDerivAt_moving (γ := fun u τ => iteratedDeriv 2 (h u) τ) hA (s, t))
  rw [h3.fderiv, ContinuousLinearMap.prod_apply,
    fderiv_moving_apply' (γ := fun u τ => deriv (h u) τ) hV,
    fderiv_moving_apply' (γ := fun u τ => iteratedDeriv 2 (h u) τ) hA]
  have e1 : deriv (fun τ => deriv (h s) τ) t = iteratedDeriv 2 (h s) t := by
    rw [TangleB.iteratedDeriv_two_eq_deriv_deriv]
  have e2 : deriv (fun τ => iteratedDeriv 2 (h s) τ) t = iteratedDeriv 3 (h s) t := by
    rw [TangleB.iteratedDeriv_three_eq_deriv]
  rw [e1, e2]
  simp [timeDeriv]

variable {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **Flat critical points of almost every perturbation are cubic and unfold.**  For a jointly
smooth family `F` of knots and almost every coefficient vector `p`, at every critical point of
the perturbed height at a time strictly between `0` and `1` at which the second derivative of
the height vanishes, the third derivative of the height does not vanish and the derivative of
the height at the point changes with the time at a nonzero rate. -/
theorem ae_pertHeight_flat (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2) {S D : ℕ}
    (hS : 42 < S) (hD : 23 ≤ D)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ s, deriv (pertHeight S D p F u) s = 0 →
      iteratedDeriv 2 (pertHeight S D p F u) s = 0 →
      iteratedDeriv 3 (pertHeight S D p F u) s ≠ 0 ∧
        deriv (fun v => deriv (pertHeight S D p F v) s) u ≠ 0 := by
  have hS1 : 2 * ((1 : ℕ).choose 2 + 1) < S := by norm_num [Nat.choose]; omega
  have hD1 : 4 * 1 ≤ D + 1 := by omega
  have hθ : ∀ _ : Fin 1, ContDiff ℝ ∞ fun q : ℝ × ℝ => timeCut q.1 := fun _ =>
    contDiff_timeCut.comp contDiff_fst
  have hF' := contDiff_knotFamily hF
  have hc := contDiff_vert_knotFamily hF
  filter_upwards [ae_nondegenerate_linSystem (θ := fun u _ _ => timeCut u)
    (F := fun u i t => F u i t) (c := fun u i t => vert (F u i t 2)) hS1 hD1 hθ hF' hc
    (by simp) flatCritSys surjective_flatCritSys μ] with p hp
  intro u hu s h1 h2
  have hh := contDiff_pertHeight hF S D p
  have hgg : ∀ z : ℝ × ℝ,
      (deriv (pertHeight S D p F z.1) z.2, iteratedDeriv 2 (pertHeight S D p F z.1) z.2) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) (flatCritSys (jets (pertCurve S D
          (fun u _ _ => timeCut u) (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p)
          (fun _ : Fin 1 => (0 : Fin 1)) (timeParamsOne z))) := by
    intro z
    rw [timeParamsOne_apply]
    simp [flatCritSys, jetCoord_apply, hgtL_jets_pertCurve hF]
  have hgood : GoodPts (fun u (_ : Fin 1) (_ : ℝ) => timeCut u) (fun u i t => F u i t)
      (fun _ : Fin 1 => (0 : Fin 1)) (u, fun _ : Fin 1 => s) :=
    goodPts_of_mem_Ioo F hu _ _ fun l l' hne => absurd (Subsingleton.elim l l') hne
  have hzero := hgg (u, s)
  rw [h1, h2] at hzero
  have hinj := hp (fun _ => 0) (u, fun _ => s) ⟨hgood, Set.mem_univ _⟩ hzero.symm
  have hinj' : Function.Injective (fderiv ℝ (fun z : ℝ × ℝ =>
      (deriv (pertHeight S D p F z.1) z.2, iteratedDeriv 2 (pertHeight S D p F z.1) z.2))
      (u, s)) := by
    refine injective_fderiv_of_forall_eq
      (g := fun x => flatCritSys (jets (pertCurve S D (fun u _ _ => timeCut u)
        (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p) (fun _ : Fin 1 => (0 : Fin 1))
        x)) (ContinuousLinearMap.id ℝ _) timeParamsOne
      Function.injective_id injective_timeParamsOne (u, s) ?_ hgg ?_
    · exact (flatCritSys.contDiff.comp ((contDiff_jets_pertCurve S D hθ hF' hc _).comp
        (contDiff_const.prodMk contDiff_id))).differentiable (by simp) _
    · rw [timeParamsOne_apply]
      exact hinj
  have h3 : iteratedDeriv 3 (pertHeight S D p F u) s ≠ 0 := by
    intro h3
    have h0 := hinj' (a₁ := (0, 1)) (a₂ := 0) (by
      rw [fderiv_flatPair_apply hh, map_zero, h2, h3]
      simp)
    simp at h0
  refine ⟨h3, fun h5 => ?_⟩
  have h0 := hinj' (a₁ := (iteratedDeriv 3 (pertHeight S D p F u) s,
      -deriv (fun σ => iteratedDeriv 2 (pertHeight S D p F σ) s) u)) (a₂ := 0) (by
    rw [fderiv_flatPair_apply hh, map_zero, h2, h5]
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Prod.snd_zero]
      ring)
  exact h3 (congrArg Prod.fst h0)

end Invariance

end Kontsevich

end
