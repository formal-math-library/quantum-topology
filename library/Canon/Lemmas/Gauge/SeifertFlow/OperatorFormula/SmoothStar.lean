/-
Smoothness of the Hodge star of smooth forms on a three-manifold.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Calculus
import Canon.Lemmas.Gauge.TwistedSignature.Space

/-!
# The star of a smooth form is smooth

In the orthonormal frames over the charts the values of `⋆β` are those of `β`, up to the order and
the sign.

## Main results

* `Gauge.hasSmoothStar`: the smoothness.
-/

open Module Set
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Two members of a triple are, up to the sign, a cyclic pair or equal. -/
theorem exists_cyclic_pair (p q : Fin 3) : p = q ∨ (∃ r, p = r + 1 ∧ q = r + 2) ∨
    ∃ r, q = r + 1 ∧ p = r + 2 := by
  revert p q
  decide

variable (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The star of a smooth form is smooth.** -/
theorem hasSmoothStar : HasSmoothStar g o W := by
  intro k l β hβ
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  rcases ne_or_eq (l + k) 3 with h | h
  · rw [hodgeStar_eq_zero_of_add_ne g o (by rwa [h3])]
    exact Manifold.isSmoothForm_zero
  refine (isSmoothForm_iff_chartBasis (g := g) (o := o) _).2 fun c t => ?_
  have hb := (isSmoothForm_iff_chartBasis (g := g) (o := o) β).1 hβ c
  set B := fun z => chartBasis g o c ((extChartAt (𝓡 3) c).symm z)
  have hsp : ∀ z ∈ (extChartAt (𝓡 3) c).target, _ := fun z hz =>
    (chartBasis_spec (g := g) (o := o) ((extChartAt (𝓡 3) c).map_target hz)).2
  match k, l, β, hb, t, h with
  | 1, 2, β, hb, t, _ =>
    have key : ∀ r : Fin 3, ContDiffOn ℝ ∞ (fun z => Manifold.hodgeStar g o 2 β
        ((extChartAt (𝓡 3) c).symm z) ![B z (r + 1), B z (r + 2)]) (extChartAt (𝓡 3) c).target :=
      fun r => (hb ![r]).congr fun z hz => (Manifold.hodgeStar_one_form_apply_orthonormal_basis g o
        h3 (B z) (hsp z hz).1 (hsp z hz).2 β r).trans
        (congrArg _ (funext fun j => by fin_cases j; rfl))
    have ht : ∀ z, (fun i => B z (t i)) = ![B z (t 0), B z (t 1)] := fun z =>
      funext fun i => by fin_cases i <;> rfl
    rcases exists_cyclic_pair (t 0) (t 1) with he | ⟨r, hp, hq⟩ | ⟨r, hp, hq⟩
    · refine contDiffOn_const (c := (0 : W)) |>.congr fun z _ => ?_
      exact (Manifold.hodgeStar g o 2 β _).map_eq_zero_of_eq _
        (congrArg (B z) he) (by decide : (0 : Fin 2) ≠ 1)
    · refine (key r).congr fun z _ => ?_
      rw [ht, hp, hq]
    · refine (key r).neg.congr fun z _ => ?_
      rw [ht, hp, hq]
      exact FibreData.swap_two _ _ _
  | 2, 1, β, hb, t, _ =>
    refine (hb ![t 0 + 1, t 0 + 2]).congr fun z hz => ?_
    rw [show (fun i => B z (t i)) = ![B z (t 0)] from funext fun i => by fin_cases i; rfl,
      Manifold.hodgeStar_two_form_apply_orthonormal_basis g o h3 (B z) (hsp z hz).1 (hsp z hz).2]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  | 3, 0, β, hb, t, _ =>
    refine (hb id).congr fun z hz => ?_
    rw [show (fun i => B z (t i)) = ![] from funext fun i => i.elim0,
      Manifold.hodgeStar_three_form_apply_orthonormal_basis g o h3 (B z) (hsp z hz).1 (hsp z hz).2]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  | 0, 3, β, hb, t, _ =>
    obtain ⟨s, hs⟩ := exists_apply_comp_eq_smul t
    refine ((hb ![]).const_smul s).congr fun z hz => ?_
    refine (hs W (EuclideanSpace ℝ (Fin 3)) (Manifold.hodgeStar g o 3 β _) (B z)).trans ?_
    refine congrArg (s • ·) ?_
    have hv : (fun i => B z i) = ![B z 0, B z 1, B z 2] := funext fun i => by fin_cases i <;> rfl
    refine ((congrArg _ hv).trans
      (FibreData.hodgeStar_zero_form_apply_frame h3 (hsp z hz).1 (hsp z hz).2 β)).trans ?_
    exact congrArg _ (funext fun i => i.elim0)
  | k + 4, l, _, _, _, h => omega

end Gauge

end
