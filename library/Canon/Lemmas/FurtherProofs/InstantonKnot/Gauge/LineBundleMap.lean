/-
Maps of complex line bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundle

/-!
# Maps of line bundles

Rotations of the fibres which are smooth in the gauges are a map of two line bundles over a partial
diffeomorphism.  It is a map of the bundles of quaternion algebras of the line bundles.

## Main result

* `FurtherProofs.InstantonKnot.LineBundle.isBundleMap`.
-/

open scoped ContDiff Quaternion
open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The quaternion `c w j` as a function of `c` and of the quaternion `z + w j`. -/
private def turnPart : ℂ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.compL ℝ ℍ[ℝ] ℂ ℍ[ℝ] timesJ.toContinuousLinearMap) ∘L
    ((ContinuousLinearMap.compL ℝ ℍ[ℝ] ℂ ℂ).flip partJ.toContinuousLinearMap) ∘L
      ContinuousLinearMap.mul ℝ ℂ

private theorem turnPart_apply (c : ℂ) (p : ℍ[ℝ]) : turnPart c p = timesJ (c * partJ p) := rfl

private theorem lineTurn_eq_add (c : Circle) (p : ℍ[ℝ]) :
    lineTurn c p = (turnPart c + (ContinuousLinearMap.id ℝ ℍ[ℝ] - turnPart 1)) p := by
  ext <;> simp [lineTurn_apply, turnPart_apply, timesJ, partJ]

/-- Smooth rotations carry smooth functions to smooth functions. -/
theorem contMDiffWithinAt_lineTurn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {c : M → Circle} {p : M → ℍ[ℝ]} {s : Set M} {x : M}
    (hc : ContMDiffWithinAt I 𝓘(ℝ, ℂ) ∞ (fun y => (c y : ℂ)) s x)
    (hp : ContMDiffWithinAt I 𝓘(ℝ, ℍ[ℝ]) ∞ p s x) :
    ContMDiffWithinAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => lineTurn (c y) (p y)) s x := by
  have h : ContDiff ℝ ∞ fun z : ℂ => turnPart z + (ContinuousLinearMap.id ℝ ℍ[ℝ] - turnPart 1) := by
    fun_prop
  simp only [lineTurn_eq_add]
  exact (h.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hc).clm_apply hp

theorem lineTurn_symm_apply (c : Circle) (p : ℍ[ℝ]) : (lineTurn c).symm p = lineTurn c⁻¹ p := by
  rw [LinearIsometryEquiv.symm_apply_eq, lineTurn_lineTurn, mul_inv_cancel]
  ext <;> simp [lineTurn_apply]

private theorem lie_eq (b : ℝ) (p : ℍ[ℝ]) :
    ⁅b • ((Complex.I : ℂ) : ℍ[ℝ]), p⁆ = (2 * b) • timesJ (Complex.I * partJ p) := by
  rw [Ring.lie_def]
  ext <;> simp [timesJ, partJ] <;> ring

namespace LineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {L : LineBundle T}
  {L' : LineBundle T'} {j : OpenPartialHomeomorph N M} {c : N → Circle}
  {B : N → Matrix (Fin n) (Fin n) ℝ} {β : N → Fin n → ℝ}

/-- **Maps of line bundles** are maps of the bundles of quaternion algebras. -/
theorem isBundleMap (hj : ContMDiffOn I' I ∞ j j.source) (hj' : ContMDiffOn I I' ∞ j.symm j.target)
    (hB : ∀ x ∈ j.source, ∀ i, mfderiv I' I j x (T'.frame i x) = ∑ m, B x i m • T.frame m (j x))
    (hc : ∀ k l x, x ∈ j.source → j x ∈ T.source k → x ∈ T'.source l →
      ContMDiffAt I' 𝓘(ℝ, ℂ) ∞ (fun y => ((c y * L'.phase l y / L.phase k (j y) : Circle) : ℂ)) x ∧
      ∀ i, frameDeriv T'.frame i
        (fun y => ((c y * L'.phase l y / L.phase k (j y) : Circle) : ℂ)) x =
          ((∑ m, B x i m * L.rate k m (j x) - L'.rate l i x - 2 * β x i : ℝ) : ℂ) * Complex.I *
            ((c x * L'.phase l x / L.phase k (j x) : Circle) : ℂ)) :
    QuaternionBundle.IsBundleMap L'.toQuaternionBundle L.toQuaternionBundle j
      (fun x => (lineTurn (c x)).symm) B
        fun x => WithLp.toLp 2 fun i => β x i • ((Complex.I : ℂ) : ℍ[ℝ]) where
  contMDiffOn := hj
  contMDiffOn_symm := hj'
  mfderiv_frame i hx := hB _ hx i
  map_mul x p q := (lineTurn (c x)).injective (by simp [lineTurn_mul])
  isCovered k l x hx hk hl := by
    have h1 : ContDiff ℝ ∞ fun z : ℂ => turnPart (Complex.conjCLE z) +
      (ContinuousLinearMap.id ℝ ℍ[ℝ] - turnPart 1) := by fun_prop
    refine (h1.contMDiff.contMDiffAt.comp x (hc k l x hx hk hl).1).congr_of_eventuallyEq
      (.of_forall fun y => ContinuousLinearMap.ext fun p => ?_)
    show lineTurn (L.phase k (j y)) ((lineTurn (c y)).symm ((lineTurn (L'.phase l y)).symm p)) =
      (turnPart (Complex.conjCLE _) + (ContinuousLinearMap.id ℝ ℍ[ℝ] - turnPart 1)) p
    rw [Complex.conjCLE_apply, ← Circle.coe_inv_eq_conj, ← lineTurn_eq_add, inv_div, mul_comm (c y),
      div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← lineTurn_lineTurn]
    simp only [lineTurn_symm_apply, lineTurn_lineTurn, mul_comm]
  re_eq_zero x i := by simp
  deriv_comp {x φ} i hx hφ := by
    set k := T.index (j x)
    set l := T'.index x
    have hk : j x ∈ T.source k := T.mem_source_index _
    have hl : x ∈ T'.source l := T'.mem_source_index x
    obtain ⟨hs, hd⟩ := hc k l x hx hk hl
    let R (y : N) : Circle := c y * L'.phase l y / L.phase k (j y)
    let s := L.toQuaternionBundle.read k φ
    have hR (y : N) (p : ℍ[ℝ]) : lineTurn (L'.phase l y) (lineTurn (c y) p) =
        lineTurn (R y) (lineTurn (L.phase k (j y)) p) := by
      rw [lineTurn_lineTurn, lineTurn_lineTurn, div_mul_cancel, mul_comm]
    have hr : L'.toQuaternionBundle.read l (fun y => (lineTurn (c y)).symm.symm (φ (j y))) =
        fun y => (turnPart (R y) + (ContinuousLinearMap.id ℝ ℍ[ℝ] - turnPart 1)) (s (j y)) :=
      funext fun y => (hR y _).trans (lineTurn_eq_add _ _)
    have hjx : MDifferentiableAt I' I j x :=
      (hj.contMDiffAt (j.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have hsx : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) s (j x) := (MetricBundle.isDiffAt_iff hk).1 hφ
    have h1 : frameDeriv T'.frame i (fun y => s (j y)) x =
        ∑ m, B x i m • frameDeriv T.frame m s (j x) := by
      refine (congrArg (fun A : TangentSpace I' x →L[ℝ] ℍ[ℝ] => A (T'.frame i x))
        (mfderiv_comp x hsx hjx)).trans ?_
      refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) s (j x)) (hB x hx i)).trans ?_
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun m _ => map_smul _ _ _)
    have hRd : MDifferentiableAt I' 𝓘(ℝ, ℂ) (fun y => (R y : ℂ)) x := hs.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I' 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (fun y => turnPart (R y)) x :=
      MDifferentiableAt.comp (g := turnPart) x
        (turnPart.differentiableAt (F := ℍ[ℝ] →L[ℝ] ℍ[ℝ])).mdifferentiableAt hRd
    have h3 : MDifferentiableAt I' 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (fun y => turnPart (R y) + (ContinuousLinearMap.id ℝ ℍ[ℝ] - turnPart 1)) x :=
      h2.add mdifferentiableAt_const
    have h4 : frameDeriv T'.frame i
        (fun y => turnPart (R y) + (ContinuousLinearMap.id ℝ ℍ[ℝ] - turnPart 1)) x =
          turnPart (frameDeriv T'.frame i (fun y => (R y : ℂ)) x) := by
      rw [frameDeriv_fun_add T'.frame i h2 mdifferentiableAt_const, frameDeriv_fun_const, add_zero]
      exact frameDeriv_clm_apply (W := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) T'.frame i turnPart hRd
    have h5 := frameDeriv_fun_apply T'.frame i h3 (f := fun y => s (j y)) (hsx.comp x hjx)
    have h6 : L'.toQuaternionBundle.IsDiffAt (fun y => (lineTurn (c y)).symm.symm (φ (j y))) x := by
      refine (MetricBundle.isDiffAt_iff hl).2 ?_
      rw [hr]
      exact h3.clm_apply (hsx.comp x hjx)
    refine (L'.toQuaternionBundle.turn l x).injective ((MetricBundle.turn_deriv hl h6 i).trans ?_)
    rw [hr]
    -- the multiple of `j` in the gauge
    set w : ℂ := Complex.I * (R x * partJ (s (j x))) with hw
    have h7 : L'.toQuaternionBundle.turn l x ⁅β x i • ((Complex.I : ℂ) : ℍ[ℝ]),
        lineTurn (c x) (φ (j x))⁆ = (2 * β x i) • timesJ w := by
      rw [lie_eq, map_smul]
      refine congrArg _ ((lineTurn_timesJ _ _).trans (congrArg timesJ ?_))
      rw [mul_left_comm, ← partJ_lineTurn, hR, partJ_lineTurn]
      rfl
    have h8 : L'.toQuaternionBundle.turn l x
        (lineTurn (c x) (∑ m, B x i m • L.toQuaternionBundle.deriv m φ (j x))) =
          lineTurn (R x) (∑ m, B x i m • frameDeriv T.frame m s (j x)) +
            (∑ m, B x i m * L.rate k m (j x)) • timesJ w := by
      refine (hR x _).trans ?_
      have h (m : Fin n) : lineTurn (R x) (lineTurn (L.phase k (j x))
          (L.toQuaternionBundle.deriv m φ (j x))) =
          lineTurn (R x) (frameDeriv T.frame m s (j x)) + L.rate k m (j x) • timesJ w := by
        refine (congrArg (lineTurn (R x)) (MetricBundle.turn_deriv hk hφ m)).trans ?_
        rw [map_add, hw, mul_left_comm, ← lineTurn_timesJ, ← map_smul]
        rfl
      simp only [map_sum, map_smul, h, smul_add, Finset.sum_add_distrib, smul_smul,
        Finset.sum_smul]
    have h9 : L'.toQuaternionBundle.form l i x (lineTurn (R x) (s (j x))) =
      L'.rate l i x • timesJ w := rfl
    have h10 (ρ : ℝ) : turnPart (ρ * Complex.I * R x) (s (j x)) = ρ • timesJ w := by
      rw [turnPart_apply, mul_assoc, mul_assoc, ← Complex.real_smul, map_smul]
    refine (congrArg₂ (· + ·) h5 rfl).trans ((Eq.trans ?_ (congrArg₂ (· - ·) h8 h7).symm).trans
      (map_sub _ _ _).symm)
    rw [h4, hd, ← lineTurn_eq_add, ← h1]
    refine (congrArg₂ (· + ·) (congrArg (· + _) (h10 _)) (congrArg _
      (lineTurn_eq_add (R x) _).symm)).trans ?_
    rw [h9]
    show (_ - _ - _) • _ + _ + _ = _
    module

end LineBundle

end FurtherProofs.InstantonKnot
