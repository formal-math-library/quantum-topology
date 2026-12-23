/-
A solid torus of circles round a link.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.Meridian.Frame

/-!
# Circles round a link

Near a point of a link the circles round it through the points of a disc form a solid torus.

## Main result

* `FurtherProofs.InstantonKnot.IsMeridianChart.exists_circles`: the circles.
-/

open scoped ContDiff Manifold Quaternion Topology
open Metric Set SingularInstanton

noncomputable section

namespace FurtherProofs.InstantonKnot.IsMeridianChart

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : ℍ[ℝ] → ℂ}
  {η : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 1)} {U : Set ℍ[ℝ]}
  {S : EuclideanSpace ℝ (Fin 1) × ℂ → ℍ[ℝ]} {t : EuclideanSpace ℝ (Fin 1)} {ε : ℝ}

/-- **Circles round the link** through the points `P y` of a disc: a solid torus. -/
theorem exists_circles (h : IsMeridianChart Γ ζ η U S t ε) (hζ : IsDefiningFunction Γ ζ)
    (hε : 0 < ε) : ∃ P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) × ℂ,
      (∀ y, P y ∈ polarStrip t ε) ∧
      (∃ L ⊆ ball (t, 0) ε ∩ {q | q.2 ≠ 0}, IsCompact L ∧
        ∀ y, ∀ τ : ℝ, ((P y).1, Complex.exp ((P y).2 + τ * Complex.I)) ∈ L) ∧
      ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
        polarMap S (P z.2 + (0, z.1 * Complex.I))) ∧
      ∀ z, Function.Injective (fderiv ℝ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
        polarMap S (P z.2 + (0, z.1 * Complex.I))) z) := by
  set P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) × ℂ := fun y =>
    (t + (ε / 4 * Real.arctan (y 0)) • EuclideanSpace.single 0 1,
      ((Real.log ε - 3 + Real.arctan (y 1) : ℝ) : ℂ)) with hPdef
  have habs (x : ℝ) : |Real.arctan x| < 2 := by
    have h1 := Real.arctan_lt_pi_div_two x
    have h2 := Real.neg_pi_div_two_lt_arctan x
    have h3 := Real.pi_lt_four
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have h1 (y : EuclideanSpace ℝ (Fin 2)) : (P y).1 ∈ closedBall t (ε / 2) := by
    simp only [hPdef, mem_closedBall, dist_self_add_left, norm_smul, PiLp.norm_single, norm_one,
      mul_one, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε / 4)]
    nlinarith [habs (y 0)]
  have h2 (y : EuclideanSpace ℝ (Fin 2)) : Real.log ε - 5 ≤ (P y).2.re ∧
      (P y).2.re ≤ Real.log ε - 1 := by
    have := abs_lt.1 (habs (y 1))
    simp only [hPdef, Complex.ofReal_re]
    constructor <;> linarith
  have hP (y : EuclideanSpace ℝ (Fin 2)) : P y ∈ polarStrip t ε :=
    ⟨closedBall_subset_ball (by linarith) (h1 y), (h2 y).2.trans_lt (by linarith)⟩
  have hPs : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
      P z.2 + (0, z.1 * Complex.I) := by
    have h3 (i : Fin 2) : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
        Real.arctan (z.2 i) := Real.contDiff_arctan.comp (by fun_prop)
    exact ((contDiff_const.add ((contDiff_const.mul (h3 0)).smul contDiff_const)).prodMk
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (h3 1)))).add
        (contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))
  set Q : ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun z =>
    polarMap S (P z.2 + (0, z.1 * Complex.I)) with hQdef
  have hQ : ContDiff ℝ ∞ Q :=
    (h.contDiffOn_polarMap hε).comp_contDiff hPs fun z => line_mem (hP z.2) z.1
  refine ⟨P, hP, ⟨closedBall t (ε / 2) ×ˢ (closedBall 0 (Real.exp (Real.log ε - 1)) \
    ball 0 (Real.exp (Real.log ε - 5))), fun q hq => ?_, (isCompact_closedBall t _).prod
      ((isCompact_closedBall 0 _).diff isOpen_ball), fun y τ => ⟨h1 y, ?_⟩⟩, hQ, fun z => ?_⟩
  · have h3 : Real.exp (Real.log ε - 1) < ε := by
      conv_rhs => rw [← Real.exp_log hε]
      exact Real.exp_lt_exp.2 (by linarith)
    refine ⟨?_, fun h0 => hq.2.2 ?_⟩
    · rw [← ball_prod_same]
      exact ⟨closedBall_subset_ball (by linarith) hq.1, closedBall_subset_ball h3 hq.2.1⟩
    · rw [h0]
      exact mem_ball_self (Real.exp_pos _)
  · have h3 : ‖Complex.exp ((P y).2 + τ * Complex.I)‖ = Real.exp (P y).2.re := by
      simp [Complex.norm_exp]
    exact ⟨mem_closedBall_zero_iff.2 (h3.trans_le (Real.exp_le_exp.2 (h2 y).2)), fun h4 =>
      (Real.exp_le_exp.2 (h2 y).1).not_gt (h3 ▸ mem_ball_zero_iff.1 h4)⟩
  · refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hl : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    have hQl : HasDerivAt (fun s : ℝ => Q (z + s • w)) 0 0 := by
      have h3 := (hQ.differentiable (by simp) z).hasFDerivAt
      rw [← add_zero z, ← zero_smul ℝ w] at h3
      refine (h3.comp_hasDerivAt 0 hl).congr_deriv ?_
      rw [zero_smul, add_zero]
      exact hw
    have hv (s : ℝ) := h.apply_eq (exp_mem_ball hε (line_mem (hP (z + s • w).2) (z + s • w).1))
    have hd (i : Fin 2) : HasDerivAt (fun s : ℝ => Real.arctan ((z + s • w).2 i))
        (1 / (1 + z.2 i ^ 2) * w.2 i) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => (z + s • w).2 i) (w.2 i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.2 i)).const_add (z.2 i)
      simpa using h3.arctan
    have hd0 {i : Fin 2} (hi : 1 / (1 + z.2 i ^ 2) * w.2 i = 0) : w.2 i = 0 :=
      (mul_eq_zero.1 hi).resolve_left (by positivity)
    have e0 : w.2 0 = 0 := by
      have h3 : HasDerivAt (fun s : ℝ => η (Q (z + s • w)) 0) 0 0 :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp η).hasFDerivAt.comp_hasDerivAt 0
          hQl).congr_deriv (map_zero _)
      have h4 : HasDerivAt (fun s : ℝ => η (Q (z + s • w)) 0) (ε / 4 * _) 0 :=
        (((hd 0).const_mul (ε / 4)).const_add (t 0)).congr_of_eventuallyEq
          (.of_forall fun s => (congrArg (fun q => q.1 0) (hv s)).trans (by simp [hPdef]))
      exact hd0 ((mul_eq_zero.1 (h3.unique h4).symm).resolve_left (by positivity))
    have e1 : ((1 / (1 + z.2 1 ^ 2) * w.2 1 : ℝ) : ℂ) + w.1 * Complex.I = 0 := by
      have h3 : HasDerivAt (fun s : ℝ => ζ (Q (z + s • w))) 0 0 := by
        refine HasDerivAt.congr_of_eventuallyEq ?_ (.of_forall fun s =>
          (hζ.simpleFunction.extension_apply (h.norm_eq_one (exp_mem_ball hε
            (line_mem (hP (z + s • w).2) (z + s • w).1)))).symm)
        exact ((hζ.simpleFunction.contDiff_extension.differentiable (by simp)
          _).hasFDerivAt.comp_hasDerivAt 0 hQl).congr_deriv (map_zero _)
      have h4 : HasDerivAt
          (fun s : ℝ => ((Real.log ε - 3 + Real.arctan ((z + s • w).2 1) : ℝ) : ℂ) +
            (z + s • w).1 * Complex.I)
          (((1 / (1 + z.2 1 ^ 2) * w.2 1 : ℝ) : ℂ) + w.1 * Complex.I) 0 := by
        refine ((hd 1).const_add _).ofReal_comp.add (.mul_const (.ofReal_comp ?_) _)
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add z.1
      have h5 := h3.unique (h4.cexp.congr_of_eventuallyEq (.of_forall fun s =>
        congrArg Prod.snd (hv s)))
      exact (mul_eq_zero.1 h5.symm).resolve_left (Complex.exp_ne_zero _)
    rw [← Complex.mk_eq_add_mul_I] at e1
    exact Prod.ext (congrArg Complex.im e1)
      (PiLp.ext (Fin.forall_fin_two.2 ⟨e0, hd0 (congrArg Complex.re e1)⟩))

end FurtherProofs.InstantonKnot.IsMeridianChart
