/-
Operators of first order with variable coefficients on a manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Pieces

/-!
# Variable coefficients on long necks

An operator of first order may have variable coefficients.  It commutes with a slowly varying
cut-off up to a small error, and the bound only depends on the terms of order one.  So an operator
on a manifold with a long neck almost splits into two operators on the halves if the coefficients
are nearly equal there.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.HasCoefficients D C`: the operator `D` has the
  coefficients `C`.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.intertwines_of_hasCoefficients`:
  **operators with nearly equal coefficients** commute with cutting off.
-/

open scoped ContDiff
open MeasureTheory Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {T : MetricFrame I M n} {F : MetricBundle T V}

/-- The operator `D` maps a section to the values of `C` on the section and its derivative. -/
def MetricBundle.HasCoefficients (D : F.jets →L[ℝ] Lp W 2 T.volume)
    (C : M → V × (PiLp 2 fun _ : Fin n => V) →L[ℝ] W) : Prop :=
  ∀ J, D J =ᵐ[T.volume] fun x => C x (F.jetValue J x, F.jetGradient J x)

section Norm

variable {X V₁ V₂ V₃ : Type*} [MeasurableSpace X] [NormedAddCommGroup V₁] [NormedAddCommGroup V₂]
  [NormedAddCommGroup V₃] {μ : Measure X}

private theorem norm_toLp_norm (f : Lp V₁ 2 μ) : ‖(Lp.memLp f).norm.toLp‖ = ‖f‖ := by
  rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]

private theorem norm_le_of_ae_le_add {f : Lp V₁ 2 μ} {g : Lp V₂ 2 μ} {h : Lp V₃ 2 μ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ a * ‖g x‖ + b * ‖h x‖) :
    ‖f‖ ≤ a * ‖g‖ + b * ‖h‖ := by
  have h1 : ‖f‖ ≤ ‖a • (Lp.memLp g).norm.toLp + b • (Lp.memLp h).norm.toLp‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hf, Lp.coeFn_add (a • (Lp.memLp g).norm.toLp) (b • (Lp.memLp h).norm.toLp),
      Lp.coeFn_smul a (Lp.memLp g).norm.toLp, Lp.coeFn_smul b (Lp.memLp h).norm.toLp,
      (Lp.memLp g).norm.coeFn_toLp, (Lp.memLp h).norm.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    rw [h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6]
    exact h1.trans (le_abs_self _)
  refine h1.trans ((norm_add_le _ _).trans_eq ?_)
  rw [norm_smul, norm_smul, norm_toLp_norm, norm_toLp_norm, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb]

end Norm

namespace MetricFrame.IsSharedCutoff

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L] {T' : MetricFrame I' L n} {F' : MetricBundle T' V}
  {j : OpenPartialHomeomorph L M} {δ ε a : ℝ} {χ : L → ℝ} {χ' : M → ℝ}
  {D : F.jets →L[ℝ] Lp W 2 T.volume} {D' : F'.jets →L[ℝ] Lp W 2 T'.volume}
  {C : M → V × (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
  {C' : L → V × (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
private theorem norm_cutJets_sub_le (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (hD : MetricBundle.HasCoefficients D C)
    (hD' : MetricBundle.HasCoefficients D' C') (ha : 0 ≤ a)
    (h1 : ∀ x ∈ j.source, ∀ P, ‖C' x (0, P)‖ ≤ a * ‖P‖) (hε : 0 ≤ ε)
    (h2 : ∀ x ∈ j.source, χ x ≠ 0 → ‖C' x - C (j x)‖ ≤ ε) (J : F.jets) :
    ‖D' (h.cutJets hF J) - h.cutLp W (D J)‖ ≤ (a * δ + 2 * ε) * ‖J‖ := by
  have h3 : ‖D' (h.cutJets hF J) - h.cutLp W (D J)‖ ≤
      (a * δ + ε) * ‖h.toIsIdentification.carryLp V (F.jetValue J)‖ +
        ε * ‖h.toIsIdentification.carryLp _ (F.jetGradient J)‖ := by
    refine norm_le_of_ae_le_add (add_nonneg (mul_nonneg ha h.nonneg) hε) hε ?_
    have h3 := h.coeFn_cutLp (F.jetValue J)
    rw [← h.jetValue_cutJets hF] at h3
    filter_upwards [Lp.coeFn_sub (D' (h.cutJets hF J)) (h.cutLp W (D J)), hD' (h.cutJets hF J),
      h.coeFn_cutLp (D J), h3, h.coeFn_jetGradient_cutJets hF J,
      h.toIsIdentification.ae_comp (hD J), h.toIsIdentification.coeFn_carryLp (F.jetValue J),
      h.toIsIdentification.coeFn_carryLp (F.jetGradient J)] with x k1 k2 k3 k4 k5 k6 k7 k8
    rw [k1, Pi.sub_apply, k2, k3, k4, k5, k7, k8]
    by_cases hx : x ∈ j.source
    · rw [k6 hx, indicator_of_mem hx, indicator_of_mem hx]
      set p := F.jetValue J (j x)
      set q := F.jetGradient J (j x)
      have k9 : C' x (χ x • p, χ x • q + T'.tensorDeriv V χ x p) - χ x • C (j x) (p, q) =
          χ x • (C' x - C (j x)) (p, q) + C' x (0, T'.tensorDeriv V χ x p) := by
        have k9 : ((χ x • p, χ x • q + T'.tensorDeriv V χ x p) :
            V × PiLp 2 fun _ : Fin n => V) = χ x • (p, q) + (0, T'.tensorDeriv V χ x p) := by
          simp
        rw [k9, map_add, map_smul, sub_apply, smul_sub]
        abel
      have k10 : ‖χ x • (C' x - C (j x)) (p, q)‖ ≤ ε * (‖p‖ + ‖q‖) := by
        rcases eq_or_ne (χ x) 0 with h0 | h0
        · rw [h0, zero_smul, norm_zero]
          positivity
        · rw [norm_smul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (h.abs_le_left x)).trans ?_
          exact (ContinuousLinearMap.le_of_opNorm_le _ (h2 x hx h0) _).trans
            (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) hε)
      have k11 := (h1 x hx (T'.tensorDeriv V χ x p)).trans
        (mul_le_mul_of_nonneg_left (h.norm_tensorDeriv_le x p) ha)
      rw [k9]
      refine (norm_add_le _ _).trans ((add_le_add k10 k11).trans_eq ?_)
      change _ = (a * δ + ε) * ‖p‖ + ε * ‖q‖
      ring
    · rw [h.eq_zero hx, h.tensorDeriv_eq_zero hx, zero_smul, zero_smul, zero_smul, zero_add,
        zero_apply, Prod.mk_zero_zero, map_zero, sub_zero, norm_zero]
      have := h.nonneg
      positivity
  have h4 := h.nonneg
  refine h3.trans ((add_le_add (mul_le_mul_of_nonneg_left
    ((h.toIsIdentification.norm_carryLp_le _).trans (WithLp.norm_fst_le _ J.1)) (by positivity))
      (mul_le_mul_of_nonneg_left ((h.toIsIdentification.norm_carryLp_le _).trans
        (WithLp.norm_snd_le _ J.1)) hε)).trans_eq ?_)
  change _ * ‖J‖ + _ * ‖J‖ = _
  ring

/-- **Operators with nearly equal coefficients** commute with cutting off, up to the gradient of the
cut-off. -/
theorem intertwines_of_hasCoefficients (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F j) (hD : MetricBundle.HasCoefficients D C)
    (hD' : MetricBundle.HasCoefficients D' C') (ha : 0 ≤ a)
    (h1 : ∀ x ∈ j.source, ∀ P, ‖C (j x) (0, P)‖ ≤ a * ‖P‖ ∧ ‖C' x (0, P)‖ ≤ a * ‖P‖) (hε : 0 ≤ ε)
    (h2 : ∀ x ∈ j.source, χ x ≠ 0 → ‖C' x - C (j x)‖ ≤ ε) :
    h.Intertwines hF D D' (a * δ + 2 * ε) where
  comm_cut := h.norm_cutJets_sub_le hF hD hD' ha (fun x hx P => (h1 x hx P).2) hε h2
  comm_glue := h.symm.norm_cutJets_sub_le hF.symm hD' hD ha (fun y hy P => by
    simpa [j.right_inv hy] using (h1 _ (j.map_target hy) P).1) hε fun y hy h0 => by
      have h3 := h.apply_eq _ (j.map_target hy)
      rw [j.right_inv hy] at h3
      have h4 := h2 _ (j.map_target hy) (h3 ▸ h0)
      rw [j.right_inv hy] at h4
      exact (norm_sub_rev (C y) (C' (j.symm y))).trans_le h4

end MetricFrame.IsSharedCutoff

end FurtherProofs.InstantonKnot
