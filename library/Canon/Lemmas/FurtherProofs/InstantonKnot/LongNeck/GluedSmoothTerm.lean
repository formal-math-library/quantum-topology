/-
Smooth perturbations of the equation of anti-self-duality on manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Neck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutSecondJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfProblem
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Glued perturbations are smooth

A perturbation on a manifold with a long neck is smooth if its parts on both halves are.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.isSmoothTerm`: the theorem.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace neckLeft neckLeft_eq_one neckLeft_eq_zero
  contDiff_neckLeft)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L] {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'}
  {P : Perturbation F} {P' : Perturbation F'}

/-- The part of a perturbation which is carried from a smooth one. -/
private theorem MetricFrame.IsSharedCutoff.exists_contDiff {j : OpenPartialHomeomorph L M}
    {δ δ' c : ℝ} {χ φ : L → ℝ} {χ' φ' : M → ℝ} (h : T'.IsSharedCutoff T j δ χ χ')
    (hc : T.HasHessianBound χ' c) (g : T'.IsSharedCutoff T j δ' φ φ')
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
    (hP : ∀ A, F.IsConnection A → ∀ x, φ x ≠ 0 →
      P.toFun A (j x) = P'.toFun (fun x => χ x • A (j x)) x) (hP' : P'.IsSmoothTerm)
    {A : M → FormSpace} (hA : F.IsConnection A) {k C : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k)
    (hC : F'.imaginaryForms.IsEmbedded C) :
    ∃ Ψ : F.imaginaryForms.secondJets → F.imaginaryValues.jets, ContDiff ℝ ∞ Ψ ∧
      ∀ J w, F.imaginaryForms.IsSecondJet J.1 w → ∀ᵐ y ∂T.volume,
        toForm (F.imaginaryValues.jetValue (Ψ J) y) =
          φ' y • (P.toFun (A + fun y => toForm (w y)) y - P.toFun A y) := by
  have ht {A} (hA : F.IsConnection A) : F'.IsConnection fun x => χ x • A (j x) :=
    ⟨h.isSmooth_smul_comp hj.forms hA.1, fun x i => by
      rw [PiLp.smul_apply, Quaternion.re_smul, hA.2, smul_zero]⟩
  have hb (x : L) : F'.forms.orderSize 1 (fun x => χ x • A (j x)) x ≤
      ((1 + δ.toNNReal) * k : ℝ≥0) := by
    have h1 : ‖χ x‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      exact h.abs_le_left x
    have h2 : ‖T'.tensorDeriv FormSpace χ x (A (j x))‖ₑ ≤ δ.toNNReal * ‖A (j x)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ h.nonneg,
        ← ENNReal.ofReal_mul h.nonneg]
      exact ENNReal.ofReal_le_ofReal (h.norm_tensorDeriv_le x _)
    have h3 := hk (j x)
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero] at h3 ⊢
    rw [h.gradient_smul_comp hj.forms hA.1, enorm_smul]
    refine (add_le_add (mul_le_of_le_one_left' h1) ((enorm_add_le _ _).trans (add_le_add
      ((enorm_smul _ _).trans_le (mul_le_of_le_one_left' h1)) h2))).trans ?_
    rw [← add_assoc, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, one_add_mul]
    exact add_le_add h3 (mul_le_mul_right (le_self_add.trans h3) _)
  obtain ⟨Ψ, hΨ, h1⟩ := hP'.exists_contDiff (ht hA) hb hC
  have hF : F'.imaginaryForms.IsIdentification F.imaginaryForms j := hj.forms.restrict _ _
  have hF' : F'.imaginaryValues.IsIdentification F.imaginaryValues j := hj.values.restrict _ _
  refine ⟨fun J => g.symm.cutJets hF'.symm (Ψ (h.cutSecondJets hc hF J)),
    (g.symm.cutJets hF'.symm).contDiff.comp (hΨ.comp (h.cutSecondJets hc hF).contDiff),
    fun J w hJ => ?_⟩
  have h2 := Perturbation.toForm_jetMap (P := P') (ht hA) hC
    (J := F'.imaginaryForms.toJet (h.cutSecondJets hc hF J))
    (h.isSecondJet_cutSecondJets hc hF hJ).fst
  rw [g.symm.jetValue_cutJets hF'.symm, h1]
  filter_upwards [g.symm.coeFn_cutLp (P'.jetMap (ht hA) hC
    (F'.imaginaryForms.toJet (h.cutSecondJets hc hF J))), g.symm.toIsIdentification.ae_comp h2]
    with y hy hy'
  rw [hy, map_smul]
  by_cases hφ : φ' y = 0
  · rw [hφ, zero_smul, zero_smul]
  have hyj : y ∈ j.target := g.tsupport_subset' (subset_tsupport _ hφ)
  have h3 {B} (hB : F.IsConnection B) :
      P.toFun B y = P'.toFun (fun x => χ x • B (j x)) (j.symm y) := by
    have h4 := hP B hB (j.symm y)
    rw [← g.apply_eq _ (j.map_target hyj), j.right_inv hyj] at h4
    exact h4 hφ
  rw [hy' hyj, h3 hA, h3 (hA.add (QuaternionBundle.isConnection_toForm hJ.fst.isSmooth))]
  congr 3
  funext x
  simp [smul_add, map_smul]

namespace LongNeck

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {X : LongNeck T' s T'' s' T r}

/-- The part of a perturbation on the left half of a neck. -/
private theorem IsHalfProblem.exists_contDiff {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {q : Λ → (M → FormSpace) → Φ}
    {q' : Λ' → (L → FormSpace) → Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
    (h : X.IsHalfProblem ((P.family Λ).problem q) ((P'.family Λ').problem q') π ϖ) {c : ℝ}
    (hc : T.HasHessianBound X.time c) (hP' : P'.IsSmoothTerm) {A : M → FormSpace}
    (hA : F.IsConnection A) {k C : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k)
    (hC : F'.imaginaryForms.IsEmbedded C) :
    ∃ Ψ : F.imaginaryForms.secondJets → F.imaginaryValues.jets, ContDiff ℝ ∞ Ψ ∧
      ∀ J w, F.imaginaryForms.IsSecondJet J.1 w → ∀ᵐ y ∂T.volume,
        toForm (F.imaginaryValues.jetValue (Ψ J) y) =
          neckLeft (X.time y / r) ^ 2 • (P.toFun (A + fun y => toForm (w y)) y - P.toFun A y) := by
  have hr := X.pos
  have h1 (t : ℝ) : HasDerivAt (fun t => neckLeft (4 * t - 5 / 2))
      (deriv neckLeft (4 * t - 5 / 2) * 4) t := by
    have h1 := (contDiff_neckLeft.differentiable (by simp)).differentiableAt.hasDerivAt
      (x := 4 * t - 5 / 2)
    exact HasDerivAt.comp (h₂ := neckLeft) (h := fun t => 4 * t - 5 / 2) t h1
      ((((hasDerivAt_id t).const_mul 4).sub_const _).congr_deriv (mul_one 4))
  have h2 (t : ℝ) : HasDerivAt (fun t => neckLeft t ^ 2) (2 * neckLeft t * deriv neckLeft t) t := by
    have h1 := (contDiff_neckLeft.differentiable (by simp)).differentiableAt.hasDerivAt (x := t)
    exact (h1.pow 2).congr_deriv (by simp)
  have h3 := X.isNeckHalf_left.isSharedCutoff X.isNeckTime_left X.isNeckTime hr
    (p := fun t => neckLeft (4 * t - 5 / 2)) (contDiff_neckLeft.comp (by fun_prop))
    (fun _ => Real.abs_cos_le_one _) (q := 3 / 4) (by norm_num)
    (fun t ht => neckLeft_eq_zero (by linarith)) (D := neckSlope * 4) fun t => by
      rw [(h1 t).deriv, abs_mul, abs_of_pos (four_pos (α := ℝ))]
      gcongr
      exact abs_deriv_neckLeft_le _
  have h4 := X.isNeckHalf_left.isSharedCutoff X.isNeckTime_left X.isNeckTime hr
    (p := fun t => neckLeft t ^ 2) (contDiff_neckLeft.pow 2)
    (fun t => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)) (q := 1 / 2) (by norm_num)
    (fun t ht => by rw [neckLeft_eq_zero ht, zero_pow two_ne_zero]) (D := 2 * neckSlope) fun t => by
      rw [(h2 t).deriv, abs_mul, abs_mul, abs_two]
      have h5 := abs_deriv_neckLeft_le t
      have h6 : |neckLeft t| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [abs_nonneg (neckLeft t), abs_nonneg (deriv neckLeft t)]
  have h5 := hc.comp_div X.isNeckTime contDiff_neckLeft abs_deriv_neckLeft_le
    abs_deriv_deriv_neckLeft_le (div_pos hr four_pos) (-(5 / 2))
  have h6 : (fun y => neckLeft (X.time y / (r / 4) + -(5 / 2))) =
      fun y => neckLeft (4 * (X.time y / r) - 5 / 2) := funext fun y => congrArg neckLeft (by
    field_simp
    ring)
  rw [h6] at h5
  refine h3.exists_contDiff h5 h4 h.isIdentification (fun A hA x hx => ?_) hP' hA hk hC
  have hx1 : s x / r - 1 < 1 / 2 := by
    by_contra! h7
    exact hx (by rw [neckLeft_eq_zero h7, zero_pow two_ne_zero])
  have hx2 : s x < 3 / 2 * r := (div_lt_iff₀ hr).1 (by linarith)
  have h7 := h.term_eq 0 hA (A' := fun x => neckLeft (4 * (s x / r - 1) - 5 / 2) • A (X.left x))
    (x := x) ⟨h3.isSmooth_smul_comp h.isIdentification.forms hA.1, fun x i => by
      rw [PiLp.smul_apply, Quaternion.re_smul, hA.2, smul_zero]⟩ (by linarith) fun y hy => by
    have h8 : s y ≤ 3 / 2 * r := (le_max_right 0 _).trans (hy.trans_le (max_le (by positivity)
      hx2.le))
    rw [neckLeft_eq_one, one_smul]
    linarith [(div_le_iff₀ hr).2 h8]
  exact (congrFun₂ (P.family_term (Λ := Λ) 0) A (X.left x)).symm.trans
    (h7.trans (congrFun₂ (P'.family_term (π 0)) _ x))

variable [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R]
  {F'' : QuaternionBundle T''} {P'' : Perturbation F''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- **Glued perturbations are smooth** if their parts on both halves of the neck are. -/
theorem JoinsEnds.isSmoothTerm (hX : X.JoinsEnds F W' W'') {Λ' Λ'' Φ' Φ'' : Type*}
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
    [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
    {q : Λ' × Λ'' → (M → FormSpace) → Φ' × Φ''} {q' : Λ' → (L → FormSpace) → Φ'}
    {q'' : Λ'' → (R → FormSpace) → Φ''}
    (h : X.IsGluedProblem ((P.family (Λ' × Λ'')).problem q) ((P'.family Λ').problem q')
      ((P''.family Λ'').problem q'')) (hP' : P'.IsSmoothTerm) (hP'' : P''.IsSmoothTerm) :
    P.IsSmoothTerm := by
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C'', hC''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨c', hc'⟩ := IsEndTime.exists_hasHessianBound W'.isEndSystem hX.isEndTime_left
  obtain ⟨c'', hc''⟩ := IsEndTime.exists_hasHessianBound W''.isEndSystem hX.isEndTime_right
  have hc := X.hasHessianBound_time hc' hc''
  refine ⟨fun {A} hA {k C} hk hC => ?_⟩
  obtain ⟨Ψ', hΨ', h'⟩ := h.left.exists_contDiff hc hP' hA hk (F'.imaginaryForms.isEmbedded hC')
  obtain ⟨Ψ'', hΨ'', h''⟩ := h.right.exists_contDiff (X := X.swap) hc.neg hP'' hA hk
    (F''.imaginaryForms.isEmbedded hC'')
  have h1 : Continuous fun J => P.jetMap hA hC (F.imaginaryForms.toJet J) :=
    Continuous.comp (continuous_iff_continuousAt.2 fun J =>
      (Perturbation.hasFDerivAt_jetMap hA hC J).continuousAt) F.imaginaryForms.toJet.continuous
  have h2 : Continuous fun J => F.imaginaryValues.jetValue (Ψ' J + Ψ'' J) :=
    F.imaginaryValues.jetValue.continuous.comp (hΨ'.add hΨ'').continuous
  refine ⟨fun J => Ψ' J + Ψ'' J, hΨ'.add hΨ'', fun J => ?_⟩
  refine MetricBundle.secondJets_induction (isClosed_eq h2 h1) (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [Lp.coeFn_add (F.imaginaryValues.jetValue (Ψ' J))
    (F.imaginaryValues.jetValue (Ψ'' J)), h' J w hJ, h'' J w hJ,
    Perturbation.toForm_jetMap (P := P) hA hC (J := F.imaginaryForms.toJet J) hJ.fst]
    with y h1 h2 h3 h4
  refine toForm.injective (Eq.trans ?_ h4.symm)
  rw [map_add, h1, Pi.add_apply, map_add, h2, h3, ← add_smul, X.neckLeft_sq_add, one_smul]

end LongNeck

end FurtherProofs.InstantonKnot
