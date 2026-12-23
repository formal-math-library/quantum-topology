/-
The shifted linearised operators along paths of connections and their ends.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathOperatorTerm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathTerms
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FieldMap
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Shift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGapExists
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Shifts of the linearised operator in the functions and in the forms

Along a path of connections let `D(p, q) = d/dt - L(A t) - p(t) P₀ - q(t) P₁`, where `L` is the
extended Hessian and `P₀`, `P₁` are the projections to the functions and to the forms.  With
`p = -2 r tanh` and `q = 0` the ends are `L ± 2 r P₀`, and with `q = -p = r tanh` the operator is
the conjugate of that one by `(cosh t) ^ r`.  For small `r` these ends have no kernel at any
non-degenerate critical point, the trivial one included.

## Main definitions

* `FarTopology.InstantonClosed.functionEnd`: the projection to the functions.
* `FarTopology.InstantonClosed.velocityTerm`: the term of order zero of `D(p, q)`.
* `FarTopology.InstantonClosed.weightLog r`: the exponent `r log cosh`.

## Main results

* `FarTopology.InstantonClosed.exists_isZeroOrderPath_velocityTerm`: it has order zero.
* `FarTopology.InstantonClosed.exists_shiftedEndBasis`: the eigenbases of the ends.
* `FarTopology.InstantonClosed.exists_shiftedEnd`: the ends against a fixed extended Hessian.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Rate

/-- The exponent `r log cosh t`. -/
def weightLog (r t : ℝ) : ℝ := r * Real.log (Real.cosh t)

/-- The derivative of the exponent. -/
theorem hasDerivAt_weightLog (r t : ℝ) :
    HasDerivAt (weightLog r) (r * Real.tanh t) t := by
  refine (((Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne').const_mul r).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]

/-- The derivative of the hyperbolic tangent. -/
theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  rw [show Real.tanh = fun s => Real.sinh s / Real.cosh s from
    funext Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos t).ne'
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc).congr_deriv ?_
  field_simp

/-- The hyperbolic tangent is bounded with all its derivatives. -/
theorem isBddSmooth_tanh (j : ℕ) : IsBddSmooth j Real.tanh := by
  have hb : ∃ C, ∀ t, ‖Real.tanh t‖ ≤ C := ⟨1, fun t => (Real.abs_tanh_lt_one t).le⟩
  induction j with
  | zero =>
    exact ⟨continuous_iff_continuousAt.2 fun t => (hasDerivAt_tanh t).continuousAt, hb⟩
  | succ j ih =>
    refine ⟨hb, _, hasDerivAt_tanh, ?_⟩
    have h := (isBddSmooth_const (1 : ℝ) j).sub (ih.bilinear ih (ContinuousLinearMap.mul ℝ ℝ))
    simpa [sq] using h

/-- The hyperbolic tangent approaches its ends exponentially. -/
theorem abs_tanh_sub_one_le {t : ℝ} : |Real.tanh t - 1| ≤ 2 * Real.exp (-2 * t) := by
  have hc := Real.cosh_pos t
  have h : Real.tanh t - 1 = -(Real.exp (-t) / Real.cosh t) := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]
    field_simp
    ring
  rw [h, abs_neg, abs_of_pos (by positivity), div_le_iff₀ hc, Real.cosh_eq,
    show -2 * t = -t + -t by ring, Real.exp_add]
  have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : 0 ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by positivity
  linear_combination h2 + (-Real.exp (-t)) * h1

/-- The hyperbolic tangent approaches its early end exponentially. -/
theorem abs_tanh_add_one_le {t : ℝ} : |Real.tanh t + 1| ≤ 2 * Real.exp (2 * t) := by
  have h := abs_tanh_sub_one_le (t := -t)
  rwa [Real.tanh_neg, neg_mul_neg, ← neg_add', abs_neg] at h

end Rate

section Projections

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The projection of fields to their functions. -/
def functionEnd : End ℝ (PairFields e) := 1 - formPart

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of the functions. -/
@[simp]
theorem toPair_functionEnd (u : PairFields e) : toPair (functionEnd u) = ((toPair u).1, 0) := by
  rw [functionEnd, LinearMap.sub_apply, End.one_apply, map_sub, toPair_formPart]
  exact Prod.ext (sub_zero _) (sub_self _)

variable [CompactSpace M]

/-- The projection to the functions has order zero. -/
theorem isJetBounded_functionEnd : IsJetBounded (functionEnd (e := e)) :=
  IsJetBounded.one.sub isJetBounded_formPart

/-- The projection to the forms is symmetric. -/
theorem isSymmetric_formPart : (formPart (e := e)).IsSymmetric := fun u v => by
  simp only [FrameFields.inner_def]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun x => ?_)
  show ⟪(formValue (u x)).1, (v x).1⟫ = ⟪(u x).1, (formValue (v x)).1⟫
  simp [PiLp.inner_apply, Fin.sum_univ_succ]

/-- The projection to the functions is symmetric. -/
theorem isSymmetric_functionEnd : (functionEnd (e := e)).IsSymmetric :=
  (LinearMap.IsSymmetric.id (𝕜 := ℝ)).sub isSymmetric_formPart

variable [T2Space M] (P : PerturbationFamily e) (π : P.Element) {A₀ : Form M}
  (hA₀ : IsConnection A₀) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))

/-- The term of order zero of `d/dt - L(A t) - p(t) P₀ - q(t) P₁` beside the extended Hessian at
`A₀`. -/
def velocityTerm (p q : ℝ → ℝ) (t : ℝ) : End ℝ (PairFields e) :=
  extendedHessianEnd hA₀ - hessianEnd P π (hA t) - p t • (functionEnd : End ℝ (PairFields e))
    - q t • (formPart : End ℝ (PairFields e))

omit [T2Space M] in
/-- The operator of the term on pairs. -/
theorem toPair_velocityTerm (p q : ℝ → ℝ) (t : ℝ) (u : PairFields e) :
    toPair (velocityTerm P π hA₀ hA p q t u - extendedHessianEnd hA₀ u) =
      -(hessian P π (A t) (toPair u) + (p t • (toPair u).1, q t • (toPair u).2)) := by
  simp only [velocityTerm, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
    toPair_hessianEnd, toPair_functionEnd, toPair_formPart]
  refine Prod.ext ?_ ?_ <;> simp <;> abel

/-- The term is symmetric. -/
theorem isSymmetric_velocityTerm (p q : ℝ → ℝ) (t : ℝ) :
    (velocityTerm P π hA₀ hA p q t).IsSymmetric :=
  (((isSymmetric_extendedHessianEnd hA₀).sub
    (solvableOperator_hessianEnd P π (hA t)).isSymmetric).sub
      (isSymmetric_functionEnd.smul (RCLike.conj_to_real))).sub
        (isSymmetric_formPart.smul (RCLike.conj_to_real))

variable [ConnectedSpace M]

/-- **The term has order zero** along a bounded path of connections. -/
theorem exists_isZeroOrderPath_velocityTerm (hp : IsBddPairPath e fun t => (0, A t - A₀))
    {p q : ℝ → ℝ} (hp' : ∀ j, IsBddSmooth j p) (hq : ∀ j, IsBddSmooth j q) :
    ∃ B, IsZeroOrderPath hA₀ (velocityTerm P π hA₀ hA p q) B := by
  obtain ⟨_, hD, -⟩ := exists_pathTerms P π hA₀ hA hp
  obtain ⟨_, hG⟩ := (isJetBounded_gradientDerivEnd P π hA₀).neg.exists_isZeroOrderPath hA₀
  obtain ⟨_, h0⟩ := (isJetBounded_functionEnd (e := e)).exists_isZeroOrderPath hA₀
  obtain ⟨_, h1⟩ := (isJetBounded_formPart (e := e)).exists_isZeroOrderPath hA₀
  have hone : ∀ j, IsBddSmooth j fun _ : ℝ => (-1 : ℝ) := fun j => isBddSmooth_const _ j
  obtain ⟨_, hD'⟩ := hD.exists_smul hone
  obtain ⟨_, hpn⟩ := h0.exists_smul (s := fun t => -p t) fun j => by
    simpa using (hp' j).map (-ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨_, hqn⟩ := h1.exists_smul (s := fun t => -q t) fun j => by
    simpa using (hq j).map (-ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨_, ha⟩ := hD'.exists_add hG
  obtain ⟨_, hb⟩ := ha.exists_add hpn
  obtain ⟨B, hB⟩ := hb.exists_add hqn
  refine ⟨B, ?_⟩
  convert hB using 1
  funext t
  simp only [velocityTerm, hessianEnd, neg_smul, one_smul]
  abel

variable {β : Form M} (hβ : IsConnection β)

/-- The shifted end of the Hessian. -/
def shiftedHessianEnd (p q : ℝ) : End ℝ (PairFields e) :=
  hessianEnd P π hβ + (p • (functionEnd : End ℝ (PairFields e)) + q • (formPart : End ℝ (PairFields e)))

omit [ConnectedSpace M] in
/-- **The ends are injective with a gap.**  At a non-degenerate point there is `μ > 0` such that
for `|p|, |q| ≤ a` every eigenvalue of `L + p P₀ + q P₁` is `p` or is at least `μ - a`. -/
theorem exists_shiftedEndBasis (hnd : IsNondegenerate P π β) : ∃ μ > 0, ∀ p q a : ℝ, |p| ≤ a → |q| ≤ a →
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion (PairFields e))) (ev : ι → PairFields e)
      (lam : ι → ℝ), (∀ k, toCompletion (ev k) = b k) ∧
        (∀ k, shiftedHessianEnd P π hβ p q (ev k) = lam k • ev k) ∧
        (∀ k, lam k = p ∨ μ - a ≤ |lam k|) ∧ ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k| := by
  have hL := solvableOperator_hessianEnd P π hβ
  obtain ⟨ι₀, b₀, ev₀, lam₀, hb₀, heig₀, hfin₀⟩ := exists_eigenBasis hL.toRegularOperator
  -- the eigenvalues other than zero stay away from zero
  obtain ⟨μ, hμ, hgap⟩ : ∃ μ > 0, ∀ k, lam₀ k ≠ 0 → μ ≤ |lam₀ k| := by
    classical
    obtain ⟨μ, hμ, h⟩ := exists_gap (lam := fun k => if lam₀ k = 0 then 1 else lam₀ k)
      (fun k => by split_ifs with h <;> simp [h]) fun N => by
        obtain ⟨F, hF⟩ := hfin₀ (|N| + 1)
        refine ⟨F, fun k hk => ?_⟩
        have h := hF k hk
        rw [if_neg fun h0 => by rw [h0, abs_zero] at h; linarith [abs_nonneg N]]
        linarith [le_abs_self N]
    exact ⟨μ, hμ, fun k hk => by simpa [hk] using h k⟩
  refine ⟨μ, hμ, fun p q a hp hq => ?_⟩
  set J : End ℝ (PairFields e) := p • (functionEnd : End ℝ (PairFields e)) +
    q • (formPart : End ℝ (PairFields e)) with hJ
  have hJb : IsJetBounded J :=
    (isJetBounded_functionEnd.smul p).add (isJetBounded_formPart.smul q)
  have hJs : J.IsSymmetric :=
    (isSymmetric_functionEnd.smul (RCLike.conj_to_real)).add
      (isSymmetric_formPart.smul (RCLike.conj_to_real))
  have hT : SpectralFlow.SolvableOperator (shiftedHessianEnd P π hβ p q) := by
    obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hβ
    rw [shiftedHessianEnd, hessianEnd, add_assoc]
    exact solvableOperator_add_of_jetBounded inner_imaginarySymbol imaginarySymbol_clifford hY hD
      (isSymmetric_extendedHessianEnd hβ) ((isSymmetric_gradientDerivEnd P π hβ).add hJs)
      ((isJetBounded_gradientDerivEnd P π hβ).add hJb).exists_norm_le (k := 2)
      ((isJetBounded_gradientDerivEnd P π hβ).add hJb).exists_jetNorm_le
  obtain ⟨ι, b, ev, lam, hb, heig, hfin⟩ := exists_eigenBasis hT.toRegularOperator
  refine ⟨ι, b, ev, lam, hb, heig, fun k => ?_, hfin⟩
  by_contra hk
  rw [not_or, not_le] at hk
  obtain ⟨hkp, hka⟩ := hk
  have hcoef : ∀ (w : PairFields e) l,
      ⟪b₀ l, (hessianEnd P π hβ w : Completion (PairFields e))⟫ =
        lam₀ l * ⟪b₀ l, (w : Completion (PairFields e))⟫ := fun w l => by
    rw [← hb₀, Completion.inner_coe, Completion.inner_coe, ← hL.isSymmetric, heig₀,
      real_inner_smul_left]
  -- the shift keeps the parallel functions
  have hker : ∀ l, lam₀ l = 0 → J (ev₀ l) = p • ev₀ l := fun l hl => by
    have h0 : hessian P π β (toPair (ev₀ l)) = 0 := by
      rw [← toPair_hessianEnd P π hβ, heig₀, hl, zero_smul, map_zero]
    have h2 := (hnd _ (isSmoothPair_toPair _) h0).1
    refine toPair_injective ?_
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul,
      map_smul, toPair_functionEnd, toPair_formPart, map_smul]
    refine Prod.ext ?_ ?_ <;> simp [h2]
  have horth : ∀ l, lam₀ l = 0 → ⟪b₀ l, (ev k : Completion (PairFields e))⟫ = 0 := fun l hl => by
    have h1 : ⟪ev₀ l, shiftedHessianEnd P π hβ p q (ev k)⟫ =
        p * ⟪ev₀ l, ev k⟫ := by
      rw [← hT.isSymmetric, shiftedHessianEnd, LinearMap.add_apply, heig₀, hl, zero_smul,
        zero_add, hker l hl, real_inner_smul_left]
    rw [heig, real_inner_smul_right] at h1
    rw [← hb₀, Completion.inner_coe]
    exact (mul_eq_mul_right_iff.1 h1).resolve_left hkp
  have hJn : ‖J (ev k)‖ ≤ a * ‖ev k‖ := by
    have h0 : ⟪functionEnd (ev k), formPart (ev k)⟫ = 0 := by
      rw [isSymmetric_functionEnd]
      refine (congrArg _ (toPair_injective (a₂ := 0) ?_)).trans (inner_zero_right _)
      rw [toPair_functionEnd, toPair_formPart, map_zero]
      rfl
    have hsq : ∀ c d : ℝ, ‖c • functionEnd (ev k) + d • formPart (ev k)‖ ^ 2 =
        c ^ 2 * ‖functionEnd (ev k)‖ ^ 2 + d ^ 2 * ‖formPart (ev k)‖ ^ 2 := fun c d => by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h0, norm_smul, norm_smul,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    have h1 := hsq 1 1
    rw [one_smul, one_smul, show functionEnd (ev k) + formPart (ev k) = ev k by
      simp [functionEnd]] at h1
    have ha : 0 ≤ a := (abs_nonneg p).trans hp
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).1 ?_
    show ‖p • functionEnd (ev k) + q • formPart (ev k)‖ ^ 2 ≤ _
    rw [hsq, mul_pow, h1]
    nlinarith [mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2)
        (sq_nonneg ‖functionEnd (ev k)‖),
      mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 hq).1 (abs_le.1 hq).2)
        (sq_nonneg ‖formPart (ev k)‖)]
  have hlow : μ * ‖ev k‖ ≤ ‖hessianEnd P π hβ (ev k)‖ := by
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
    rw [mul_pow, ← Completion.norm_coe (ev k), ← Completion.norm_coe (hessianEnd P π hβ (ev k))]
    have hs := fun w : Completion (PairFields e) => b₀.hasSum_inner_mul_inner w w
    simp only [real_inner_self_eq_norm_sq] at hs
    refine hasSum_le (fun l => ?_) ((hs _).mul_left (μ ^ 2)) (hs _)
    simp only [real_inner_comm (b₀ l), hcoef]
    rcases eq_or_ne (lam₀ l) 0 with h | h
    · simp [h, horth l h]
    · nlinarith [sq_abs (lam₀ l), pow_le_pow_left₀ hμ.le (hgap l h) 2,
        mul_self_nonneg ⟪b₀ l, (ev k : Completion (PairFields e))⟫]
  have hne : 0 < ‖ev k‖ := by
    rw [← Completion.norm_coe, show (ev k : Completion (PairFields e)) = b k from hb k]
    exact norm_pos_iff.2 (b.orthonormal.ne_zero k)
  have hupper : ‖hessianEnd P π hβ (ev k)‖ ≤ (|lam k| + a) * ‖ev k‖ := by
    have h : hessianEnd P π hβ (ev k) = lam k • ev k - J (ev k) := by
      rw [← heig k, shiftedHessianEnd, LinearMap.add_apply, add_sub_cancel_right]
    rw [h, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_smul _ _).le hJn)
  have := le_of_mul_le_mul_right (hlow.trans hupper) hne
  linarith

omit [ConnectedSpace M] in
/-- The end `L + p P₀ + q P₁` against the extended Hessian at a fixed connection. -/
theorem exists_shiftedEnd {A₀ c : Form M} (hA₀ : IsConnection A₀) (hc : IsConnection c)
    (hnd : IsNondegenerate P π c) (p q : ℝ)
    (hinj : Function.Injective (shiftedHessianEnd P π hc p q)) :
    ∃ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Bc u =
        ((extendedHessianEnd hA₀ u - shiftedHessianEnd P π hc p q u : PairFields e) :
          Completion (PairFields e))) ∧
      (∀ x y, ⟪Bc x, y⟫ = ⟪x, Bc y⟫) ∧
      ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion (PairFields e))) (ev : ι → PairFields e)
        (lam : ι → ℝ), (∀ k, toCompletion (ev k) = b k) ∧
          (∀ k, (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) (ev k) + Bc (b k) = lam k • b k) ∧
          (∀ k, lam k ≠ 0) ∧ ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k| := by
  set J : End ℝ (PairFields e) := extendedHessianEnd hA₀ - shiftedHessianEnd P π hc p q with hJ
  have hJb : IsJetBounded J := by
    have h := (((isJetBounded_hessianEnd_sub hA₀ P π hc).add
      (isJetBounded_gradientDerivEnd P π hA₀)).add
        ((isJetBounded_functionEnd.smul p).add (isJetBounded_formPart.smul q))).neg
    convert h using 1
    simp only [hJ, shiftedHessianEnd, hessianEnd]
    abel
  have hJs : J.IsSymmetric := (isSymmetric_extendedHessianEnd hA₀).sub
    ((solvableOperator_hessianEnd P π hc).isSymmetric.add
      ((isSymmetric_functionEnd.smul (RCLike.conj_to_real)).add
        (isSymmetric_formPart.smul (RCLike.conj_to_real))))
  refine ⟨hJb.extension, fun u => IsJetBounded.extension_coe hJb u,
    hJb.inner_extension hJs, ?_⟩
  obtain ⟨μ, -, hμ⟩ := exists_shiftedEndBasis P π hc hnd
  obtain ⟨ι, b, ev, lam, hb, heig, -, hfin⟩ :=
    hμ p q (|p| + |q|) (le_add_of_nonneg_right (abs_nonneg q))
      (le_add_of_nonneg_left (abs_nonneg p))
  refine ⟨ι, b, ev, fun k => -lam k, hb, fun k => ?_, fun k h0 => ?_,
    fun N => by simpa using hfin N⟩
  · rw [← hb k, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
      toCompletion_apply, IsJetBounded.extension_coe, ← Completion.coe_neg, ← Completion.coe_add,
      ← Completion.coe_smul]
    congr 1
    simp only [hJ, LinearMap.sub_apply, heig, neg_smul]
    abel
  · refine b.orthonormal.ne_zero k ?_
    rw [← hb k, show ev k = 0 from hinj (by rw [heig, neg_eq_zero.1 h0, zero_smul, map_zero]),
      map_zero]

end Projections

end FarTopology.InstantonClosed
