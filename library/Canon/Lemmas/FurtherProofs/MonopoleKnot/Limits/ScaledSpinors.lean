/-
Local limits of scaled spinors of monopoles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.LocalLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FamilyLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.LinearLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.System
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.GaugeLimits

/-!
# Limits of scaled spinors

The Dirac equation is linear in the spinor.  So if monopoles converge near a point after gauge
transformations, then multiples of their spinors which are bounded in square mean have a limit too,
and this limit is zero near the point if it is zero on an open set.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.HasLocalLimit.exists_subseq_tendsto_norm_spinor`: local
  limits of scaled spinors.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Filter SmoothConvergence WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The spinor of a pair. -/
private def spinorPart : PairSpace →L[ℝ] PairSpace := LinearMap.toContinuousLinearMap
  { toFun p := toLp 2 (0, p.snd)
    map_add' _ _ := ofLp_injective 2 (Prod.ext (add_zero _).symm rfl)
    map_smul' _ _ := ofLp_injective 2 (Prod.ext (smul_zero _).symm rfl) }

private theorem norm_spinorPart (p : PairSpace) : ‖spinorPart p‖ = ‖p.snd‖ :=
  WithLp.norm_toLp_snd ..

/-- Multiples of solutions of linear equations are solutions. -/
private theorem sum_frameDeriv_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : Fin 4 → (x : M) → TangentSpace I x} {f : M → V}
    {y : M} (hf : MDifferentiableAt I 𝓘(ℝ, V) f y) (c : ℝ) {A : Fin 4 → V →L[ℝ] W} {B : V →L[ℝ] W}
    (h : ∑ i, A i (frameDeriv e i f y) + B (f y) = 0) :
    ∑ i, A i (frameDeriv e i (fun y => c • f y) y) + B (c • f y) = 0 := by
  have h1 (i : Fin 4) : frameDeriv e i (fun y => c • f y) y = c • frameDeriv e i f y :=
    frameDeriv_clm_apply e i (c • .id ℝ V) hf
  simp only [h1, map_smul]
  rw [← Finset.smul_sum, ← smul_add, h, smul_zero]

namespace SpincBundle

section Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

omit [FiniteDimensional ℝ E] in
/-- Pairs which agree near a point agree there in the frames of another metric. -/
private theorem stretchPair_congr {G : T.Stretch} {u w : M → PairSpace} {x : M} (h : u =ᶠ[𝓝 x] w) :
    stretchPair G u =ᶠ[𝓝 x] stretchPair G w := h.mono fun y hy => by
  refine congrArg₂ (fun (a : PiLp 2 fun _ : Fin 4 => ℝ) p => toLp 2 (a, p)) ?_ (congrArg _ hy)
  ext i
  rw [G.components_apply, G.components_apply, hy]

/-- The sizes of multiples of a spinor. -/
private theorem continuous_norm_smul_snd {u : M → PairSpace} (hu : S.pairs.IsSmooth u) (c : ℝ) :
    Continuous fun y => ‖c • (u y).snd‖ := by
  simp only [norm_smul]
  exact continuous_const.mul (MetricBundle.isSmooth_prod.1 hu).2.continuous_norm

/-- The Dirac operator for a transform under a map which is defined near the point. -/
private theorem equation_gauge_snd (G : T.Stretch) {g : M → ℂ} {u : M → PairSpace} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (h1 : ∀ᶠ y in 𝓝 x, ‖g y‖ = 1)
    (hu : S.pairs.IsSmooth u) :
    (S.theory.equation G (gauge T g u) x).snd = phase (g x) (S.theory.equation G u x).snd := by
  have h2 := (MetricBundle.isDiffAt_prod.1 ((S.isSmooth_stretchPair G hu).isDiffAt x)).2
  have h3 := (S.stretch G).dirac_phase (a := fun y => (stretchPair G u y).fst) hg h1 h2
  rw [S.theory_equation, stretchPair_gauge]
  exact h3

set_option maxSynthPendingDepth 3 in
/-- **The Dirac equation in a gauge** is linear in the spinor. -/
private theorem exists_spinor_system [BoundarylessManifold I M] (S : SpincBundle T)
    {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) (l₀ : Λ) (k : T.Index) :
    ∃ (A : Λ → Fin 4 → T.piece k → PairSpace →L[ℝ] PairSpace)
      (Z : Λ → T.piece k → PairSpace →L[ℝ] PairSpace)
      (q : Λ → T.piece k → PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace),
      (∀ i, ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞
        fun z : Λ × T.piece k => A z.1 i z.2) ∧
      ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞
        (fun z : Λ × T.piece k => Z z.1 z.2) ∧
      ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace →L[ℝ] PairSpace) ∞
        (fun z : Λ × T.piece k => q z.1 z.2) ∧
      (∀ i x, A l₀ i x = pairSymbol i) ∧
      ∀ l u, S.pairs.IsSmooth u → ∀ x : T.piece k, (S.theory.equation (G l) u x).snd = 0 →
        let w := fun y : T.piece k => S.pairs.read k (stretchPair (G l₀) u) y
        ∑ i, A l i x (frameDeriv ((T.stretch (G l₀)).gaugeFrame k) i
          (fun y => spinorPart (w y)) x) + (Z l x + q l x (w x)) (spinorPart (w x)) = 0 := by
  obtain ⟨A, Z, q, s, hA, hZ, hq, -, hA0, -, h⟩ := S.exists_system hG l₀ k
  let P : PairSpace →L[ℝ] PairSpace := .id ℝ PairSpace - (2 : ℝ) • spinorPart
  refine ⟨A, Z, fun l x => (q l x).flip + q l x ∘L P, hA, hZ, ?_, hA0, fun l u hu x hx => ?_⟩
  · exact ((ContinuousLinearMap.flipₗᵢ ℝ PairSpace PairSpace
      PairSpace).toContinuousLinearEquiv.contDiff.contMDiff.comp hq).add
        (hq.clm_comp contMDiff_const)
  · intro w
    let u' := gauge T (fun _ => -1) u
    have hu' : S.pairs.IsSmooth u' := isSmooth_gauge hu contMDiff_const (by simp)
    have hw : MDifferentiableAt I 𝓘(ℝ, PairSpace) w x :=
      ((S.isSmooth_stretchPair (G l₀) hu k).comp_contMDiff contMDiff_subtype_val
        fun y => y.2).mdifferentiable (by simp) x
    have h0 : gaugeForm T (fun _ : M => (-1 : ℂ)) = 0 := by
      funext y
      ext i
      simp [gaugeForm, frameDeriv_fun_const]
    have hf : (fun y => (u' y).fst) = fun y => (u y).fst :=
      funext fun y => (congrArg ((u y).fst - ·) (congrFun h0 y)).trans (sub_zero _)
    have hs (p : ℍ[ℝ]) : phase (-1) p = p - (2 : ℝ) • p := by
      rw [map_neg, LinearMap.neg_apply, phase_one, two_smul, sub_add_cancel_left]
    have h1 (y : T.piece k) : S.pairs.read k (stretchPair (G l₀) u') y = P (w y) := by
      refine ofLp_injective 2 (Prod.ext ?_ ((congrArg (S.plus.turn k y) (hs _)).trans ?_))
      · refine (congrArg (fun a => (MetricBundle.trivial T ℝ).forms.turn k y
          ((G l₀).components a y)) hf).trans ?_
        exact ((congrArg (_ - ·) (smul_zero _)).trans (sub_zero _)).symm
      · exact (map_sub _ _ _).trans (congrArg (_ - ·) (map_smul _ _ _))
    have h2 : S.theory.equation (G l) u' x = S.theory.equation (G l) u x := by
      rw [theory_equation_gauge _ contMDiff_const (by simp) hu]
      exact ofLp_injective 2 (Prod.ext rfl ((congrArg (phase (-1)) hx).trans
        ((map_zero _).trans hx.symm)))
    have h3 : S.theory.fixing (G l₀) 0 u' x = S.theory.fixing (G l₀) 0 u x := by
      have h3 (p : ℍ[ℝ]) : ⟪phase Complex.I (0 : ℍ[ℝ]), p⟫ = 0 := by rw [map_zero, inner_zero_left]
      refine congrArg (fun r : ℝ => toLp 2 (toLp 2 (Fin.cons (α := fun _ : Fin 4 => ℝ) r 0),
        (0 : ℍ[ℝ]))) (congrArg₂ (· + ·) ?_ ((h3 _).trans (h3 _).symm))
      exact congrArg (fun a => (MetricBundle.trivial (T.stretch (G l₀)) ℝ).divergence
        ((G l₀).components a) x) hf
    let e := (T.stretch (G l₀)).gaugeFrame k
    have h4 (L : PairSpace →L[ℝ] PairSpace) (i : Fin 4) :
        frameDeriv e i (fun y => L (w y)) x = L (frameDeriv e i w x) :=
      frameDeriv_clm_apply _ _ L hw
    have h5 (f : T.piece k → PairSpace) (hf : f = fun y => P (w y)) :
        ∑ i, A l i x (frameDeriv e i f x) + Z l x (f x) + q l x (f x) (f x) + s l x =
          ∑ i, A l i x (P (frameDeriv e i w x)) + Z l x (P (w x)) + q l x (P (w x)) (P (w x)) +
            s l x := by
      rw [hf]
      exact congrArg (· + _ + _ + _) (Finset.sum_congr rfl fun i _ => congrArg (A l i x) (h4 P i))
    have h6 := (h l u hu x).trans ((congrArg (S.targets.turn k x)
      (congrArg₂ (· + ·) h2 h3).symm).trans ((h l u' hu' x).symm.trans (h5 _ (funext h1))))
    refine (congrArg (· + _) (Finset.sum_congr rfl fun i _ =>
      congrArg (A l i x) (h4 spinorPart i))).trans ?_
    refine (smul_eq_zero.1 (Eq.trans ?_ (sub_eq_zero.2 h6))).resolve_left (two_ne_zero (α := ℝ))
    have hP (p : PairSpace) : P p = p - (2 : ℝ) • spinorPart p := rfl
    simp only [hP, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_add, Finset.smul_sum,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, Finset.sum_sub_distrib]
    module

end Equation

section Limits

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- Pairs which converge do so in a gauge and the frame of another metric. -/
private theorem tendstoNearM_read_stretchPair (G : T.Stretch) {u : ℕ → M → PairSpace}
    {v : M → PairSpace} {k : T.Index} {x : T.piece k}
    (h : S.pairs.TendstoSmoothlyAt atTop u v x) :
    TendstoNearM I atTop (fun n (y : T.piece k) => S.pairs.read k (stretchPair G (u n)) y)
      (fun y : T.piece k => S.pairs.read k (stretchPair G v) y) x := by
  have h1 : TendstoNearM I atTop (fun (_ : ℕ) y i j => G.turned k y i j)
      (fun y i j => G.turned k y i j) (x : M) := tendstoNearM_const (T.isOpen_source k) x.2
    (contMDiffOn_pi_space.2 fun i => contMDiffOn_pi_space.2 fun j => G.contMDiffOn_turned k i j)
  have h2 : ContDiff ℝ ∞ fun p : (Fin 4 → Fin 4 → ℝ) × PairSpace =>
      (toLp 2 (toLp 2 fun i => ∑ j, p.1 i j * p.2.fst j, p.2.snd) : PairSpace) := by
    have h3 : ContDiff ℝ ∞ (prodContinuousLinearEquiv 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).symm :=
      ContinuousLinearEquiv.contDiff _
    refine h3.comp (ContDiff.prodMk
      (PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => ContDiff.sum fun j _ => ?_)) ?_)
    · exact ((contDiff_apply_apply ℝ ℝ i j).comp contDiff_fst).mul
        (((PiLp.proj 2 (fun _ : Fin 4 => ℝ) j : _ →L[ℝ] ℝ) ∘L
          WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contDiff.comp contDiff_snd)
    · exact (WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contDiff.comp contDiff_snd
  have h3 (w : M → PairSpace) (y : M) : S.pairs.read k (stretchPair G w) y =
      toLp 2 (toLp 2 fun i => ∑ j, G.turned k y i j * (S.pairs.read k w y).fst j,
        (S.pairs.read k w y).snd) :=
    ofLp_injective 2 (Prod.ext (PiLp.ext fun i =>
      (MetricBundle.trivial T ℝ).read_components G k (fun y => (w y).fst) y i) rfl)
  exact ((h1.comp₂ ((MetricBundle.tendstoSmoothlyAt_iff x.2).1 h)
    (Φ := fun A p => toLp 2 (toLp 2 fun i => ∑ j, A i j * p.fst j, p.snd)) h2).congr univ_mem
      (Eventually.of_forall fun n y _ => h3 _ y) fun y _ => h3 _ y).comp_right isOpen_univ
        (mem_univ _) contMDiff_subtype_val.contMDiffOn

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

/-- Functions in a gauge and the volume of another metric are bounded in square mean. -/
private theorem exists_eLpNorm_le (G : T.Stretch) {K : Set M} (hK : IsCompact K) (k : T.Index)
    (C : ℝ) : ∃ D : ℝ≥0, ∀ f : M → ℝ, Continuous f → ∫ y in K, f y ^ 2 ∂T.volume ≤ C →
      eLpNorm (fun y : T.piece k => f y) 2
        ((frameVolume ((T.stretch G).gaugeFrame k)).restrict (Subtype.val ⁻¹' K)) ≤ D := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image
    (G.continuous_det.inv₀ fun x => (G.det_pos x).ne').continuousOn
  have h1 : (T.stretch G).volume.restrict K ≤ (B.toNNReal : ℝ≥0∞) • T.volume.restrict K := by
    rw [G.volume_stretch, restrict_withDensity hK.measurableSet, ← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem hK.measurableSet).mono fun x hx =>
      ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem _ hx)))
  refine ⟨1 + B.toNNReal * C.toNNReal, fun f hf hC => ?_⟩
  have hv := (T.stretch G).measurableEmbedding_val k
  have h2 (X : ℝ≥0∞) : X ≤ 1 + X ^ 2 := by
    rcases le_total X 1 with h | h
    · exact h.trans le_self_add
    · exact (le_self_pow₀ h two_ne_zero).trans le_add_self
  have h3 : eLpNorm (fun z : T.piece k => f z) 2
      ((frameVolume ((T.stretch G).gaugeFrame k)).restrict (Subtype.val ⁻¹' K)) ≤
        eLpNorm f 2 ((B.toNNReal : ℝ≥0∞) • T.volume.restrict K) := by
    refine (hv.eLpNorm_map_measure (g := f)).symm.trans_le (eLpNorm_mono_measure f ?_)
    exact ((hv.restrict_map _ K).symm.trans (congrArg (Measure.restrict · K)
      ((T.stretch G).map_frameVolume_gaugeFrame k))).trans_le
        ((Measure.restrict_mono_measure Measure.restrict_le_self K).trans h1)
  have h4 : ∫⁻ x in K, ‖f x‖ₑ ^ 2 ∂T.volume ≤ ENNReal.ofReal C := by
    refine Eq.trans_le ?_ ((ofReal_integral_eq_lintegral_ofReal
      ((hf.pow 2).continuousOn.integrableOn_compact hK) (ae_of_all _ fun x =>
        sq_nonneg (f x))).symm.trans_le (ENNReal.ofReal_le_ofReal hC))
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    rfl
  refine h3.trans ((h2 _).trans ?_)
  rw [eLpNorm_two_sq, lintegral_smul_measure, smul_eq_mul]
  push_cast
  gcongr
  exact h4

omit [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] in
/-- Smooth pairs in the frame of a gauge for another metric. -/
private theorem contMDiff_read_stretchPair (G : T.Stretch) {u : M → PairSpace}
    (hu : S.pairs.IsSmooth u) (k : T.Index) : ContMDiff I 𝓘(ℝ, PairSpace) ∞
      fun y : T.piece k => S.pairs.read k (stretchPair G u) y := by
  have h : ContMDiffOn I 𝓘(ℝ, PairSpace) ∞ (S.pairs.read k (stretchPair G u)) (T.source k) :=
    (S.isSmooth_stretchPair G hu k).congr fun y _ => (S.pairs_turn_stretch G k y _).symm
  exact h.comp_contMDiff contMDiff_subtype_val fun y => y.2

set_option maxSynthPendingDepth 3 in
/-- **Scaled spinors** for connections which converge. -/
private theorem exists_subseq_of_tendsto {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    {l : ℕ → Λ} {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀)) {u : ℕ → M → PairSpace}
    (hu : ∀ n, S.pairs.IsSmooth (u n)) {v : M → PairSpace} (hv : S.pairs.IsSmooth v) {K : Set M}
    (hK : IsCompact K) {x : M} (hx : K ∈ 𝓝 x)
    (hlim : ∀ y ∈ K, S.pairs.TendstoSmoothlyAt atTop u v y)
    (heq : ∀ n, ∀ y ∈ K, (S.theory.equation (G (l n)) (u n) y).snd = 0) {t : ℕ → ℝ} {C : ℝ}
    (hC : ∀ n, ∫ y in K, ‖t n • (u n y).snd‖ ^ 2 ∂T.volume ≤ C) :
    ∃ (s : Set M) (φ : ℕ → ℕ) (f : M → ℝ), IsOpen s ∧ x ∈ s ∧ StrictMono φ ∧
      TendstoUniformlyOn (fun n y => ‖t (φ n) • (u (φ n) y).snd‖ ^ 2) f atTop s ∧
      ∀ U ⊆ s, IsOpen U → U.Nonempty → EqOn f 0 U → EqOn f 0 s := by
  set k := T.index x
  obtain ⟨A, Z, q, hA, hZ, hq, hA0, hsys⟩ := S.exists_spinor_system hG l₀ k
  have he := (T.stretch (G l₀)).isLocalFrameOn_gaugeFrame k
  set e := (T.stretch (G l₀)).gaugeFrame k
  have := (T.stretch (G l₀)).sigmaCompactSpace_piece k
  have hE4 : Module.finrank ℝ E = 4 := (Module.finrank_eq_card_basis
    ((T.isLocalFrameOn_gauge k).toBasisAt (T.mem_source_index x))).trans (Fintype.card_fin 4)
  let R (u : M → PairSpace) (y : T.piece k) : PairSpace := S.pairs.read k (stretchPair (G l₀) u) y
  have hR {u : M → PairSpace} (hu : S.pairs.IsSmooth u) : ContMDiff I 𝓘(ℝ, PairSpace) ∞ (R u) :=
    contMDiff_read_stretchPair (G l₀) hu k
  set O : Set (T.piece k) := Subtype.val ⁻¹' interior K
  have hO : IsOpen O := isOpen_interior.preimage continuous_subtype_val
  have hxO : (⟨x, T.mem_source_index x⟩ : T.piece k) ∈ O := mem_interior_iff_mem_nhds.2 hx
  have hc {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Λ → T.piece k → F}
      (hf : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, F) ∞ fun z : Λ × T.piece k => f z.1 z.2) (l : Λ) :
      ContMDiff I 𝓘(ℝ, F) ∞ (f l) := hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hRlim (y : T.piece k) (hy : y ∈ O) : TendstoNearM I atTop (fun n => R (u n)) (R v) y :=
    tendstoNearM_read_stretchPair (G l₀) (hlim y (interior_subset hy))
  have hA' (j : ℕ) (L : Set (T.piece k)) (hL : IsCompact L) (i : Fin 4) :
      IsSupClose e L j atTop (fun n => A (l n) i) fun _ _ => pairSymbol i :=
    (isSupClose_of_contMDiff he (hA i) hl hL j).congr fun n =>
      congrArg (supSize e L j) (funext fun y => congrArg (A (l n) i y - ·) (hA0 i y))
  have hB' (j : ℕ) (L : Set (T.piece k)) (hLO : L ⊆ O) (hL : IsCompact L) :
      IsSupCauchy e L j fun n y => Z (l n) y + q (l n) y (R (u n) y) := by
    refine ((isSupClose_of_contMDiff he hZ hl hL j).isSupCauchy he (fun n => hc hZ (l n))
      (hc hZ l₀)).add he (fun n => hc hZ (l n)) (fun n => (hc hq (l n)).clm_apply (hR (hu n))) ?_
    exact ((isSupClose_of_contMDiff he hq hl hL j).isSupCauchy he (fun n => hc hq (l n))
      (hc hq l₀)).bilin he (fun n => hc hq (l n)) hL (.id ℝ _) (fun n => hR (hu n))
        ((isSupClose_of_tendstoNearM he hL (fun y hy => hRlim y (hLO hy)) j).isSupCauchy he
          (fun n => hR (hu n)) (hR hv))
  have hnorm (n : ℕ) (y : T.piece k) :
      ‖t n • spinorPart (R (u n) y)‖ = ‖t n • (u n y).snd‖ := by
    rw [norm_smul, norm_smul, norm_spinorPart]
    exact congrArg (_ * ·) ((S.plus.turn k y).norm_map _)
  have hsize (L : Set (T.piece k)) (hLO : L ⊆ O) (_ : IsCompact L) :
      ∃ D : ℝ≥0, ∀ n, sobolevSize e L 0 (fun y => t n • spinorPart (R (u n) y)) ≤ D := by
    obtain ⟨D, hD⟩ := exists_eLpNorm_le (G l₀) hK k C
    refine ⟨D, fun n => Eq.trans_le (eLpNorm_congr_norm_ae (ae_of_all _ fun y => ?_))
      ((eLpNorm_mono_measure _ (Measure.restrict_mono (hLO.trans (preimage_mono interior_subset))
        le_rfl)).trans (hD (fun y => ‖t n • (u n y).snd‖) ?_ (hC n)))⟩
    · exact (hnorm n y).trans (norm_norm _).symm
    · exact continuous_norm_smul_snd (hu n) (t n)
  obtain ⟨s, φ, f, hs, hxs, hφ, hlimf, hf⟩ := exists_subseq_of_linear hE4 he
    isDiracSymbol_pairSymbol hO (A := fun n => A (l n))
    (fun n i => hc (f := fun l => A l i) (hA i) (l n))
    (fun n => (hc hZ (l n)).add ((hc hq (l n)).clm_apply (hR (hu n)))) (fun j L _ => hA' j L) hB'
    (fun n => (t n • spinorPart).contMDiff.comp (hR (hu n)))
    (fun n y hy => sum_frameDeriv_const_smul ((spinorPart.contMDiff.comp
      (hR (hu n))).mdifferentiable (by simp) y) _ (hsys (l n) (u n) (hu n) y
        (heq n y (interior_subset hy)))) hsize hxO
  have hext (y : T.piece k) : Function.extend Subtype.val f 0 (y : M) = f y :=
    Subtype.val_injective.extend_apply f 0 y
  refine ⟨Subtype.val '' s, φ, Function.extend Subtype.val f 0,
    (T.isOpen_source k).isOpenMap_subtype_val s hs, mem_image_of_mem _ hxs, hφ,
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_, fun U hUs hU hU0 h0 => ?_⟩
  · refine (Metric.tendstoUniformlyOn_iff.1 hlimf ε hε).mono fun n hn => ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (congrArg₂ dist (hext y) (congrArg (· ^ 2) (hnorm (φ n) y).symm)).trans_lt (hn y hy)
  · have h1 := hf (Subtype.val ⁻¹' U) (fun y hy => ?_) (hU.preimage continuous_subtype_val) ?_
      fun y hy => (hext y).symm.trans (h0 hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact (hext y).trans (h1 hy)
    · obtain ⟨z, hz, hzy⟩ := hUs hy
      exact Subtype.val_injective hzy ▸ hz
    · obtain ⟨y, hy⟩ := hU0
      obtain ⟨z, -, rfl⟩ := hUs hy
      exact ⟨z, hy⟩

/-- **Local limits of scaled spinors.**  If monopoles have a local limit, then multiples of their
spinors which are bounded in square mean converge near the point, and the limit is zero if it is
zero on an open set. -/
theorem HasLocalLimit.exists_subseq_tendsto_norm_spinor {G : Λ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) {l : ℕ → Λ} {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀))
    {v : ℕ → M → PairSpace} (hv : ∀ n, S.pairs.IsSmooth (v n)) {K : Set M} (hK : IsCompact K)
    {x : M} (hx : K ∈ 𝓝 x) (h : S.HasLocalLimit v x)
    (heq : ∀ᶠ n in atTop, ∀ y ∈ K, (S.theory.equation (G (l n)) (v n) y).snd = 0) {t : ℕ → ℝ}
    {C : ℝ} (hC : ∀ᶠ n in atTop, ∫ y in K, ‖t n • (v n y).snd‖ ^ 2 ∂T.volume ≤ C) :
    ∃ (s : Set M) (φ : ℕ → ℕ) (f : M → ℝ), IsOpen s ∧ x ∈ s ∧ StrictMono φ ∧
      TendstoUniformlyOn (fun n y => ‖t (φ n) • (v (φ n) y).snd‖ ^ 2) f atTop s ∧
      ∀ U ⊆ s, IsOpen U → U.Nonempty → EqOn f 0 U → EqOn f 0 s := by
  obtain ⟨s, ψ, g, v₀, hs, hxs, hψ, hg, hv₀, hlim⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (heq.and hC)
  have hψN : StrictMono fun n => ψ (n + N) := hψ.comp (strictMono_id.add_const N)
  have hle (n : ℕ) : N ≤ ψ (n + N) := le_add_self.trans (hψ.le_apply)
  have hgv (n : ℕ) (y : M) (hy : y ∈ s) : S.pairs.IsSmoothAt (gauge T (g n) (v (ψ n))) y :=
    isSmoothAt_gauge ((hg n).1.contMDiffAt (hs.mem_nhds hy))
      (norm_ne_zero_iff.1 (by simp [(hg n).2 y hy])) ((hv _).isSmoothAt y)
  -- the pairs are cut off
  obtain ⟨χ, -, hχs⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (hs.mem_nhds hxs)
  obtain ⟨O, hO1, hO, hxO⟩ := eventually_nhds_iff.1 χ.eventuallyEq_one
  have hOs : O ⊆ s := fun y hy => hχs (subset_tsupport _ (by simp [hO1 y hy]))
  have hcut {u : M → PairSpace} (hu : ∀ y ∈ s, S.pairs.IsSmoothAt u y) :
      S.pairs.IsSmooth fun y => χ y • u y := by
    refine MetricBundle.isSmooth_iff.2 fun y => ?_
    by_cases hy : y ∈ s
    · exact .smul χ.contMDiffAt (hu y hy)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hχs h)] with z hz
      exact (congrArg (· • u z) hz).trans (zero_smul ℝ _)
  have hcutO (u : M → PairSpace) : EqOn (fun y => χ y • u y) u O := fun y hy => by simp [hO1 y hy]
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨K', hK', hxK', hK'O⟩ := exists_compact_subset (hO.inter isOpen_interior)
    ⟨hxO, mem_interior_iff_mem_nhds.2 hx⟩
  have hlim' (y : M) (hy : y ∈ O) : S.pairs.TendstoSmoothlyAt atTop
      (fun n y => χ y • gauge T (g (n + N)) (v (ψ (n + N))) y) (fun y => χ y • v₀ y) y :=
    (((MetricBundle.convergesSmoothly_iff hs hgv hv₀).1 hlim y (hOs hy)).comp_tendsto
      (tendsto_add_atTop_nat N) (Eventually.of_forall fun _ => rfl)).congr (hO.mem_nhds hy)
        (Eventually.of_forall fun n => hcutO _) (hcutO v₀)
  have heq' (n : ℕ) (y : M) (hyO : y ∈ O) (hyK : y ∈ K) : (S.theory.equation (G (l (ψ (n + N))))
      (fun y => χ y • gauge T (g (n + N)) (v (ψ (n + N))) y) y).snd = 0 := by
    have h1 := (hcutO (gauge T (g (n + N)) (v (ψ (n + N))))).eventuallyEq_of_mem (hO.mem_nhds hyO)
    refine (congrArg WithLp.snd (equation_congr (S := S.stretch _) (stretchPair_congr h1))).trans ?_
    refine (equation_gauge_snd _ (((hg _).1.contMDiffAt (hs.mem_nhds (hOs hyO))).mdifferentiableAt
      (by simp)) (eventually_of_mem (hs.mem_nhds (hOs hyO)) (hg _).2) (hv _)).trans ?_
    exact (congrArg (phase _) ((hN _ (hle n)).1 y hyK)).trans (map_zero _)
  have hnorm (n : ℕ) (y : M) (hy : y ∈ O) :
      ‖t (ψ (n + N)) • (χ y • gauge T (g (n + N)) (v (ψ (n + N))) y).snd‖ =
        ‖t (ψ (n + N)) • (v (ψ (n + N)) y).snd‖ := by
    rw [norm_smul, norm_smul]
    exact congrArg (_ * ·) ((congrArg (fun p : PairSpace => ‖p.snd‖) (hcutO _ hy)).trans
      ((norm_phase _ _).trans (by rw [(hg _).2 y (hOs hy), mul_one])))
  obtain ⟨s', φ, f, hs', hxs', hφ, hf, hf0⟩ := exists_subseq_of_tendsto (S := S) hG
    (l := fun n => l (ψ (n + N))) (hl.comp hψN.tendsto_atTop) (fun n => hcut (hgv (n + N)))
    (hcut hv₀) hK' (mem_interior_iff_mem_nhds.1 hxK') (fun y hy => hlim' y (hK'O hy).1)
    (fun n y hy => heq' n y (hK'O hy).1 (interior_subset (hK'O hy).2))
    (t := fun n => t (ψ (n + N))) (C := C) fun n => by
      refine (setIntegral_congr_fun hK'.measurableSet fun y hy =>
        congrArg (· ^ 2) (hnorm n y (hK'O hy).1)).trans_le ((setIntegral_mono_set ?_ ?_ ?_).trans
          (hN _ (hle n)).2)
      · exact ((continuous_norm_smul_snd (hv _) _).pow 2).continuousOn.integrableOn_compact hK
      · exact ae_of_all _ fun y => sq_nonneg _
      · exact Eventually.of_forall fun y hy => interior_subset (hK'O hy).2
  refine ⟨s' ∩ O, fun n => ψ (φ n + N), f, hs'.inter hO, ⟨hxs', hxO⟩, hψN.comp hφ, ?_,
    fun U hU hUo hU0 h0 => (hf0 U (hU.trans inter_subset_left) hUo hU0 h0).mono inter_subset_left⟩
  exact (hf.mono inter_subset_left).congr (Eventually.of_forall fun n y hy =>
    congrArg (· ^ 2) (hnorm (φ n) y hy.2))

end Limits

end SpincBundle

end FurtherProofs.MonopoleKnot
