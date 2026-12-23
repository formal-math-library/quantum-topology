/-
Metric bundles whose covariant derivatives are near each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.JetMap
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Near bundles

Two metric bundles over one manifold, for two Riemannian metrics, may have the same fibres and the
same smooth sections.  If their covariant derivatives and the volumes are near each other, then they
have the same sections of class `L²_1`, and the operators of Dirac type are near each other.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsNear F F' δ`: near bundles.
* `FurtherProofs.InstantonKnot.MetricBundle.IsNear.jetEquiv`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsNear.lpEquiv`: the spaces of sections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsNear.norm_diracOperator_sub_le`: the operators.
-/

open scoped ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

/-- Square integrable functions bounded by two others. -/
private theorem norm_le_of_ae_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W] {f : Lp U 2 μ}
    {g : Lp V 2 μ} {h : Lp W 2 μ} {c : ℝ} (hc : 0 ≤ c)
    (H : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * (‖g x‖ + ‖h x‖)) : ‖f‖ ≤ c * (‖g‖ + ‖h‖) := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := c)
    (g := (Lp.memLp g).norm.toLp + (Lp.memLp h).norm.toLp) ?_).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) hc)
  · filter_upwards [H, Lp.coeFn_add (Lp.memLp g).norm.toLp (Lp.memLp h).norm.toLp,
      (Lp.memLp g).norm.coeFn_toLp, (Lp.memLp h).norm.coeFn_toLp] with x e1 e2 e3 e4
    rw [e2, Pi.add_apply, e3, e4, Real.norm_of_nonneg (by positivity)]
    exact e1
  · rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm, eLpNorm_norm, Lp.norm_def, Lp.norm_def]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T T' T'' : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V} {δ δ' : ℝ≥0}

/-- The bundles `F` and `F'` for two metrics have the same smooth sections.  The volumes and the
covariant derivatives of both are near each other, with the constant `δ`. -/
structure IsNear (F : MetricBundle T V) (F' : MetricBundle T' V) (δ : ℝ≥0) : Prop where
  volume_le : T'.volume ≤ ((1 + δ : ℝ≥0) : ℝ≥0∞) • T.volume
  volume_ge : T.volume ≤ ((1 + δ : ℝ≥0) : ℝ≥0∞) • T'.volume
  isSmooth_iff {u : M → V} : F'.IsSmooth u ↔ F.IsSmooth u
  norm_sub_le {u : M → V} (x : M) : F.IsSmooth u →
    ‖F'.gradient u x - F.gradient u x‖ ≤ δ * (‖F.gradient u x‖ + ‖u x‖)
  norm_sub_ge {u : M → V} (x : M) : F.IsSmooth u →
    ‖F'.gradient u x - F.gradient u x‖ ≤ δ * (‖F'.gradient u x‖ + ‖u x‖)

namespace IsNear

theorem symm (h : IsNear F F' δ) : IsNear F' F δ where
  volume_le := h.volume_ge
  volume_ge := h.volume_le
  isSmooth_iff := h.isSmooth_iff.symm
  norm_sub_le x hu := (norm_sub_rev _ _).trans_le (h.norm_sub_ge x (h.isSmooth_iff.1 hu))
  norm_sub_ge x hu := (norm_sub_rev _ _).trans_le (h.norm_sub_le x (h.isSmooth_iff.1 hu))

theorem isJetField (h : IsNear F F' δ) : IsJetField F F' (fun _ => .id ℝ V) (1 + δ) where
  volume_le := h.volume_le
  one_le := le_self_add
  isSmooth hu := h.isSmooth_iff.2 hu
  norm_le _ := ContinuousLinearMap.norm_id_le.trans (by simp)
  norm_gradient_le {u} x hu := by
    have h1 := h.norm_sub_le x hu
    have h2 := norm_le_norm_add_norm_sub' (F'.gradient u x) (F.gradient u x)
    have h3 : ((1 + δ : ℝ≥0) : ℝ) = 1 + δ := rfl
    rw [h3, add_mul, one_mul]
    show ‖F'.gradient u x‖ ≤ _
    linarith [norm_nonneg (u x)]

theorem trans (h : IsNear F F' δ) (h' : IsNear F' F'' δ') :
    IsNear F F'' (δ + δ' + δ * δ') := by
  have h1 : 1 + (δ + δ' + δ * δ') = (1 + δ) * (1 + δ') := by ring
  have h2 {c c' : ℝ≥0} {μ μ' μ'' : Measure M} (hμ : μ' ≤ (c : ℝ≥0∞) • μ)
      (hμ' : μ'' ≤ (c' : ℝ≥0∞) • μ') : μ'' ≤ ((c * c' : ℝ≥0) : ℝ≥0∞) • μ :=
    Measure.le_iff'.2 fun s => (Measure.le_iff'.1 hμ' s).trans <| by
      rw [Measure.smul_apply, Measure.smul_apply, ENNReal.coe_mul, mul_comm (c : ℝ≥0∞),
        smul_eq_mul, smul_eq_mul, mul_assoc]
      exact mul_le_mul_right (Measure.le_iff'.1 hμ s) _
  have h3 {δ δ' : ℝ≥0} {a b c : PiLp 2 fun _ : Fin n => V} {r : ℝ}
      (hab : ‖b - a‖ ≤ δ * (‖a‖ + r)) (hbc : ‖c - b‖ ≤ δ' * (‖b‖ + r)) :
      ‖c - a‖ ≤ (δ + δ' + δ * δ' : ℝ≥0) * (‖a‖ + r) := by
    have h4 := norm_sub_le_norm_sub_add_norm_sub c b a
    have h5 := norm_le_norm_add_norm_sub' b a
    have h6 : ((δ + δ' + δ * δ' : ℝ≥0) : ℝ) = δ + δ' + δ * δ' := rfl
    have h7 := mul_le_mul_of_nonneg_left (h5.trans (add_le_add_right hab _)) δ'.coe_nonneg
    rw [h6]
    linarith
  refine ⟨h1 ▸ h2 h.volume_le h'.volume_le, (h1.trans (mul_comm _ _)) ▸ h2 h'.volume_ge h.volume_ge,
    h'.isSmooth_iff.trans h.isSmooth_iff, fun {u} x hu => ?_, fun {u} x hu => ?_⟩
  · exact h3 (h.norm_sub_le x hu) (h'.norm_sub_le x (h.isSmooth_iff.2 hu))
  · have h4 := h3 (h'.symm.norm_sub_le x (h'.isSmooth_iff.2 (h.isSmooth_iff.2 hu)))
      (h.symm.norm_sub_le x (h.isSmooth_iff.2 hu))
    rwa [norm_sub_rev, add_comm δ', mul_comm δ'] at h4

variable [FiniteDimensional ℝ V]

/-- Bundles with the same frames, fibres and connections. -/
theorem of_isIdentification (h : F'.IsIdentification F (.refl M)) : IsNear F F' 0 := by
  have h1 : T'.volume = T.volume :=
    congrArg frameVolume (MetricFrame.isIdentification_refl_iff.1 h.toIsIdentification)
  have h2 {u : M → V} (x : M) (hu : F.IsSmooth u) : F'.gradient u x - F.gradient u x = 0 :=
    sub_eq_zero.2 (h.gradient_comp (mem_univ x) (hu.isDiffAt x))
  refine ⟨by simp [h1], by simp [h1], ?_, fun x hu => ?_, fun x hu => ?_⟩
  · exact MetricBundle.isSmooth_iff.trans ((forall_congr' fun x =>
      h.isSmoothAt_comp_iff (mem_univ x)).trans MetricBundle.isSmooth_iff.symm)
  · simp [h2 x hu]
  · simp [h2 x hu]

variable [BoundarylessManifold I M] [T2Space M]

private theorem exists_jetEquiv (h : IsNear F F' δ) : ∃ Φ : F.jets ≃L[ℝ] F'.jets,
    (∀ (J : F.jets) (w : M → V), F.IsJet J.1 w → F'.IsJet (Φ J).1 w) ∧
      ∀ J, F'.jetValue (Φ J) =ᵐ[T'.volume] F.jetValue J := by
  obtain ⟨Φ, -, -, h1, -, h2⟩ := h.isJetField.exists_jetEquiv h.symm.isJetField (fun _ _ => rfl)
    fun _ _ => rfl
  exact ⟨Φ, h1, h2⟩

/-- **Sections of class `L²_1`** are the same. -/
def jetEquiv (h : IsNear F F' δ) : F.jets ≃L[ℝ] F'.jets := h.exists_jetEquiv.choose

theorem isJet_jetEquiv (h : IsNear F F' δ) {J : F.jets} {w : M → V} (hw : F.IsJet J.1 w) :
    F'.IsJet (h.jetEquiv J).1 w :=
  h.exists_jetEquiv.choose_spec.1 J w hw

theorem coeFn_jetEquiv (h : IsNear F F' δ) (J : F.jets) :
    F'.jetValue (h.jetEquiv J) =ᵐ[T'.volume] F.jetValue J :=
  h.exists_jetEquiv.choose_spec.2 J

omit [FiniteDimensional ℝ V] [BoundarylessManifold I M] [T2Space M] in
private theorem exists_lpEquiv (h : IsNear F F' δ) (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] : ∃ ι : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T'.volume, ∀ f, ι f =ᵐ[T'.volume] f :=
  PropertyP.exists_lpEquiv h.volume_le le_self_add h.volume_ge le_self_add

/-- **Square integrable functions** are the same. -/
def lpEquiv (h : IsNear F F' δ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Lp W 2 T.volume ≃L[ℝ] Lp W 2 T'.volume :=
  (h.exists_lpEquiv W).choose

omit [FiniteDimensional ℝ V] [BoundarylessManifold I M] [T2Space M] in
theorem coeFn_lpEquiv (h : IsNear F F' δ) (f : Lp W 2 T.volume) :
    h.lpEquiv W f =ᵐ[T'.volume] f :=
  (h.exists_lpEquiv W).choose_spec f

omit [FiniteDimensional ℝ V] [BoundarylessManifold I M] [T2Space M] in
/-- Maps of the values commute with the comparison of the sections. -/
theorem compLpL_lpEquiv {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {G : MetricBundle T V'}
    {G' : MetricBundle T' V'} (h : IsNear F F' δ) (h' : IsNear G G' δ') (A : W →L[ℝ] W')
    (f : Lp W 2 T.volume) :
    A.compLpL 2 _ (h.lpEquiv W f) = h'.lpEquiv W' (A.compLpL 2 _ f) := Lp.ext <| by
  filter_upwards [A.coeFn_compLpL (p := 2) (h.lpEquiv W f), h.coeFn_lpEquiv f,
    h'.coeFn_lpEquiv (A.compLpL 2 _ f), (Measure.absolutelyContinuous_of_le_smul
      h.volume_le).ae_le (A.coeFn_compLpL (p := 2) f)] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem jetValue_jetEquiv (h : IsNear F F' δ) (J : F.jets) :
    F'.jetValue (h.jetEquiv J) = h.lpEquiv V (F.jetValue J) :=
  Lp.ext ((h.coeFn_jetEquiv J).trans (h.coeFn_lpEquiv _).symm)

omit [FiniteDimensional ℝ V] [BoundarylessManifold I M] [T2Space M] in
theorem norm_lpEquiv_le (h : IsNear F F' δ) (f : Lp W 2 T.volume) :
    ‖h.lpEquiv W f‖ ≤ (1 + δ) * ‖f‖ := by
  have h1 := PropertyP.eLpNorm_le_mul_of_le_smul h.volume_le le_self_add one_le_two f
  rw [← eLpNorm_congr_ae (h.coeFn_lpEquiv f)] at h1
  have h2 := ENNReal.toReal_mono (by finiteness [Lp.eLpNorm_lt_top f]) h1
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def, ← Lp.norm_def] at h2

omit [FiniteDimensional ℝ V] [BoundarylessManifold I M] [T2Space M] in
theorem coeFn_lpEquiv_symm (h : IsNear F F' δ) (f : Lp W 2 T'.volume) :
    (h.lpEquiv W).symm f =ᵐ[T.volume] f := by
  have h1 := h.coeFn_lpEquiv ((h.lpEquiv W).symm f)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  exact (Measure.absolutelyContinuous_of_le_smul h.volume_ge).ae_le h1.symm

theorem norm_jetEquiv_le (h : IsNear F F' δ) (J : F.jets) :
    ‖h.jetEquiv J‖ ≤ (1 + δ) * (1 + 2 * δ) * ‖J‖ := by
  refine jets_induction (P := fun J => ‖h.jetEquiv J‖ ≤ (1 + δ) * (1 + 2 * δ) * ‖J‖)
    (isClosed_le h.jetEquiv.continuous.norm (continuous_const.mul continuous_norm))
      (fun J w _ hJ => ?_) J
  have hac : T.volume ≪ T'.volume := Measure.absolutelyContinuous_of_le_smul h.volume_ge
  have hJ' := h.isJet_jetEquiv hJ
  obtain ⟨g, hg⟩ := (h.lpEquiv (PiLp 2 fun _ : Fin n => V)).surjective (h.jetEquiv J).1.snd
  have h1 : ‖(h.jetEquiv J).1.fst‖ ≤ (1 + δ) * ‖J.1.fst‖ := by
    have e : (h.jetEquiv J).1.fst = h.lpEquiv V J.1.fst := h.jetValue_jetEquiv J
    rw [e]
    exact h.norm_lpEquiv_le _
  have h2 : ‖(h.jetEquiv J).1.snd‖ ≤ (1 + δ) * ‖g‖ := by
    rw [← hg]
    exact h.norm_lpEquiv_le g
  have h3 : ‖g - J.1.snd‖ ≤ δ * (‖J.1.snd‖ + ‖J.1.fst‖) := by
    refine norm_le_of_ae_le δ.coe_nonneg ?_
    have h4 : g =ᵐ[T'.volume] F'.gradient w :=
      (h.coeFn_lpEquiv g).symm.trans (hg ▸ hJ'.snd_ae_eq)
    filter_upwards [Lp.coeFn_sub g J.1.snd, hac.ae_le h4, hJ.snd_ae_eq, hJ.fst_ae_eq]
      with x e1 e2 e3 e4
    rw [e1, Pi.sub_apply, e2, e3, e4]
    exact h.norm_sub_le x hJ.isSmooth
  have h4 := norm_le_norm_add_norm_sub' g J.1.snd
  have h5 : ‖h.jetEquiv J‖ ^ 2 = ‖(h.jetEquiv J).1.fst‖ ^ 2 + ‖(h.jetEquiv J).1.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have h6 : ‖J‖ ^ 2 = ‖J.1.fst‖ ^ 2 + ‖J.1.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have h7 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h8 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h9 := pow_le_pow_left₀ (norm_nonneg g) (h4.trans (add_le_add_right h3 _)) 2
  rw [h5, mul_pow, h6]
  refine (add_le_add h7 h8).trans ?_
  rw [mul_pow, mul_pow, mul_pow, ← mul_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add_right h9 _).trans ?_) (sq_nonneg _)
  have h10 := δ.coe_nonneg
  have h11 := mul_nonneg h10 h10
  nlinarith [mul_nonneg h10 (sq_nonneg (‖J.1.fst‖ - ‖J.1.snd‖)),
    mul_nonneg h10 (sq_nonneg ‖J.1.fst‖), mul_nonneg h10 (sq_nonneg ‖J.1.snd‖),
    mul_nonneg h11 (sq_nonneg ‖J.1.fst‖), mul_nonneg h11 (sq_nonneg ‖J.1.snd‖),
    mul_nonneg h11 (sq_nonneg (‖J.1.fst‖ - ‖J.1.snd‖))]

/-- **The operators of Dirac type** are near each other. -/
theorem norm_diracOperator_sub_le (h : IsNear F F' δ) (γ : Fin n → V →L[ℝ] W) :
    ‖(h.lpEquiv W).symm.toContinuousLinearMap ∘L F'.diracOperator γ 0 ∘L
      h.jetEquiv.toContinuousLinearMap - F.diracOperator γ 0‖ ≤ 2 * ‖symbolMap γ‖ * δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun J => ?_
  refine jets_induction (P := fun J => ‖((h.lpEquiv W).symm.toContinuousLinearMap ∘L
    F'.diracOperator γ 0 ∘L h.jetEquiv.toContinuousLinearMap - F.diracOperator γ 0) J‖ ≤
      2 * ‖symbolMap γ‖ * δ * ‖J‖) (isClosed_le (ContinuousLinearMap.continuous _).norm
        (continuous_const.mul continuous_norm)) (fun J w _ hJ => ?_) J
  have h1 : ‖F.jetGradient J‖ + ‖F.jetValue J‖ ≤ 2 * ‖J‖ :=
    (add_le_add (WithLp.norm_snd_le (x := J.1)) (WithLp.norm_fst_le (x := J.1))).trans_eq
      (two_mul _).symm
  refine (norm_le_of_ae_le (g := F.jetGradient J) (h := F.jetValue J) (c := ‖symbolMap γ‖ * δ)
    (by positivity) ?_).trans ?_
  · have hac : T.volume ≪ T'.volume := Measure.absolutelyContinuous_of_le_smul h.volume_ge
    have hJ' := h.isJet_jetEquiv hJ
    have h2 : F'.jetGradient (h.jetEquiv J) =ᵐ[T'.volume] F'.gradient w := hJ'.snd_ae_eq
    have h3 : F.jetGradient J =ᵐ[T.volume] F.gradient w := hJ.snd_ae_eq
    have h4 : F.jetValue J =ᵐ[T.volume] w := hJ.fst_ae_eq
    filter_upwards [Lp.coeFn_sub ((h.lpEquiv W).symm (F'.diracOperator γ 0 (h.jetEquiv J)))
      (F.diracOperator γ 0 J), h.coeFn_lpEquiv_symm (F'.diracOperator γ 0 (h.jetEquiv J)),
      hac.ae_le (F'.coeFn_diracOperator_zero (γ := γ) (h.jetEquiv J)),
      F.coeFn_diracOperator_zero (γ := γ) J, hac.ae_le h2, h3, h4] with x e1 e2 e3 e4 e5 e6 e7
    refine (congrArg norm e1).trans_le ?_
    rw [Pi.sub_apply, e2, e3, e4, e5, ← symbolMap_apply, ← symbolMap_apply, e6, e7, ← map_sub,
      mul_assoc]
    exact (symbolMap γ).le_opNorm_of_le (h.norm_sub_le x hJ.isSmooth)
  · nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ‖symbolMap γ‖ * δ)]

end IsNear

end FurtherProofs.InstantonKnot.MetricBundle
