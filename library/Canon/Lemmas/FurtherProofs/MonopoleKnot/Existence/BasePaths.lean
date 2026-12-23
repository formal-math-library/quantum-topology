/-
Countably many paths are the start of all trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.FlowLine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.CylinderPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Decaying
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.EquationMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.CountableGauge

/-!
# Countably many base paths

The trajectories between the monopoles of finitely many classes are gauge equivalent to sums of a
section of class `L²_2` and one of countably many paths which are constant far out.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isBasePath_add_eq`: the base path of a trajectory.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isBasePath`: countably many base paths.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Step

/-- A smooth function which is `0` up to the time `-1` and `1` from the time `1` on. -/
private def step (t : ℝ) : ℝ := Real.smoothTransition ((t + 1) / 2)

private theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

private theorem step_eq_zero {t : ℝ} (ht : t ≤ -1) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem step_eq_one {t : ℝ} (ht : 1 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

variable {Y : Type*} {r r' : MonopoleFloer.Field Y}

/-- A path from `r` to `r'`. -/
private def stepPath (r r' : MonopoleFloer.Field Y) (t : ℝ) : MonopoleFloer.Field Y :=
  r + step t • (r' - r)

private theorem stepPath_of_le {t : ℝ} (ht : t ≤ -1) : stepPath r r' t = r := by
  simp [stepPath, step_eq_zero ht]

private theorem stepPath_of_ge {t : ℝ} (ht : 1 ≤ t) : stepPath r r' t = r' := by
  simp [stepPath, step_eq_one ht]

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

private theorem isSmoothFamily_stepPath (hr : IsSmoothField r) (hr' : IsSmoothField r') :
    IsSmoothFamily (stepPath r r') := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => step p.1 :=
    contDiff_step.comp_contMDiff contMDiff_fst
  exact ⟨(hr.1.comp contMDiff_snd).add (h.smul ((hr'.1.sub hr.1).comp contMDiff_snd)),
    (hr.2.comp contMDiff_snd).add (h.smul ((hr'.2.sub hr.2).comp contMDiff_snd))⟩

end Step

namespace SliceDatum

variable (D : SliceDatum)

/-- Sections of bounded size with two derivatives. -/
private theorem isBounded_of_orderSize_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {v : M → V} (hv : F.IsSmooth v) {C : ℝ≥0}
    (hC : ∀ x, F.orderSize 2 v x ≤ C) : F.IsBounded v ∧ F.forms.IsBounded (F.gradient v) :=
  have h (x : M) := enorm_le_orderSize_two F v x
  ⟨⟨hv, C, fun x => ⟨enorm_le_coe.1 ((h x).1.trans (hC x)),
      enorm_le_coe.1 ((h x).2.1.trans (hC x))⟩⟩,
    MetricBundle.isSmooth_gradient hv, C, fun x => ⟨enorm_le_coe.1 ((h x).2.1.trans (hC x)),
      enorm_le_coe.1 ((h x).2.2.trans (hC x))⟩⟩

/-- **Exponentially decaying pairs** on the cylinder are of class `L²_2` and bounded. -/
private theorem exists_isSecondJet_of_decay {c : ℝ → D.Slice → ℝ}
    {z : ℝ → MonopoleFloer.Field D.Slice} (h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3))
      𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞ fun p : ℝ × D.Slice =>
        (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2))
    (hc : ∀ t, 1 < |t| → c t = 0) {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k, ∃ K : ℝ, ∀ t > (1 : ℝ),
      pathNormNat D.frame k (fun s => z (t + s)) ≤ K * Real.exp (-δ * t) ∧
      pathNormNat D.frame k (fun s => z (s - t - 1)) ≤ K * Real.exp (-δ * t)) :
    ∃ J : D.spinc.pairs.secondJets, D.spinc.pairs.IsSecondJet J.1 (D.pathEquiv (c, z)) ∧
      D.IsBoundedSection (D.pathEquiv (c, z)) := by
  have hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, z)) := (isSmooth_pathEquiv (w := (c, z))).2 h
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff h,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff h⟩
  have h1 := D.isAsymptotic_pathEquiv hc hzs (x := 0) (y := 0) ⟨contMDiff_const, contMDiff_const⟩
    hδ (by simpa only [sub_zero] using hz)
  have h3 : ∀ k : Unit ⊕ Unit, (D.cylinder.toEnd k).IsAsymptotic (D.pathEquiv (c, z)) 0 0 δ :=
    Sum.rec (fun _ => h1.1) fun _ => h1.2
  have h4 (k : Unit ⊕ Unit) := (⟨0, δ, hδ, h3 k⟩ : ∃ r, ∃ δ > 0,
    (D.cylinder.toEnd k).IsAsymptotic (D.pathEquiv (c, z)) 0 r δ)
  obtain ⟨J, hJ⟩ := SpincBundle.exists_isSecondJet_of_isAsymptotic D.cylinder.isEndSystem hs h4
  obtain ⟨C, hC⟩ := SpincBundle.exists_orderSize_le_of_isAsymptotic D.cylinder.isEndSystem hs
    (fun k => ⟨contMDiff_const, contMDiff_const⟩) h4 2
  obtain ⟨hb, hb'⟩ := isBounded_of_orderSize_le hs hC
  exact ⟨J, hJ, hb, hb'⟩

variable {C : Set (MonopoleFloer.Field D.Slice)}

/-- A gauge transformation keeps the distance of a path from a pair, up to a constant. -/
private theorem exists_pathNormNat_gaugeField_sub_le {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    {y : MonopoleFloer.Field D.Slice} (hy : IsSmoothField y) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ z, IsSmoothFamily z → pathNormNat D.frame k (fun s =>
        gaugeField D.isLocalFrameOn D.field g (z s) - gaugeField D.isLocalFrameOn D.field g y) ≤
          K * pathNormNat D.frame k fun s => z s - y := by
  obtain ⟨K, hK⟩ := exists_pathNormNat_turnField_le (he := D.isLocalFrameOn) D.contMDiff_field
    D.field_ne_zero k (max (fieldNorm D.frame k y)
      (fieldNorm D.frame k (gaugeField D.isLocalFrameOn D.field g y)))
  refine ⟨|K|, abs_nonneg K, fun z hz => ?_⟩
  have h1 (s : ℝ) : gaugeField D.isLocalFrameOn D.field g (z s) -
      gaugeField D.isLocalFrameOn D.field g y = turnField D.isLocalFrameOn D.field g (z s - y) := by
    have h2 := gaugeField_add_smul (he := D.isLocalFrameOn) (u := D.field) (g := g) y (z s - y) 1
    rw [one_smul, one_smul, add_sub_cancel] at h2
    rw [h2, add_sub_cancel_left]
  simp only [h1]
  exact (hK g hg y hy (le_max_left _ _) (le_max_right _ _) _ ⟨hz.1.sub (hy.1.comp contMDiff_snd),
    hz.2.sub (hy.2.comp contMDiff_snd)⟩).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _))

/-- **A trajectory and the path between transforms of its limits**: the gauge transformations are
`g` for small times and `exp (i f) g` for large times. -/
private theorem exists_isGaugedPath {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hp : IsTame D.isLocalFrameOn D.field p) {x y : MonopoleFloer.Field D.Slice}
    (hx : IsMonopole D.isLocalFrameOn D.field p x)
    (hxN : IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hy : IsMonopole D.isLocalFrameOn D.field p y)
    (hyN : IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame y))
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsFlowLine D.isLocalFrameOn D.field p x y z)
    {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) {f : D.Slice → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {r r' : MonopoleFloer.Field D.Slice}
    (hr : gaugeField D.isLocalFrameOn D.field g x = r) (hr' : gaugeField D.isLocalFrameOn D.field
      (fun q => Complex.exp (f q * Complex.I) * g q) y = r') :
    ∃ J v, D.IsGaugedPath (stepPath r r') z J v ∧ D.IsBoundedSection v := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  -- a gauge transformation of the cylinder
  let γ (p : ℝ × D.Slice) : ℂ := Complex.exp ((step p.1 * f p.2 : ℝ) * Complex.I) * g p.2
  have hγs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
      (((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp : ContDiff ℝ ∞ fun t : ℝ =>
        Complex.exp (t * Complex.I)).comp_contMDiff
          ((contDiff_step.comp_contMDiff contMDiff_fst).mul (hf.comp contMDiff_snd)))
      (hg.1.comp contMDiff_snd)
  have hγ1 (p : ℝ × D.Slice) : ‖γ p‖ = 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hg.2, one_mul]
  have hγt (t : ℝ) : (fun q => γ (t, q)) ∈ gaugeGroup D.Slice :=
    ⟨hγs.comp (contMDiff_const.prodMk contMDiff_id), fun q => hγ1 _⟩
  have hγx {t : ℝ} (ht : t ≤ -1) : (fun q => γ (t, q)) = g := by simp [γ, step_eq_zero ht]
  have hγy {t : ℝ} (ht : 1 ≤ t) :
      (fun q => γ (t, q)) = fun q => Complex.exp (f q * Complex.I) * g q := by
    simp [γ, step_eq_one ht]
  have hg' : (fun q => Complex.exp (f q * Complex.I) * g q) ∈ gaugeGroup D.Slice :=
    hγy le_rfl ▸ hγt 1
  have hb : IsSmoothFamily (stepPath r r') :=
    isSmoothFamily_stepPath (hr ▸ isSmoothField_gaugeField hn hg hx.smooth)
      (hr' ▸ isSmoothField_gaugeField hn hg' hy.smooth)
  let c (t : ℝ) (q : D.Slice) : ℝ := deriv step t * -f q
  let w (t : ℝ) : MonopoleFloer.Field D.Slice :=
    gaugeField D.isLocalFrameOn D.field (fun q => γ (t, q)) (z t) - stepPath r r' t
  have hw : IsSmoothFamily w := by
    have h1 := isSmoothFamily_gaugeField D.isLocalFrameOn hu hu0 hz.smooth
      (G := fun t q => γ (t, q)) hγs fun t q => hγ1 (t, q)
    exact ⟨h1.1.sub hb.1, h1.2.sub hb.2⟩
  have hcs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => c p.1 p.2 :=
    ((contDiff_infty_iff_deriv.1 contDiff_step).2.comp_contMDiff contMDiff_fst).mul
      (hf.neg.comp contMDiff_snd)
  have hc (t : ℝ) (ht : 1 < |t|) : c t = 0 := by
    have h1 : deriv step t = 0 := by
      rcases lt_abs.1 ht with ht | ht
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => 1)
          ((lt_mem_nhds ht).mono fun s hs => step_eq_one hs.le), deriv_const]
      · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => 0)
          ((gt_mem_nhds (lt_neg_of_lt_neg ht)).mono fun s hs => step_eq_zero hs.le), deriv_const]
    exact funext fun q => mul_eq_zero_of_left h1 _
  obtain ⟨δ, hδ, hd⟩ := hz.exists_pathNormNat_sub_le hu hu0 hp (hx.isMorseAt hu hu0 hp hxN)
    (hy.isMorseAt hu hu0 hp hyN)
  have hdw (k : ℕ) : ∃ K : ℝ, ∀ t > (1 : ℝ),
      pathNormNat D.frame k (fun s => w (t + s)) ≤ K * Real.exp (-δ * t) ∧
      pathNormNat D.frame k (fun s => w (s - t - 1)) ≤ K * Real.exp (-δ * t) := by
    obtain ⟨K, hK⟩ := hd k
    obtain ⟨A, hA, ha⟩ := D.exists_pathNormNat_gaugeField_sub_le hg hx.smooth k
    obtain ⟨B, hB, hb⟩ := D.exists_pathNormNat_gaugeField_sub_le hg' hy.smooth k
    rw [hr] at ha
    rw [hr'] at hb
    refine ⟨(A + B) * |K|, fun t ht => ?_⟩
    have h1 := hK t (by linarith)
    have h2 {E N : ℝ} (hE : 0 ≤ E) (hE' : E ≤ A + B) (hN : N ≤ K * Real.exp (-δ * t)) :
        E * N ≤ (A + B) * |K| * Real.exp (-δ * t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg hE' (hN.trans (mul_le_mul_of_nonneg_right (le_abs_self K)
        (Real.exp_pos _).le)) hE (by positivity)
    constructor
    · rw [pathNormNat_congr (w := fun s => gaugeField D.isLocalFrameOn D.field
        (fun q => Complex.exp (f q * Complex.I) * g q) (z (t + s)) - r') k fun s hs => ?_]
      · exact (hb _ (isSmoothFamily_comp hz.smooth (contDiff_const.add contDiff_id))).trans
          (h2 hB (le_add_of_nonneg_left hA) h1.1)
      · filter_upwards [lt_mem_nhds (show 1 - t < s by linarith [hs.1])] with s hs
        have h3 : 1 ≤ t + s := by linarith
        simp only [w, hγy h3, stepPath_of_ge h3]
    · rw [pathNormNat_congr (w := fun s => gaugeField D.isLocalFrameOn D.field g (z (s - t - 1)) -
        r) k fun s hs => ?_]
      · exact (ha _ (isSmoothFamily_comp hz.smooth ((contDiff_id.sub contDiff_const).sub
          contDiff_const))).trans (h2 hA (le_add_of_nonneg_right hB) h1.2)
      · filter_upwards [gt_mem_nhds (show s < t by linarith [hs.2])] with s hs
        have h3 : s - t - 1 ≤ -1 := by linarith
        simp only [w, hγx h3, stepPath_of_le h3]
  have hJ := D.exists_isSecondJet_of_decay (c := c) (z := w)
    (hcs.prodMk_space (hw.1.prodMk_space hw.2)) hc hδ hdw
  obtain ⟨J, hJ, hJb⟩ := hJ
  have h1 : D.pathEquiv (0 + c, stepPath r r' + w) =
      D.pathEquiv (0, stepPath r r') + D.pathEquiv (c, w) :=
    funext fun p => toPath_add D.isLocalFrameOn hu hu0 0 c (stepPath r r') w p
  refine ⟨J, _, ⟨hJ, γ, hγs, hγ1, (D.gauge_pathEquiv hγs 0 z).trans
    (Eq.trans (congrArg D.pathEquiv (Prod.ext (funext fun t => funext fun q => ?_)
      (funext fun t => (add_sub_cancel _ _).symm))) h1)⟩, hJb⟩
  have h2 : HasDerivAt (fun t => γ (t, q)) (γ (t, q) * ((deriv step t * f q : ℝ) * Complex.I))
      t := by
    have h2 := (((contDiff_step.differentiable (by simp) t).hasDerivAt.mul_const
      (f q)).ofReal_comp.mul_const Complex.I).cexp.mul_const (g q)
    exact h2.congr_deriv (mul_right_comm _ _ _)
  have h3 : γ (t, q) ≠ 0 := norm_ne_zero_iff.1 ((hγ1 _).trans_ne one_ne_zero)
  show (0 : ℝ → D.Slice → ℝ) t q - ((γ (t, q))⁻¹ * deriv (fun t => γ (t, q)) t).im = _
  rw [h2.deriv, inv_mul_cancel_left₀ h3]
  simp [c]

/-- **A trajectory** is the sum of a base path and a section of class `L²_2`. -/
theorem exists_isBasePath_add_eq {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hp : IsTame D.isLocalFrameOn D.field p) {x y : MonopoleFloer.Field D.Slice}
    (hx : IsMonopole D.isLocalFrameOn D.field p x ∧
      IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hy : IsMonopole D.isLocalFrameOn D.field p y ∧
      IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame y)) (hxC : x ∈ C) (hyC : y ∈ C)
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsFlowLine D.isLocalFrameOn D.field p x y z) :
    ∃ b, IsBasePath C b ∧ ∃ (J : D.spinc.pairs.secondJets) (v : _),
      D.spinc.pairs.IsSecondJet J.1 v ∧ D.IsBoundedSection v ∧
        D.pathEquiv (0, b) + v = D.pathEquiv (0, z) := by
  have hb := isSmoothFamily_stepPath hx.1.smooth hy.1.smooth
  obtain ⟨δ, hδ, hd⟩ := hz.exists_pathNormNat_sub_le D.contMDiff_field D.field_ne_zero hp
    (hx.1.isMorseAt D.contMDiff_field D.field_ne_zero hp hx.2)
    (hy.1.isMorseAt D.contMDiff_field D.field_ne_zero hp hy.2)
  obtain ⟨J, hJ, hJb⟩ := D.exists_isSecondJet_of_decay (c := 0) (z := fun t => z t - stepPath x y t)
    (contMDiff_const.prodMk_space ((hz.smooth.1.sub hb.1).prodMk_space (hz.smooth.2.sub hb.2)))
    (fun _ _ => rfl) hδ fun k => by
      obtain ⟨K, hK⟩ := hd k
      refine ⟨K, fun t ht => ⟨(pathNormNat_congr k fun s hs => ?_).trans_le (hK t (by linarith)).1,
        (pathNormNat_congr k fun s hs => ?_).trans_le (hK t (by linarith)).2⟩⟩
      · filter_upwards [lt_mem_nhds (show 1 - t < s by linarith [hs.1])] with s hs
        rw [stepPath_of_ge (by linarith)]
      · filter_upwards [gt_mem_nhds (show s < t by linarith [hs.2])] with s hs
        rw [stepPath_of_le (by linarith)]
  refine ⟨_, ⟨hb, ⟨x, hxC, fun _ => stepPath_of_le⟩, y, hyC, fun _ => stepPath_of_ge⟩, J, _, hJ,
    hJb, funext fun q => (toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 0
      (stepPath x y) _ q).symm.trans ?_⟩
  rw [add_zero]
  exact congrArg (fun k => D.pathEquiv (0, k) q) (add_sub_cancel (stepPath x y) z)

/-- **Countably many base paths**: up to gauge transformations and sections of class `L²_2` they
represent all trajectories between the non-degenerate monopoles of finitely many classes. -/
theorem exists_isBasePath
    (hC : ∀ x ∈ C, ∀ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x ∈ C)
    {R : Finset (MonopoleFloer.Field D.Slice)} (hR : ∀ x ∈ C, ∃ r ∈ R, ∃ g ∈ gaugeGroup D.Slice,
      x = gaugeField D.isLocalFrameOn D.field g r) :
    ∃ B : Set (ℝ → MonopoleFloer.Field D.Slice), B.Countable ∧ (∀ b ∈ B, IsBasePath C b) ∧
      ∀ p, IsTame D.isLocalFrameOn D.field p →
        (∀ x ∈ C, IsMonopole D.isLocalFrameOn D.field p x ∧
          IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x)) →
        ∀ x ∈ C, ∀ y ∈ C, ∀ z, IsFlowLine D.isLocalFrameOn D.field p x y z →
          ∃ b ∈ B, ∃ J v, D.IsGaugedPath b z J v ∧ D.IsBoundedSection v := by
  obtain ⟨G, hG, hGc, hGe⟩ := exists_countable_gaugeGroup D.Slice
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  refine ⟨(fun s : MonopoleFloer.Field D.Slice × MonopoleFloer.Field D.Slice × (D.Slice → ℂ) =>
      stepPath s.1 (gaugeField D.isLocalFrameOn D.field s.2.2 s.2.1)) ''
        ((R : Set (MonopoleFloer.Field D.Slice)) ×ˢ (R : Set (MonopoleFloer.Field D.Slice)) ×ˢ G) ∩
      {b | IsBasePath C b}, ((R.countable_toSet.prod (R.countable_toSet.prod hGc)).image _).mono
        inter_subset_left, fun b hb => hb.2, fun p hp hCp x hx y hy z hz => ?_⟩
  obtain ⟨r, hr, g, hg, hxr⟩ := hR x hx
  obtain ⟨r', hr', g', hg', hyr⟩ := hR y hy
  have hi := inv_mem_gaugeGroup hg
  have hg0 (q : D.Slice) : g q ≠ 0 := norm_ne_zero_iff.1 ((hg.2 q).trans_ne one_ne_zero)
  have hgg := hGe (fun q => g' q * (g q)⁻¹) (mul_mem_gaugeGroup hg' hi)
  obtain ⟨h, hh, f, hf, hfh⟩ := hgg
  have hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun q => -f q := hf.neg
  have hrx : gaugeField D.isLocalFrameOn D.field (fun q => (g q)⁻¹) x = r := by
    rw [hxr, gaugeField_gaugeField hu0 hi hg]
    simp only [mul_inv_cancel₀ (hg0 _), gaugeField_one]
  have he : (fun q => Complex.exp ((-f q : ℝ) * Complex.I) * (g q)⁻¹) ∈ gaugeGroup D.Slice := by
    simpa using mul_mem_gaugeGroup (exp_mem_gaugeGroup hf' 1) hi
  have hry : gaugeField D.isLocalFrameOn D.field
      (fun q => Complex.exp ((-f q : ℝ) * Complex.I) * (g q)⁻¹) y =
        gaugeField D.isLocalFrameOn D.field h r' := by
    rw [hyr, gaugeField_gaugeField hu0 he hg']
    refine congrArg (gaugeField D.isLocalFrameOn D.field · r') (funext fun q => ?_)
    rw [mul_left_comm, hfh q, ← mul_assoc, ← Complex.exp_add]
    simp
  exact ⟨_, ⟨⟨(r, r', h), ⟨hr, hr', hh⟩, rfl⟩, isSmoothFamily_stepPath
    (hrx ▸ isSmoothField_gaugeField hn hi (hCp x hx).1.smooth)
    (hry ▸ isSmoothField_gaugeField hn he (hCp y hy).1.smooth),
    ⟨r, hrx ▸ hC x hx _ hi, fun _ => stepPath_of_le⟩, _, hry ▸ hC y hy _ he,
    fun _ => stepPath_of_ge⟩, D.exists_isGaugedPath hp (hCp x hx).1 (hCp x hx).2 (hCp y hy).1
      (hCp y hy).2 hz hi hf' hrx hry⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
