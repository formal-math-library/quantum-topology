/-
Test vectors and test forms on the strip of a rectangle and their behaviour under moves.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.MovedMap
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.Sign
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedValues
import Canon.Lemmas.FloerAnalysis.TRI.WeightedScale
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Test borders

A test vector is a continuous map of compact support, scaled; a test form pairs the representative
of a section with a continuous kernel of compact support.  Every Fredholm operator on the strip of
a rectangle has a framing of test vectors and test forms.  Moved by a segment of moves, test
vectors and test forms change norm continuously, which general vectors and forms do not.

## Main definitions

* `FloerTheory.RectangleSigns.IsTestVector`, `FloerTheory.RectangleSigns.IsTestForm`: the tests.

## Main results

* `FloerTheory.RectangleSigns.exists_testFraming`: test framings exist.
* `FloerTheory.RectangleSigns.IsTestVector.continuousOn_move`,
  `FloerTheory.RectangleSigns.IsTestForm.continuousOn_move`: continuity.
-/

open Set Filter MeasureTheory Topology SingularInstanton
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FloerAnalysis.TR (Jet)
open ContinuousLinearMap (IsFredholm)
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H : ℝ} {g g' : ℝ → ℝ} {hh : 1 / 5 ≤ h} {hH : 1 / 5 ≤ H}

/-- The part of the strip of height at most `R`. -/
def heightBox (R : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (-R) R

/-- A map of compact support is supported in bounded height. -/
theorem exists_height_of_hasCompactSupport {V : Type*} [Zero V] {G : ℝ × ℝ → V}
    (hG : HasCompactSupport G) : ∃ R, ∀ y : ℝ × ℝ, R < |y.2| → G y = 0 := by
  obtain ⟨R, hR⟩ := hG.isCompact.exists_bound_of_continuousOn continuousOn_snd
  exact ⟨R, fun y hy => image_eq_zero_of_notMem_tsupport fun hm => (hR y hm).not_gt hy⟩

/-- A scaled continuous map of compact support. -/
def IsTestVector (h : ℝ) (v : RectangleE d h) : Prop :=
  ∃ G : ℝ × ℝ → Fin d → ℂ, Continuous G ∧ HasCompactSupport G ∧
    v =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x => scale ({0, h} : Finset ℝ) x • G x

/-- A pairing of the representative with a continuous kernel of compact support. -/
def IsTestForm (hh : 1 / 5 ≤ h) (ℓ : RectangleW d hh →L[ℝ] ℝ) : Prop :=
  ∃ k : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ, Continuous k ∧ HasCompactSupport k ∧
    ∀ η : RectangleW d hh, ℓ η = ∫ y in strip, k y (rep η y)

/-- The representative is measurable and bounded. -/
theorem exists_rep_bound (hh : 1 / 5 ≤ h) :
    ∃ K, 0 ≤ K ∧ ∀ η : RectangleW d hh,
      AEStronglyMeasurable (rep η) (volume.restrict strip) ∧ ∀ x, ‖rep η x‖ ≤ K * ‖η‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_rep_le (d := d) (hC := isSpaced_pair hh) (p := 4)
    (by norm_num) (by norm_num)
  refine ⟨K, hK0, fun η => ⟨?_, hK η⟩⟩
  rw [← restrict_openStrip]
  exact ((continuousOn_rep η).mono fun x hx =>
    interior_strip_subset (interior_strip_eq_openStrip.symm ▸ hx)).aestronglyMeasurable
      isOpen_openStrip.measurableSet

/-- The pairing with a continuous kernel of compact support is integrable. -/
theorem integrableOn_pairing (hh : 1 / 5 ≤ h) {k : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hk : Continuous k) (hkc : HasCompactSupport k) (η : RectangleW d hh) :
    IntegrableOn (fun y => k y (rep η y)) strip := by
  obtain ⟨K, -, hK⟩ := exists_rep_bound (d := d) hh
  refine Integrable.mono' ((hk.norm.integrable_of_hasCompactSupport hkc.norm).restrict.mul_const
    (K * ‖η‖)) ((ContinuousLinearMap.id ℝ ((Fin d → ℂ) →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      hk.aestronglyMeasurable (hK η).1) (Eventually.of_forall fun y => ?_)
  exact ((k y).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hK η).2 y) (norm_nonneg _))

/-- Every continuous kernel of compact support gives a test form. -/
theorem exists_testForm (hh : 1 / 5 ≤ h) {k : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ} (hk : Continuous k)
    (hkc : HasCompactSupport k) : ∃ ℓ : RectangleW d hh →L[ℝ] ℝ, IsTestForm hh ℓ ∧
      ∀ η, ℓ η = ∫ y in strip, k y (rep η y) := by
  obtain ⟨K, -, hK⟩ := exists_rep_bound (d := d) hh
  let F : RectangleW d hh →ₗ[ℝ] ℝ :=
    { toFun := fun η => ∫ y in strip, k y (rep η y)
      map_add' := fun η η' => by
        simp only [map_add, Pi.add_apply]
        exact integral_add (integrableOn_pairing hh hk hkc η) (integrableOn_pairing hh hk hkc η')
      map_smul' := fun c η => by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
        exact integral_const_mul c _ }
  refine ⟨F.mkContinuous ((∫ y in strip, ‖k y‖) * K) fun η => ?_, ⟨k, hk, hkc, fun η => rfl⟩,
    fun η => rfl⟩
  show ‖∫ y in strip, k y (rep η y)‖ ≤ _
  refine (norm_integral_le_of_norm_le ((hk.norm.integrable_of_hasCompactSupport
    hkc.norm).restrict.mul_const (K * ‖η‖)) (Eventually.of_forall fun y =>
      ((k y).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hK η).2 y) (norm_nonneg _)))).trans_eq ?_
  rw [integral_mul_const, mul_assoc]

/-- A section killed by all test forms is zero. -/
theorem eq_zero_of_testForms {η : RectangleW d hh}
    (hη : ∀ ℓ : RectangleW d hh →L[ℝ] ℝ, IsTestForm hh ℓ → ℓ η = 0) : η = 0 := by
  refine eq_zero_of_rep_ae (by norm_num) (by norm_num) ?_
  have hc : ContinuousOn (rep η) openStrip := (continuousOn_rep η).mono fun x hx =>
    interior_strip_subset (interior_strip_eq_openStrip.symm ▸ hx)
  have key : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ openStrip → rep η x = 0 := by
    refine isOpen_openStrip.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrableOn isOpen_openStrip.measurableSet) fun w hw hwc hws => ?_
    refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).2 fun L => ?_
    obtain ⟨ℓ, hℓ, hℓe⟩ := exists_testForm (d := d) hh (k := fun y => w y • L)
      (hw.continuous.smul continuous_const) hwc.smul_right
    have h0 := hη ℓ hℓ
    rw [hℓe] at h0
    have hsub : ∀ y, y ∉ openStrip → w y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h' => hy (hws h')
    have hi : IntegrableOn (fun y => w y • rep η y) openStrip := by
      obtain ⟨K, -, hK⟩ := exists_rep_bound (d := d) hh
      refine Integrable.mono' ((hw.continuous.norm.integrable_of_hasCompactSupport
        hwc.norm).restrict.mul_const (K * ‖η‖)) (hw.continuous.aestronglyMeasurable.smul
          (hc.aestronglyMeasurable isOpen_openStrip.measurableSet)) (Eventually.of_forall fun y =>
            (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ((hK η).2 y) (norm_nonneg _)))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := openStrip)
      fun y hy => by rw [hsub y hy, zero_smul]]
    rw [← L.integral_comp_comm hi]
    rw [← restrict_openStrip] at h0
    simpa using h0
  have : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict openStrip, rep η x = 0 :=
    (ae_restrict_iff' isOpen_openStrip.measurableSet).2 key
  rw [restrict_openStrip] at this
  exact (withDensity_absolutelyContinuous _ _).ae_le this

/-- Sums of weighted maps are weighted maps. -/
theorem coeFn_add_weighted {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {w : α → ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : Lp V 4 μ} {G G' : α → V}
    (hu : u =ᵐ[μ] fun x => w x • G x) (hv : v =ᵐ[μ] fun x => w x • G' x) :
    (u + v : Lp V 4 μ) =ᵐ[μ] fun x => w x • (G + G') x := by
  filter_upwards [Lp.coeFn_add u v, hu, hv] with x h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃, Pi.add_apply, smul_add]

/-- Multiples of weighted maps are weighted maps. -/
theorem coeFn_smul_weighted {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {w : α → ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) {v : Lp V 4 μ} {G : α → V}
    (hv : v =ᵐ[μ] fun x => w x • G x) : (c • v : Lp V 4 μ) =ᵐ[μ] fun x => w x • c • G x := by
  filter_upwards [Lp.coeFn_smul c v, hv] with x h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_comm]

/-- Sums of test vectors are test vectors. -/
theorem IsTestVector.add {u v : RectangleE d h} (hu : IsTestVector h u) (hv : IsTestVector h v) :
    IsTestVector h (u + v) := by
  obtain ⟨G, hG, hGc, hu⟩ := hu
  obtain ⟨G', hG', hGc', hv⟩ := hv
  exact ⟨G + G', hG.add hG', hGc.add hGc', coeFn_add_weighted hu hv⟩

/-- Multiples of test vectors are test vectors. -/
theorem IsTestVector.smul {v : RectangleE d h} (c : ℝ) (hv : IsTestVector h v) :
    IsTestVector h (c • v) := by
  obtain ⟨G, hG, hGc, hv⟩ := hv
  exact ⟨fun x => c • G x, hG.const_smul c, hGc.comp_left (g := fun z : Fin d → ℂ => c • z) (smul_zero c),
    coeFn_smul_weighted c hv⟩

/-- The test vectors as a subspace. -/
def testVectors (d : ℕ) (h : ℝ) : Submodule ℝ (RectangleE d h) where
  carrier := {v | IsTestVector h v}
  zero_mem' := ⟨0, continuous_const, HasCompactSupport.zero,
    (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun x => by simp)⟩
  add_mem' := IsTestVector.add
  smul_mem' := fun c _ hv => IsTestVector.smul c hv

/-- The scaled classes of the strip. -/
theorem exists_scale_strip (h : ℝ) :
    ∃ M : Lp (Fin d → ℂ) 4 (volume.restrict strip) →L[ℝ] RectangleE d h, DenseRange M ∧
      ∀ f, M f =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x =>
        scale ({0, h} : Finset ℝ) x • f x :=
  exists_scaleMul (measurable_puncturedDensity _) (one_le_puncturedDensity _) (by norm_num)
    (by norm_num)

/-- Test vectors are dense. -/
theorem dense_testVectors (h : ℝ) : Dense (testVectors d h : Set (RectangleE d h)) := by
  obtain ⟨M, hM, hMe⟩ := exists_scale_strip (d := d) h
  refine (hM.dense_image M.continuous
    (Lp.dense_hasCompactSupport_contDiff (p := 4) (μ := volume.restrict strip) (by norm_num))).mono
      ?_
  rintro _ ⟨f, ⟨G, hfG, hGc, hG⟩, rfl⟩
  refine ⟨G, hG.continuous, hGc, (hMe f).trans ?_⟩
  filter_upwards [(withDensity_absolutelyContinuous _ _ :
    puncturedMeasure ({0, h} : Finset ℝ) ≪ volume.restrict strip).ae_le hfG] with x hx
  rw [hx]

/-- **Every Fredholm operator has a framing of test vectors and test forms.** -/
theorem exists_testFraming {D : RectangleW d hh →L[ℝ] RectangleE d h} (hD : IsFredholm D) :
    ∃ f : RectangleBorder d hh, IsRectangleFraming f D ∧ (∀ j, IsTestVector h (f.ψ j)) ∧
      ∀ i, ∃ ℓ, IsTestForm hh ℓ ∧ ∀ u, f.Q u i = ℓ u := by
  let U₀ : Submodule ℝ (RectangleW d hh) := (testVectors d h).comap D.toLinearMap
  let Q₀ : Set (RectangleW d hh → ℝ) := {q | ∃ ℓ, IsTestForm hh ℓ ∧ q = ⇑ℓ}
  let R : Realisation U₀ (testVectors d h) Q₀ (RectangleW d hh) (RectangleE d h) :=
    { emb := U₀.subtype
      tgt := (testVectors d h).subtype
      emb_injective := Subtype.val_injective
      tgt_injective := Subtype.val_injective
      denseRange_tgt := by
        rw [Submodule.coe_subtype, DenseRange, Subtype.range_coe]
        exact dense_testVectors h
      exists_form := by
        rintro _ ⟨ℓ, -, rfl⟩
        exact ⟨ℓ, fun u => rfl⟩
      forms_separate := fun u hu => Subtype.ext
        (eq_zero_of_testForms fun ℓ hℓ => hu _ ⟨ℓ, hℓ, rfl⟩) }
  have hR : R.Realises D D :=
    { isLinearMap := ⟨fun u v => D.map_add u.1 v.1, fun c u => D.map_smul c u.1⟩
      mapsTo := fun u => u.2
      comm := fun u => rfl
      regular := fun w t hwt => ⟨⟨w, show D w ∈ testVectors d h from hwt ▸ t.2⟩, rfl⟩ }
  obtain ⟨b, hb⟩ := R.exists_framing hR hD
  choose ℓ hℓ hQ using hb.2.1
  have hψ : ∀ j, IsTestVector h (b.ψ j) := hb.1
  have hb' : IsRectangleFraming b D :=
    ((banachRealisation _ _).isFraming_iff (banachRealisation_realises D) hD b
      (fun _ => trivial) (fun i => ⟨ℓ i, (hQ i).symm⟩) ℓ fun i u => congrFun (hQ i) u).2
      ((R.isFraming_iff hR hD b hb.1 (fun i => ⟨ℓ i, hℓ i, hQ i⟩) ℓ
        fun i u => congrFun (hQ i) u).1 hb)
  exact ⟨b, hb', hψ, fun i => ⟨ℓ i, hℓ i, fun u => congrFun (hQ i) u⟩⟩

/-- **A moved family of kernels is uniformly continuous along a segment of moves.** -/
theorem exists_uniform_segment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hg : IsHeightMove h H g) (hg' : IsHeightMove h H g') {G : ℝ × ℝ → V} (hG : Continuous G)
    (hGc : HasCompactSupport G) :
    ∃ R, ∀ σ ∈ Icc (0 : ℝ) 1, (Continuous fun x : ℝ × ℝ =>
        deriv (fun t => (1 - σ) * g t + σ * g' t) x.2 •
          G (movePoint (fun t => (1 - σ) * g t + σ * g' t) x)) ∧
      (∀ x : ℝ × ℝ, R < |x.2| → G (movePoint (fun t => (1 - σ) * g t + σ * g' t) x) = 0) ∧
      ∀ ε > 0, ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ, ∀ x ∈ strip,
        ‖deriv (fun t => (1 - τ) * g t + τ * g' t) x.2 •
            G (movePoint (fun t => (1 - τ) * g t + τ * g' t) x) -
          deriv (fun t => (1 - σ) * g t + σ * g' t) x.2 •
            G (movePoint (fun t => (1 - σ) * g t + σ * g' t) x)‖ ≤ ε := by
  have hd : ∀ σ t : ℝ, deriv (fun t => (1 - σ) * g t + σ * g' t) t =
      (1 - σ) * deriv g t + σ * deriv g' t := fun σ t =>
    (((hg.hasDerivAt t).const_mul (1 - σ)).fun_add ((hg'.hasDerivAt t).const_mul σ)).deriv
  simp only [hd]
  set F : ℝ × ℝ × ℝ → V := fun z => ((1 - z.1) * deriv g z.2.2 + z.1 * deriv g' z.2.2) •
    G (movePoint (fun t => (1 - z.1) * g t + z.1 * g' t) z.2)
  have hF : Continuous F := by
    have c₁ := hg.contDiff.continuous
    have c₂ := hg'.contDiff.continuous
    have c₃ := hg.contDiff.continuous_deriv (by simp)
    have c₄ := hg'.contDiff.continuous_deriv (by simp)
    simp only [F, movePoint]
    fun_prop
  obtain ⟨R, hR⟩ := exists_height_of_hasCompactSupport hGc
  -- beyond the preimages of the height bound every member of the segment exceeds it
  set a₁ := max (Function.invFun g R) (Function.invFun g' R)
  set a₀ := min (Function.invFun g (-R)) (Function.invFun g' (-R))
  have hsupp : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℝ, max |a₀| |a₁| < |x.2| →
      G (movePoint (fun t => (1 - σ) * g t + σ * g' t) x) = 0 := by
    intro σ hσ x hx
    refine hR _ ?_
    show R < |(1 - σ) * g x.2 + σ * g' x.2|
    rcases lt_abs.1 hx with hpos | hneg
    · have hlt : a₁ < x.2 := ((le_abs_self _).trans (le_max_right _ _)).trans_lt hpos
      have e₁ := hg.strictMono ((le_max_left _ _).trans_lt hlt)
      have e₂ := hg'.strictMono ((le_max_right _ _).trans_lt hlt)
      rw [hg.apply_invFun] at e₁
      rw [hg'.apply_invFun] at e₂
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      nlinarith [mul_nonneg (sub_nonneg.2 hσ.2) (sub_pos.2 e₁).le,
        mul_nonneg hσ.1 (sub_pos.2 e₂).le, hσ.1, hσ.2]
    · have hlt : x.2 < a₀ := by linarith [neg_abs_le a₀, le_max_left |a₀| |a₁|]
      have e₁ := hg.strictMono (hlt.trans_le (min_le_left _ _))
      have e₂ := hg'.strictMono (hlt.trans_le (min_le_right _ _))
      rw [hg.apply_invFun] at e₁
      rw [hg'.apply_invFun] at e₂
      refine lt_of_lt_of_le ?_ (neg_le_abs _)
      nlinarith [mul_nonneg (sub_nonneg.2 hσ.2) (sub_pos.2 e₁).le,
        mul_nonneg hσ.1 (sub_pos.2 e₂).le, hσ.1, hσ.2]
  refine ⟨max |a₀| |a₁|, fun σ hσ => ⟨hF.comp (Continuous.prodMk continuous_const continuous_id),
    hsupp σ hσ, fun ε hε => ?_⟩⟩
  have hu := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -max |a₀| |a₁|) (b := max |a₀| |a₁|))) |>.uniformContinuousOn_of_continuous
        hF.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds σ hδ)]
    with τ hτ hdist x hx
  by_cases hb : |x.2| ≤ max |a₀| |a₁|
  · have hd' : dist (τ, x) (σ, x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hdist
    exact (dist_eq_norm (F (τ, x)) (F (σ, x))).ge.trans (hclose (τ, x)
      ⟨hτ, hx.1, abs_le.1 hb⟩ (σ, x) ⟨hσ, hx.1, abs_le.1 hb⟩ hd').le
  · rw [hsupp τ hτ x (not_le.1 hb), hsupp σ hσ x (not_le.1 hb), smul_zero, smul_zero, sub_zero,
      norm_zero]
    exact hε.le

/-- **Moved test vectors vary continuously.** -/
theorem IsTestVector.continuousOn_move {v : RectangleE d H} (hv : IsTestVector H v)
    (hg : IsHeightMove h H g) (hg' : IsHeightMove h H g') (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H)
    {e : ℝ → RectangleE d h} (he : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1),
      e σ = moveFields (hg.segment hg' hσ) hh hH v) : ContinuousOn e (Icc 0 1) := by
  obtain ⟨G, hG, hGc, hv⟩ := hv
  obtain ⟨M, -, hM⟩ := exists_scale_strip (d := d) h
  obtain ⟨R, hR⟩ := exists_uniform_segment hg hg' hG hGc
  set k : ℝ → ℝ → ℝ := fun σ t => (1 - σ) * g t + σ * g' t
  set F : ℝ → ℝ × ℝ → Fin d → ℂ := fun σ x => deriv (k σ) x.2 • G (movePoint (k σ) x)
  have hsupp : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℝ, R < |x.2| → F σ x = 0 := fun σ hσ x hx => by
    simp only [F, k, (hR σ hσ).2.1 x hx, smul_zero]
  have hbox : IsCompact (heightBox R) := isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ σ ∈ Icc (0 : ℝ) 1, MemLp (F σ) 4 (volume.restrict strip) := fun σ hσ => by
    obtain ⟨B, hB⟩ := hbox.exists_bound_of_continuousOn (hR σ hσ).1.continuousOn
    have hind : MemLp ((heightBox R).indicator fun _ => B) 4
        (volume.restrict strip : Measure (ℝ × ℝ)) :=
      memLp_indicator_const _ hbox.measurableSet _ (Or.inr
        ((Measure.restrict_apply_le _ _).trans_lt hbox.measure_lt_top).ne)
    refine hind.mono (hR σ hσ).1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with x hx
    by_cases hb : x ∈ heightBox R
    · rw [indicator_of_mem hb]
      exact (hB x hb).trans (Real.le_norm_self B)
    · rw [show F σ x = 0 from hsupp σ hσ x (not_le.1 fun h' => hb ⟨hx.1, abs_le.1 h'⟩), norm_zero]
      exact norm_nonneg _
  have hev : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1), e σ = M ((hmem σ hσ).toLp _) := fun σ hσ => by
    rw [he σ hσ, coe_moveFields]
    refine Lp.ext ?_
    filter_upwards [coeFn_moveTarget (hg.segment hg' hσ) hh hH v,
      ae_movePoint (hg.segment hg' hσ) hh hH hv, hM ((hmem σ hσ).toLp _),
      (withDensity_absolutelyContinuous _ _ :
        puncturedMeasure ({0, h} : Finset ℝ) ≪ volume.restrict strip).ae_le
          (hmem σ hσ).coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
    simp only [F, k, moveRatio, smul_smul]
    refine congrArg (· • _) ?_
    linear_combination scale ({0, h} : Finset ℝ) x *
      deriv (fun t => (1 - σ) * g t + σ * g' t) x.2 *
        (scale_spec ({0, H} : Finset ℝ) (movePoint (fun t => (1 - σ) * g t + σ * g' t) x)).2.2
  intro σ hσ
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w, hw⟩ : ∃ w : Lp ℝ 4 (volume.restrict strip : Measure (ℝ × ℝ)),
      w =ᵐ[volume.restrict strip] (heightBox R).indicator fun _ => (1 : ℝ) :=
    ⟨indicatorConstLp 4 hbox.measurableSet
      ((Measure.restrict_apply_le _ _).trans_lt hbox.measure_lt_top).ne 1,
      indicatorConstLp_coeFn⟩
  have hδ : 0 < ε / (2 * (‖M‖ * ‖w‖ + 1)) := by positivity
  filter_upwards [self_mem_nhdsWithin, (hR σ hσ).2.2 _ hδ] with τ hτ hclose
  rw [hev τ hτ, hev σ hσ, dist_eq_norm, ← map_sub]
  have hle : ‖(hmem τ hτ).toLp _ - (hmem σ hσ).toLp _‖ ≤ ε / (2 * (‖M‖ * ‖w‖ + 1)) * ‖w‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub ((hmem τ hτ).toLp _) ((hmem σ hσ).toLp _),
      (hmem τ hτ).coeFn_toLp, (hmem σ hσ).coeFn_toLp, hw,
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with x h₁ h₂ h₃ h₄ hx
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄]
    by_cases hb : x ∈ heightBox R
    · rw [indicator_of_mem hb, norm_one, mul_one]
      exact hclose x hx
    · have hx2 : R < |x.2| := not_le.1 fun h' => hb ⟨hx.1, abs_le.1 h'⟩
      rw [hsupp τ hτ x hx2, hsupp σ hσ x hx2, sub_zero, norm_zero]
      positivity
  refine ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))).trans_lt ?_
  have hn : ε / (2 * (‖M‖ * ‖w‖ + 1)) * (‖M‖ * ‖w‖ + 1) = ε / 2 := by field_simp
  nlinarith [norm_nonneg M, norm_nonneg w]

/-- A form moved by a move pairs with the moved kernel. -/
theorem testForm_move {ℓ : RectangleW d hH →L[ℝ] ℝ} {k : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hℓ : ∀ η : RectangleW d hH, ℓ η = ∫ y in strip, k y (rep η y))
    (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) (ξ : RectangleW d hh) :
    ℓ ((moveSections hg hh hH).symm ξ) =
      ∫ x in strip, (deriv g x.2 • k (movePoint g x)) (rep ξ x) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set η := (moveSections hg hh hH).symm ξ with hη
  have e : ξ = moveSections hg hh hH η := by rw [hη, ContinuousLinearEquiv.apply_symm_apply]
  have himage : movePoint g '' strip = strip := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ⟨hx.1, trivial⟩) fun y hy =>
      ⟨(y.1, Function.invFun g y.2), ⟨hy.1, trivial⟩, Prod.ext rfl (hg.apply_invFun y.2)⟩
  have hrep : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      rep ξ x = rep η (movePoint g x) := by
    refine (restrict_strip_absolutelyContinuous ({0, h} : Finset ℝ)).ae_le ?_
    filter_upwards [rep_ae_eq ξ, ae_movePoint hg hh hH (rep_ae_eq η),
      coeFn_moveJets hg hh hH (η : Lp (Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ)))]
      with x h₁ h₂ h₃
    rw [← h₁, ← h₂, e, coe_moveSections, h₃]
  rw [hℓ]
  conv_lhs => rw [← himage]
  rw [integral_image_eq_integral_abs_det_fderiv_smul (f := movePoint g) volume
    (show MeasurableSet strip from measurableSet_Icc.prod MeasurableSet.univ)
    (f' := fun x => (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv g x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun x _ => (hasFDerivAt_vertical hg.contDiff x).hasFDerivWithinAt)
    (fun x _ y _ e => Prod.ext (congrArg Prod.fst e :)
      (hg.strictMono.injective (congrArg Prod.snd e :)))]
  refine integral_congr_ae (hrep.mono fun x hx => ?_)
  simp only [det_vertical, abs_of_pos (hg.deriv_pos _), hx, smul_apply]

/-- **Moved test forms vary continuously.** -/
theorem IsTestForm.continuousOn_move {ℓ : RectangleW d hH →L[ℝ] ℝ} (hℓ : IsTestForm hH ℓ)
    (hg : IsHeightMove h H g) (hg' : IsHeightMove h H g') (hh : 1 / 5 ≤ h)
    {m : ℝ → RectangleW d hh →L[ℝ] ℝ} (hm : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1) ξ,
      m σ ξ = ℓ ((moveSections (hg.segment hg' hσ) hh hH).symm ξ)) :
    ContinuousOn m (Icc 0 1) := by
  obtain ⟨k, hk, hkc, hℓe⟩ := hℓ
  obtain ⟨R, hR⟩ := exists_uniform_segment hg hg' hk hkc
  obtain ⟨K, hK0, hK⟩ := exists_rep_bound (d := d) hh
  set F : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ := fun σ x =>
    deriv (fun t => (1 - σ) * g t + σ * g' t) x.2 •
      k (movePoint (fun t => (1 - σ) * g t + σ * g' t) x)
  have hbox : IsCompact (heightBox R) := isCompact_Icc.prod isCompact_Icc
  have hsub : heightBox R ⊆ strip := fun x hx => ⟨hx.1, trivial⟩
  have hzero : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ x ∈ strip \ heightBox R, F σ x = 0 :=
    fun σ hσ x hx => by
      simp only [F, (hR σ hσ).2.1 x (not_le.1 fun h' => hx.2 ⟨hx.1.1, abs_le.1 h'⟩), smul_zero]
  have hform : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ ξ : RectangleW d hh,
      IntegrableOn (fun x => F σ x (rep ξ x)) (heightBox R) ∧
        m σ ξ = ∫ x in heightBox R, F σ x (rep ξ x) := fun σ hσ ξ => by
    constructor
    · obtain ⟨B, hB⟩ := hbox.exists_bound_of_continuousOn (hR σ hσ).1.continuousOn
      refine Integrable.mono' (integrableOn_const (C := B * (K * ‖ξ‖)) hbox.measure_lt_top.ne)
        ((ContinuousLinearMap.id ℝ ((Fin d → ℂ) →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
          (hR σ hσ).1.aestronglyMeasurable ((hK ξ).1.mono_measure
            (Measure.restrict_mono hsub le_rfl))) ?_
      filter_upwards [ae_restrict_mem hbox.measurableSet] with x hx
      exact ((F σ x).le_opNorm _).trans (mul_le_mul (hB x hx) ((hK ξ).2 x) (norm_nonneg _)
        ((norm_nonneg _).trans (hB x hx)))
    · rw [hm σ hσ, testForm_move hℓe]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Icc.prod MeasurableSet.univ) hsub fun x hx => by
          show F σ x (rep ξ x) = 0
          rw [hzero σ hσ x hx, zero_apply]
  intro σ hσ
  refine (Metric.tendsto_nhds (α := RectangleW d hh →L[ℝ] ℝ)).2 fun ε hε => ?_
  set V := (volume : Measure (ℝ × ℝ)).real (heightBox R)
  have hV : 0 ≤ V := measureReal_nonneg
  have hδ : 0 < ε / (2 * (K * V + 1)) := by positivity
  filter_upwards [self_mem_nhdsWithin, (hR σ hσ).2.2 _ hδ] with τ hτ hclose
  refine lt_of_le_of_lt ((dist_eq_norm (m τ) (m σ)).trans_le <| ContinuousLinearMap.opNorm_le_bound _
    (show (0 : ℝ) ≤ ε / (2 * (K * V + 1)) * K * V by positivity) fun ξ => ?_) ?_
  · rw [sub_apply, (hform τ hτ ξ).2, (hform σ hσ ξ).2,
      ← integral_sub (hform τ hτ ξ).1 (hform σ hσ ξ).1]
    refine (norm_setIntegral_le_of_norm_le_const (C := ε / (2 * (K * V + 1)) * (K * ‖ξ‖))
      hbox.measure_lt_top fun x hx => ?_).trans_eq (by ring)
    rw [← sub_apply]
    exact ((F τ x - F σ x).le_opNorm _).trans
      (mul_le_mul (hclose x (hsub hx)) ((hK ξ).2 x) (norm_nonneg _) hδ.le)
  · have hn : ε / (2 * (K * V + 1)) * (K * V + 1) = ε / 2 := by field_simp
    nlinarith

end FloerTheory.RectangleSigns

end
