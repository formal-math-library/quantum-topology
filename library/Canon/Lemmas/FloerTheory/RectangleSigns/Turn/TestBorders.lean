/-
Test vectors and test forms under continuous families of changes of variable.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.MoveTests
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest

/-!
# Test borders under changes of variable

The value of a section at a point of the open strip depends norm continuously on the point.  So a
test form read through a continuous family of changes of variable varies norm continuously.  A
test vector of compact support in the open strip does too when the changes are invertible.  Every
Fredholm operator has a framing of such test vectors and test forms.

## Main definitions

* `FloerTheory.RectangleSigns.sectionValue`: the value at a point as a bounded map.
* `FloerTheory.RectangleSigns.IsInnerVector`: test vectors with support in the open strip.

## Main results

* `FloerTheory.RectangleSigns.continuousOn_sectionValue`: the continuity of the value.
* `FloerTheory.RectangleSigns.exists_innerFraming`: **framings of inner vectors and test forms**.
* `FloerTheory.RectangleSigns.continuousOn_pulledForm`,
  `FloerTheory.RectangleSigns.continuousOn_pulledVector`: **the continuity of pulled tests**.
-/

open MeasureTheory Set Filter Topology SingularInstanton
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FloerAnalysis.TR (Jet openStrip_subset_strip)
open ContinuousLinearMap (IsFredholm)
open Complex (equivRealProdCLM)
open scoped Real ENNReal NNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h}

open Classical in
/-- The value at a point of a section of the strip, as a bounded map. -/
def chartValue (d : ℕ) (y : ℝ × ℝ) : chartSpace (CR.realSubspace d) 4 →L[ℝ] (Fin d → ℂ) :=
  if hy : y ∈ strip then
    LinearMap.mkContinuous ((LinearMap.proj y).comp CR.rep)
      (TR.exists_norm_rep_le (d := d) (p := 4) (F₀ := fun _ => CR.realSubspace d)
        (F₁ := fun _ => CR.realSubspace d) (by norm_num) (by norm_num)).choose
      fun ξ => (TR.exists_norm_rep_le (by norm_num) (by norm_num)).choose_spec.2 ξ y hy
  else 0

/-- Its values. -/
theorem chartValue_apply {y : ℝ × ℝ} (hy : y ∈ strip) (ξ : chartSpace (CR.realSubspace d) 4) :
    chartValue d y ξ = CR.rep ξ y := by
  rw [chartValue, dif_pos hy]
  rfl

/-- It is norm continuous on the strip. -/
theorem continuousOn_chartValue : ContinuousOn (chartValue d) strip := by
  intro x hx
  refine (Metric.tendsto_nhds (α := chartSpace (CR.realSubspace d) 4 →L[ℝ] (Fin d → ℂ))).2
    fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := (CR.hasEquicontinuousReps (d := d) (p := 4) (by norm_num) (by norm_num)
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)).2 (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)]
    with y hy hyd
  refine ((dist_eq_norm (chartValue d y) (chartValue d x)).trans_le
    (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun ξ => ?_)).trans_lt (half_lt_self hε)
  rw [sub_apply, chartValue_apply hy, chartValue_apply hx]
  exact hd ξ y hy x hx hyd

/-- The value at a point of a section on the strip of a rectangle, as a bounded map. -/
def sectionValue (hh : 1 / 5 ≤ h) (y : ℝ × ℝ) : RectangleW d hh →L[ℝ] (Fin d → ℂ) :=
  LinearMap.mkContinuous ((LinearMap.proj y).comp rep) (exists_rep_bound (d := d) hh).choose
    fun ξ => ((exists_rep_bound hh).choose_spec.2 ξ).2 y

/-- Its values. -/
@[simp]
theorem sectionValue_apply (y : ℝ × ℝ) (ξ : RectangleW d hh) :
    sectionValue hh y ξ = rep ξ y :=
  rfl

/-- It is bounded. -/
theorem exists_norm_sectionValue_le (hh : 1 / 5 ≤ h) :
    ∃ K, ∀ y, ‖(sectionValue hh y : RectangleW d hh →L[ℝ] (Fin d → ℂ))‖ ≤ K :=
  ⟨_, fun _ => LinearMap.mkContinuous_norm_le _ (exists_rep_bound hh).choose_spec.1 _⟩

/-- **The value is norm continuous** off the punctures. -/
theorem continuousOn_sectionValue :
    ContinuousOn (sectionValue hh : ℝ × ℝ → RectangleW d hh →L[ℝ] (Fin d → ℂ))
      (puncturedStrip ({0, h} : Finset ℝ)) := by
  set C : Finset ℝ := {0, h}
  have hmain : ContinuousOn (fun y : ℝ × ℝ =>
      mainCut hole C y • (chartValue d y).comp (mainPart (hC := isSpaced_pair hh) (p := 4)))
      (puncturedStrip C) :=
    ((contDiff_mainCut (contDiff_profile _ _) C).continuous.continuousOn).smul
      ((continuousOn_chartValue.mono puncturedStrip_subset).clm_comp continuousOn_const)
  have hcorner : ∀ c : C, ContinuousOn (fun y : ℝ × ℝ => punctureCut outer c y •
      (chartValue d (holoMap (cornerMap c) y)).comp (cornerPart (hC := isSpaced_pair hh) (p := 4) c))
      (puncturedStrip C) := fun c =>
    ((contDiff_punctureCut (contDiff_profile _ _) _).continuous.continuousOn).smul
      ((continuousOn_chartValue.comp (continuousOn_holoMap_cornerMap c.2)
        fun x hx => mapsTo_holoMap_cornerMap hx.1).clm_comp continuousOn_const)
  refine (hmain.add (continuousOn_finsetSum (Finset.univ : Finset C) fun c _ => hcorner c)).congr
    fun y hy => ?_
  refine ContinuousLinearMap.ext fun ξ => ?_
  rw [sectionValue_apply, rep_apply ξ hy]
  simp only [Pi.add_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, chartValue_apply hy.1]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [chartValue_apply (mapsTo_holoMap_cornerMap hy.1)]

/-- The open strip lies off the punctures. -/
theorem openStrip_subset_puncturedStrip {C : Finset ℝ} : openStrip ⊆ puncturedStrip C :=
  fun _ hx => interior_strip_subset (interior_strip_eq_openStrip.symm ▸ hx)

/-- A scaled continuous map of compact support in the open strip. -/
def IsInnerVector (h : ℝ) (v : RectangleE d h) : Prop :=
  ∃ G : ℝ × ℝ → Fin d → ℂ, Continuous G ∧ HasCompactSupport G ∧ tsupport G ⊆ openStrip ∧
    v =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x => scale ({0, h} : Finset ℝ) x • G x

/-- The inner vectors as a subspace. -/
def innerVectors (d : ℕ) (h : ℝ) : Submodule ℝ (RectangleE d h) where
  carrier := {v | IsInnerVector h v}
  zero_mem' := ⟨0, continuous_const, HasCompactSupport.zero, by simp,
    (Lp.coeFn_zero _ _ _).trans (Eventually.of_forall fun x => by simp)⟩
  add_mem' := fun {u v} ⟨G, hG, hGc, hGs, hu⟩ ⟨G', hG', hGc', hGs', hv⟩ =>
    ⟨G + G', hG.add hG', hGc.add hGc', (tsupport_add G G').trans (union_subset hGs hGs'),
      coeFn_add_weighted hu hv⟩
  smul_mem' := fun c v ⟨G, hG, hGc, hGs, hv⟩ =>
    ⟨fun x => c • G x, hG.const_smul c,
      hGc.comp_left (g := fun z : Fin d → ℂ => c • z) (smul_zero c),
      (tsupport_smul_subset_right (fun _ => c) G).trans hGs, coeFn_smul_weighted c hv⟩

/-- A cutoff that is one away from the two edges. -/
def edgeCut (δ : ℝ) (x : ℝ × ℝ) : ℝ :=
  max 0 (min 1 (min (x.1 / δ - 1) ((1 - x.1) / δ - 1)))

/-- The cutoff is continuous with values in the interval. -/
theorem edgeCut_props (δ : ℝ) :
    Continuous (edgeCut δ) ∧ ∀ x, edgeCut δ x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  show Continuous fun x : ℝ × ℝ => max 0 (min 1 (min (x.1 / δ - 1) ((1 - x.1) / δ - 1)))
  fun_prop

/-- Cut off near the edges a map is supported in the open strip. -/
theorem tsupport_edgeCut_smul_subset {δ : ℝ} (hδ : 0 < δ) (G : ℝ × ℝ → Fin d → ℂ) :
    tsupport (fun x => edgeCut δ x • G x) ⊆ openStrip := by
  refine (closure_minimal (t := {x : ℝ × ℝ | δ ≤ x.1 ∧ x.1 ≤ 1 - δ}) ?_
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const))).trans fun x hx =>
      ⟨⟨lt_of_lt_of_le hδ hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩, trivial⟩
  intro x hx
  by_contra hout
  rw [mem_ofPred_eq, not_and_or, not_le, not_le] at hout
  have h0 : edgeCut δ x = 0 := max_eq_left (by
    rcases hout with h1 | h1
    · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      rw [sub_nonpos, div_le_one hδ]
      exact h1.le
    · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      rw [sub_nonpos, div_le_one hδ]
      linarith)
  exact hx (by simp [h0])

/-- Away from the edges the cutoff is one. -/
theorem edgeCut_eq_one {δ : ℝ} (hδ : 0 < δ) {x : ℝ × ℝ} (h1 : 2 * δ ≤ x.1)
    (h2 : x.1 ≤ 1 - 2 * δ) : edgeCut δ x = 1 := by
  refine (max_eq_right ?_).trans (min_eq_left ?_)
  · refine le_min zero_le_one (le_min ?_ ?_) <;> rw [sub_nonneg, le_div_iff₀ hδ] <;> linarith
  · refine le_min ?_ ?_ <;> rw [le_sub_iff_add_le, le_div_iff₀ hδ] <;> linarith

/-- The bands at the two edges are small. -/
theorem volume_edgeBands_le {δ : ℝ} (hδ : 0 ≤ δ) (R : ℝ) :
    (volume.restrict strip : Measure (ℝ × ℝ))
        ((Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1) ×ˢ Icc (-R) R) ≤
      ENNReal.ofReal ((2 * δ + 2 * δ) * (2 * R)) := by
  refine (Measure.restrict_apply_le _ _).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul' ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_ <;>
    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Cutting off near the edges changes a class little. -/
theorem exists_inner_close {G : ℝ × ℝ → Fin d → ℂ} (hG : Continuous G) (hGc : HasCompactSupport G)
    {g : Lp (Fin d → ℂ) 4 (volume.restrict strip : Measure (ℝ × ℝ))}
    (hgG : g =ᵐ[volume.restrict strip] G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g' : Lp (Fin d → ℂ) 4 (volume.restrict strip : Measure (ℝ × ℝ)))
      (G' : ℝ × ℝ → Fin d → ℂ), Continuous G' ∧ HasCompactSupport G' ∧ tsupport G' ⊆ openStrip ∧
        g' =ᵐ[volume.restrict strip] G' ∧ ‖g - g'‖ ≤ ε := by
  obtain ⟨B, hB⟩ := hG.bounded_above_of_compact_support hGc
  obtain ⟨R₀, hR₀⟩ := exists_height_of_hasCompactSupport hGc
  set R := |R₀|
  have hR : ∀ y : ℝ × ℝ, R < |y.2| → G y = 0 := fun y hy => hR₀ y ((le_abs_self R₀).trans_lt hy)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hc : Continuous fun δ : ℝ => B * ((2 * δ + 2 * δ) * (2 * R)) ^ (1 / 4 : ℝ) :=
    continuous_const.mul ((by fun_prop : Continuous fun δ : ℝ =>
      (2 * δ + 2 * δ) * (2 * R)).rpow_const fun _ => Or.inr (by norm_num))
  have hlim : Tendsto (fun δ : ℝ => B * ((2 * δ + 2 * δ) * (2 * R)) ^ (1 / 4 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hsmall, hδ₀⟩ :=
    ((hlim.eventually (eventually_le_nhds hε)).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ₀
  obtain ⟨hχc, hχ⟩ := edgeCut_props δ
  set G' : ℝ × ℝ → Fin d → ℂ := fun x => edgeCut δ x • G x
  have hG'c : Continuous G' := hχc.smul hG
  have hG's : HasCompactSupport G' :=
    hGc.mono fun x (hx : G' x ≠ 0) => fun hG0 => hx (by simp [G', hG0])
  set A : Set (ℝ × ℝ) := (Icc 0 (2 * δ) ∪ Icc (1 - 2 * δ) 1) ×ˢ Icc (-R) R
  have hAm : MeasurableSet A :=
    (measurableSet_Icc.union measurableSet_Icc).prod measurableSet_Icc
  have hvol := volume_edgeBands_le hδ.le R
  obtain ⟨w, hw, hwn⟩ : ∃ w : Lp ℝ 4 (volume.restrict strip : Measure (ℝ × ℝ)),
      w =ᵐ[volume.restrict strip] A.indicator (fun _ => (1 : ℝ)) ∧
        ‖w‖ ≤ ((2 * δ + 2 * δ) * (2 * R)) ^ (1 / 4 : ℝ) :=
    ⟨indicatorConstLp 4 hAm (hvol.trans_lt ENNReal.ofReal_lt_top).ne 1, indicatorConstLp_coeFn, by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
        ENNReal.toReal_ofNat]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal (by positivity) hvol) (by norm_num)⟩
  have hmem : MemLp G' 4 (volume.restrict strip : Measure (ℝ × ℝ)) :=
    (hG'c.memLp_of_hasCompactSupport hG's).restrict _
  refine ⟨hmem.toLp G', G', hG'c, hG's, tsupport_edgeCut_smul_subset hδ G, hmem.coeFn_toLp,
    le_trans ?_ ((mul_le_mul_of_nonneg_left hwn hB0).trans hsmall)⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := w) ?_
  filter_upwards [Lp.coeFn_sub g (hmem.toLp G'), hgG, hmem.coeFn_toLp, hw,
    ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with x h₁ h₂ h₃ h₄ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄]
  obtain ⟨h0, h1⟩ := hχ x
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA, norm_one, mul_one,
      show G x - G' x = (1 - edgeCut δ x) • G x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 h1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (hB x)
  · rw [indicator_of_notMem hxA, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero]
    by_cases hR' : R < |x.2|
    · simp [G', hR x hR']
    have hx2 : x.2 ∈ Icc (-R) R := abs_le.1 (not_lt.1 hR')
    have e := edgeCut_eq_one hδ (not_lt.1 fun h => hxA ⟨Or.inl ⟨hx.1.1, h.le⟩, hx2⟩)
      (not_lt.1 fun h => hxA ⟨Or.inr ⟨h.le, hx.1.2⟩, hx2⟩)
    simp [G', e]

/-- Inner vectors are dense. -/
theorem dense_innerVectors (h : ℝ) : Dense (innerVectors d h : Set (RectangleE d h)) := by
  obtain ⟨M, hM, hMe⟩ := exists_scale_strip (d := d) h
  have hd : Dense {g : Lp (Fin d → ℂ) 4 (volume.restrict strip : Measure (ℝ × ℝ)) |
      ∃ G : ℝ × ℝ → Fin d → ℂ, Continuous G ∧ HasCompactSupport G ∧ tsupport G ⊆ openStrip ∧
        g =ᵐ[volume.restrict strip] G} := by
    refine Metric.dense_iff.2 fun f r hr => ?_
    obtain ⟨g, ⟨G, hgG, hGc, hG⟩, hg⟩ := Metric.mem_closure_iff.1
      ((Lp.dense_hasCompactSupport_contDiff (E := ℝ × ℝ) (F := Fin d → ℂ) (p := 4)
        (μ := volume.restrict strip) (by norm_num)) f) (r / 2) (half_pos hr)
    obtain ⟨g', G', hc, hs, ht, he, hd⟩ :=
      exists_inner_close hG.continuous hGc hgG (show 0 < r / 4 by positivity)
    refine ⟨g', ?_, G', hc, hs, ht, he⟩
    rw [Metric.mem_ball]
    have hdd : dist g' g ≤ r / 4 := by rw [dist_comm, dist_eq_norm]; exact hd
    linarith [dist_triangle g' g f, dist_comm f g]
  refine (hM.dense_image M.continuous hd).mono ?_
  rintro _ ⟨g, ⟨G, hG, hGc, hGs, hgG⟩, rfl⟩
  refine ⟨G, hG, hGc, hGs, (hMe g).trans ?_⟩
  filter_upwards [(withDensity_absolutelyContinuous _ _ :
    puncturedMeasure ({0, h} : Finset ℝ) ≪ volume.restrict strip).ae_le hgG] with x hx
  rw [hx]

/-- **Every Fredholm operator has a framing of inner vectors and test forms.** -/
theorem exists_innerFraming {D : RectangleW d hh →L[ℝ] RectangleE d h} (hD : IsFredholm D) :
    ∃ f : RectangleBorder d hh, IsRectangleFraming f D ∧ (∀ j, IsInnerVector h (f.ψ j)) ∧
      ∀ i, ∃ ℓ, IsTestForm hh ℓ ∧ ∀ u, f.Q u i = ℓ u := by
  let U₀ : Submodule ℝ (RectangleW d hh) := (innerVectors d h).comap D.toLinearMap
  let Q₀ : Set (RectangleW d hh → ℝ) := {q | ∃ ℓ, IsTestForm hh ℓ ∧ q = ⇑ℓ}
  let R : Realisation U₀ (innerVectors d h) Q₀ (RectangleW d hh) (RectangleE d h) :=
    { emb := U₀.subtype
      tgt := (innerVectors d h).subtype
      emb_injective := Subtype.val_injective
      tgt_injective := Subtype.val_injective
      denseRange_tgt := by
        rw [Submodule.coe_subtype, DenseRange, Subtype.range_coe]
        exact dense_innerVectors h
      exists_form := by
        rintro _ ⟨ℓ, -, rfl⟩
        exact ⟨ℓ, fun u => rfl⟩
      forms_separate := fun u hu => Subtype.ext
        (eq_zero_of_testForms fun ℓ hℓ => hu _ ⟨ℓ, hℓ, rfl⟩) }
  have hR : R.Realises D D :=
    { isLinearMap := ⟨fun u v => D.map_add u.1 v.1, fun c u => D.map_smul c u.1⟩
      mapsTo := fun u => u.2
      comm := fun u => rfl
      regular := fun w t hwt => ⟨⟨w, show D w ∈ innerVectors d h from hwt ▸ t.2⟩, rfl⟩ }
  obtain ⟨b, hb⟩ := R.exists_framing hR hD
  choose ℓ hℓ hQ using hb.2.1
  have hψ : ∀ j, IsInnerVector h (b.ψ j) := hb.1
  have hb' : IsRectangleFraming b D :=
    ((banachRealisation _ _).isFraming_iff (banachRealisation_realises D) hD b
      (fun _ => trivial) (fun i => ⟨ℓ i, (hQ i).symm⟩) ℓ fun i u => congrFun (hQ i) u).2
      ((R.isFraming_iff hR hD b hb.1 (fun i => ⟨ℓ i, hℓ i, hQ i⟩) ℓ
        fun i u => congrFun (hQ i) u).1 hb)
  exact ⟨b, hb', hψ, fun i => ⟨ℓ i, hℓ i, fun u => congrFun (hQ i) u⟩⟩

variable {U : Set ℝ} {Φ Θ : ℝ × ℝ × ℝ → ℝ × ℝ}

/-- **A test form read through changes of variable varies continuously.** -/
theorem continuousOn_pulledForm {κ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) (hΘ : ContinuousOn Θ (U ×ˢ openStrip))
    (hΘm : MapsTo Θ (U ×ˢ openStrip) openStrip) {m : ℝ → RectangleW d hh →L[ℝ] ℝ}
    (hm : ∀ k ∈ U, ∀ ξ, m k ξ = ∫ y in strip, κ y (rep ξ (Θ (k, y)))) : ContinuousOn m U := by
  obtain ⟨K, hK⟩ := exists_norm_sectionValue_le (d := d) hh
  have hK0 : 0 ≤ K := (ContinuousLinearMap.opNorm_nonneg _).trans (hK 0)
  set μ : Measure (ℝ × ℝ) := volume.restrict strip
  have hμ : ∀ᵐ y ∂μ, y ∈ openStrip := by
    simp only [μ, ← restrict_openStrip]
    exact ae_restrict_mem isOpen_openStrip.measurableSet
  have hev : ∀ k ∈ U, ContinuousOn (fun y : ℝ × ℝ =>
      (sectionValue hh (Θ (k, y)) : RectangleW d hh →L[ℝ] (Fin d → ℂ))) openStrip := fun k hk =>
    ContinuousOn.comp (g := sectionValue hh) (f := fun y => Θ (k, y)) continuousOn_sectionValue
      (ContinuousOn.comp (g := Θ) (f := fun y => ((k, y) : ℝ × ℝ × ℝ)) hΘ
        (continuous_const.prodMk continuous_id).continuousOn fun y hy => ⟨hk, hy⟩)
      fun y hy => openStrip_subset_puncturedStrip (hΘm ⟨hk, hy⟩)
  have hsm : ∀ {V : Type} [NormedAddCommGroup V] {F : ℝ × ℝ → V}, ContinuousOn F openStrip →
      SecondCountableTopologyEither (ℝ × ℝ) V → AEStronglyMeasurable F μ := fun {V} _ {F} hF _ => by
    simp only [μ, ← restrict_openStrip]
    exact hF.aestronglyMeasurable isOpen_openStrip.measurableSet
  intro k₀ hk₀
  refine (Metric.tendsto_nhds (α := RectangleW d hh →L[ℝ] ℝ)).2 fun ε hε => ?_
  set N : ℝ → ℝ × ℝ → ℝ := fun k y =>
    ‖κ y‖ * ‖(sectionValue hh (Θ (k, y)) : RectangleW d hh →L[ℝ] (Fin d → ℂ)) -
      sectionValue hh (Θ (k₀, y))‖
  have hbd : Integrable (fun y => ‖κ y‖ * (K + K)) μ :=
    ((hκ.norm.integrable_of_hasCompactSupport hκc.norm).restrict).mul_const _
  have hNm : ∀ k ∈ U, AEStronglyMeasurable (N k) μ := fun k hk =>
    hsm (hκ.norm.continuousOn.mul (ContinuousOn.norm (E := RectangleW d hh →L[ℝ] (Fin d → ℂ))
      ((hev k hk).sub (hev k₀ hk₀)))) inferInstance
  have hNle : ∀ k y, ‖N k y‖ ≤ ‖κ y‖ * (K + K) := fun k y => by
    simp only [N]
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le (E := RectangleW d hh →L[ℝ] (Fin d → ℂ)) _ _).trans
      (add_le_add (hK _) (hK _))) (norm_nonneg _)
  have hlim : Tendsto (fun k => ∫ y, N k y ∂μ) (𝓝[U] k₀) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := N)
      (f := fun _ => (0 : ℝ)) (l := 𝓝[U] k₀) (fun y => ‖κ y‖ * (K + K))
      (eventually_mem_nhdsWithin.mono hNm) (Eventually.of_forall fun k =>
        Eventually.of_forall fun y => hNle k y) hbd ?_
    · simpa using this
    filter_upwards [hμ] with y hy
    have hc : ContinuousWithinAt (fun k => Θ (k, y)) U k₀ :=
      ContinuousWithinAt.comp (g := Θ) (f := fun k => ((k, y) : ℝ × ℝ × ℝ)) (hΘ (k₀, y) ⟨hk₀, hy⟩)
        (continuous_id.prodMk continuous_const).continuousWithinAt fun k hk => ⟨hk, hy⟩
    have hv := ContinuousWithinAt.comp (g := sectionValue (d := d) hh) (f := fun k => Θ (k, y))
      (continuousOn_sectionValue _ (openStrip_subset_puncturedStrip (hΘm ⟨hk₀, hy⟩))) hc
      fun k hk => openStrip_subset_puncturedStrip (hΘm ⟨hk, hy⟩)
    have := (Tendsto.norm (E := RectangleW d hh →L[ℝ] (Fin d → ℂ))
      (hv.tendsto.sub_const (sectionValue hh (Θ (k₀, y))))).const_mul ‖κ y‖
    simpa [N, Function.comp_def, ContinuousLinearMap.opNorm_zero] using this
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (eventually_le_nhds (half_pos hε))]
    with k hk hsmall
  refine ((dist_eq_norm (m k) (m k₀)).trans_le (ContinuousLinearMap.opNorm_le_bound _
    (half_pos hε).le fun ξ => ?_)).trans_lt (half_lt_self hε)
  have hint : ∀ i ∈ U, Integrable (fun y => κ y (rep ξ (Θ (i, y)))) μ := fun i hi => by
    refine Integrable.mono' (((hκ.norm.integrable_of_hasCompactSupport hκc.norm).restrict).mul_const
      (K * ‖ξ‖)) (hsm ?_ inferInstance) (Eventually.of_forall fun y => ?_)
    · exact hκ.continuousOn.clm_apply ((hev i hi).clm_apply continuousOn_const)
    · exact ((κ y).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((sectionValue hh (Θ (i, y))).le_of_opNorm_le (hK _) ξ)) (norm_nonneg _))
  rw [sub_apply, hm k hk, hm k₀ hk₀, ← integral_sub (hint k hk) (hint k₀ hk₀)]
  refine (norm_integral_le_of_norm_le (g := fun y => N k y * ‖ξ‖)
    ((hbd.mono' (hNm k hk) (Eventually.of_forall (hNle k))).mul_const _)
    (Eventually.of_forall fun y => ?_)).trans ?_
  · rw [← map_sub, ← sectionValue_apply (hh := hh), ← sectionValue_apply (hh := hh), ← sub_apply]
    exact ((κ y).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

/-- **An inner vector read through invertible changes of variable varies continuously.** -/
theorem continuousOn_pulledVector (hU : IsCompact U) (hΦ : ContinuousOn Φ (U ×ˢ openStrip))
    (hΘ : ContinuousOn Θ (U ×ˢ openStrip))
    (hΘm : MapsTo Θ (U ×ˢ openStrip) openStrip)
    (hinv : ∀ k ∈ U, ∀ x ∈ openStrip, Θ (k, Φ (k, x)) = x) {ρ : ℝ × ℝ × ℝ → ℂ}
    (hρ : ContinuousOn ρ (U ×ˢ openStrip)) {G : ℝ × ℝ → Fin d → ℂ} (hG : Continuous G)
    (hGc : HasCompactSupport G) (hGs : tsupport G ⊆ openStrip) {e : ℝ → RectangleE d h}
    (he : ∀ k ∈ U, e k =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun x =>
      scale ({0, h} : Finset ℝ) x • ρ (k, x) • G (Φ (k, x))) : ContinuousOn e U := by
  set μ : Measure (ℝ × ℝ) := volume.restrict strip
  obtain ⟨M, -, hM⟩ := exists_scale_strip (d := d) h
  set K : Set (ℝ × ℝ) := Θ '' (U ×ˢ tsupport G)
  have hK : IsCompact K :=
    (hU.prod hGc.isCompact).image_of_continuousOn (hΘ.mono (prod_mono le_rfl hGs))
  have hKo : K ⊆ openStrip :=
    image_subset_iff.2 fun p hp => hΘm ⟨hp.1, hGs hp.2⟩
  set F : ℝ × ℝ × ℝ → Fin d → ℂ := fun p => ρ p • G (Φ p)
  have hFc : ContinuousOn F (U ×ˢ openStrip) :=
    hρ.smul (hG.comp_continuousOn hΦ)
  have hF0 : ∀ k ∈ U, ∀ x ∈ openStrip, x ∉ K → F (k, x) = 0 := fun k hk x hx hxK => by
    have : G (Φ (k, x)) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      hxK ⟨(k, Φ (k, x)), ⟨hk, hm⟩, hinv k hk x hx⟩
    simp [F, this]
  have hμ : ∀ᵐ y ∂μ, y ∈ openStrip := by
    simp only [μ, ← restrict_openStrip]
    exact ae_restrict_mem isOpen_openStrip.measurableSet
  obtain ⟨w, hw⟩ : ∃ w : Lp ℝ 4 μ, w =ᵐ[μ] K.indicator fun _ => (1 : ℝ) :=
    ⟨indicatorConstLp 4 hK.measurableSet
      ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top).ne 1, indicatorConstLp_coeFn⟩
  have hmem : ∀ k ∈ U, MemLp (fun x => F (k, x)) 4 μ := fun k hk => by
    have hc : ContinuousOn (fun x => F (k, x)) openStrip :=
      ContinuousOn.comp (g := F) (f := fun x => ((k, x) : ℝ × ℝ × ℝ)) hFc
        (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨hk, hx⟩
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKo)
    refine ((Lp.memLp w).const_mul B).mono ?_ ?_
    · simp only [μ, ← restrict_openStrip]
      exact hc.aestronglyMeasurable isOpen_openStrip.measurableSet
    filter_upwards [hμ, hw] with x hx hwx
    rw [hwx]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, mul_one]
      exact (hB x hxK).trans (Real.le_norm_self B)
    · rw [hF0 k hk x hx hxK, norm_zero]
      exact norm_nonneg _
  have hev : ∀ k (hk : k ∈ U), e k = M ((hmem k hk).toLp _) := fun k hk => Lp.ext (by
    filter_upwards [he k hk, hM ((hmem k hk).toLp _), (withDensity_absolutelyContinuous _ _ :
      puncturedMeasure ({0, h} : Finset ℝ) ≪ μ).ae_le (hmem k hk).coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃])
  intro k₀ hk₀
  refine (Metric.tendsto_nhds (α := RectangleE d h)).2 fun ε hε => ?_
  have hn : 0 < ε / (2 * (‖M‖ * ‖w‖ + 1)) := by positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1
    ((hU.prod hK).uniformContinuousOn_of_continuous (hFc.mono (prod_mono le_rfl hKo))) _ hn
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds k₀ hδ)]
    with k hk hkd
  rw [hev k hk, hev k₀ hk₀, dist_eq_norm, ← map_sub]
  have hle : ‖(hmem k hk).toLp _ - (hmem k₀ hk₀).toLp _‖ ≤
      ε / (2 * (‖M‖ * ‖w‖ + 1)) * ‖w‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub ((hmem k hk).toLp _) ((hmem k₀ hk₀).toLp _),
      (hmem k hk).coeFn_toLp, (hmem k₀ hk₀).coeFn_toLp, hw, hμ] with x h₁ h₂ h₃ h₄ hx
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄]
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, norm_one, mul_one, ← dist_eq_norm]
      refine (hclose (k, x) ⟨hk, hxK⟩ (k₀, x) ⟨hk₀, hxK⟩ ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hkd
    · rw [hF0 k hk x hx hxK, hF0 k₀ hk₀ x hx hxK, sub_self, norm_zero]
      positivity
  refine ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg _))).trans_lt ?_
  have he' : ε / (2 * (‖M‖ * ‖w‖ + 1)) * (‖M‖ * ‖w‖ + 1) = ε / 2 := by field_simp
  nlinarith [norm_nonneg M, norm_nonneg w]

end FloerTheory.RectangleSigns

end
