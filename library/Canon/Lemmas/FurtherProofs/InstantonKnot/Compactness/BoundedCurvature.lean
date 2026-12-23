/-
Connections with bounded curvature on a closed manifold are close to each other modulo gauge
transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Patching
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Tame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.RadialGauge
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Connections with bounded curvature

Connections with bounded curvature are small in gauges on small balls, of a size which depends only
on the bound.  The transition functions between these gauges have bounded derivatives, so they
converge along ultrafilters, and the gauges can be patched.  So a family of connections with bounded
curvature on a closed manifold is Cauchy along every ultrafilter, for the uniform distance modulo
gauge transformations.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gauge_near_point`: gauges near a point.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gauge_of_curvature_le`: the gauge
  transformations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {T : MetricFrame I M n}

/-- The distance of a connection from the one which is trivial in a gauge. -/
theorem norm_sub_ofLocalForm_zero_le {F : QuaternionBundle T} {k : T.Index}
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : T.piece k) :
    ‖A x - F.ofLocalForm k 0 x‖ ≤ ∑ i, ‖F.localForm k A i x‖ := by
  have h : F.forms.turn k x (A x - F.ofLocalForm k 0 x) =
      WithLp.toLp 2 fun i => F.localForm k A i x := by
    have h0 (i : Fin n) := localForm_eq (F := F) (A := F.ofLocalForm k 0) i x
    simp only [localForm_ofLocalForm, Pi.zero_apply, MetricBundle.read] at h0
    ext i : 1
    rw [map_sub, PiLp.sub_apply, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_right (h0 i).symm]
    exact (localForm_eq i x).symm
  rw [← (F.forms.turn k x).norm_map, h, PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

/-- **Gauges near a point** in which all connections with bounded curvature are close to one
form. -/
theorem exists_gauge_near_point [I.Boundaryless] (F : QuaternionBundle T) (x₀ : M) (K : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ (U : Set M) (D : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]), IsOpen U ∧ x₀ ∈ U ∧
      (∀ x ∈ U, F.forms.IsSmoothAt D x) ∧ ∀ A, F.IsConnection A →
        (∀ i j x, ‖F.curvature A i j x‖ ≤ K) → ∃ u : M → ℍ[ℝ], ∀ x ∈ U,
          (F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ ‖F.gaugeTransform u A x - D x‖ ≤ ε := by
  set k := T.index x₀
  obtain ⟨U, hU, hxU, h⟩ := PropertyP.exists_gauge_near_point (T.isLocalFrameOn_gaugeFrame k)
    (⟨x₀, T.mem_source_index x₀⟩ : T.piece k) (∑ _i : Fin n, ∑ _j : Fin n, K) hε
  refine ⟨Subtype.val '' U, F.ofLocalForm k 0, (T.isOpen_source k).isOpenMap_subtype_val _ hU,
    ⟨_, hxU, rfl⟩, ?_, fun A hA hK => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    refine isSmoothAt_forms_iff.2 fun i => ?_
    rw [localForm_ofLocalForm]
    exact contMDiffAt_const
  obtain ⟨u, hu⟩ := h (F.localForm k A) (fun i => ⟨(isConnection_iff.1 hA k i).1,
    (isConnection_iff.1 hA k i).2.1⟩) fun i j x => by
      rw [← sum_turn_curvature (hA.1.isDiffAt _)]
      refine norm_sum_le_of_le _ fun p _ => norm_sum_le_of_le _ fun q _ => ?_
      rw [norm_smul, LinearIsometryEquiv.norm_map, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (T.abs_turn_le_one k x i p)
        (norm_nonneg _) (T.abs_turn_le_one k x j q))).trans (hK p q x)
  have hr : (fun z : T.piece k => F.read k (F.ofPiece k u) z) = u :=
    funext fun z => F.read_ofPiece u z
  refine ⟨F.ofPiece k u, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hu x hx
  have h4 : F.IsSmoothAt (F.ofPiece k u) x :=
    (MetricBundle.isSmoothAt_iff x.2).2 (contMDiffAt_subtype_iff.1 (by rw [hr]; exact h1))
  have h5 : ‖F.ofPiece k u x‖ = 1 := (F.norm_ofPiece u x).trans h2
  refine ⟨⟨h4, h5⟩, (norm_sub_ofLocalForm_zero_le _ x).trans (le_trans (le_of_eq ?_) h3)⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localForm_gaugeTransform h4.isDiffAt (norm_ne_zero_iff.1 (by simp [h5])), hr]

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M]

/-- **Connections with bounded curvature** are close to each other modulo gauge transformations,
along an ultrafilter. -/
theorem exists_gauge_of_curvature_le (F : QuaternionBundle T) {κ : Type*} {l : Ultrafilter κ}
    {B : κ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hB : ∀ k, F.IsConnection (B k)) {K : ℝ}
    (hK : ∀ᶠ k in l, ∀ i j x, ‖F.curvature (B k) i j x‖ ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ l, ∀ k ∈ s, ∀ m ∈ s, ∃ g ∈ F.gaugeGroup,
      ∀ x, ‖F.gaugeTransform g (B k) x - B m x‖ ≤ ε := by
  classical
  choose U D hUo hxU hD hU using fun x => F.exists_gauge_near_point x K
    (show 0 < ε / 8 by positivity)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U fun x => (hUo x).mem_nhds (hxU x)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : t => U i) (fun i => hUo i) fun x _ => by
      have h1 : x ∈ ⋃ i ∈ t, U i := ht ▸ trivial
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 h1
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩
  set w : t → M → ℝ := fun i => f i
  have hw (i : t) : ContMDiff I 𝓘(ℝ) ∞ (w i) := (f i).contMDiff
  have hw0 (i : t) (x : M) : 0 ≤ w i x := f.nonneg i x
  have hwU (i : t) : tsupport (w i) ⊆ U i := hf i
  have hw1 (x : M) : ∑ i, w i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one (mem_univ x)
  -- the derivatives of the partition are bounded
  obtain ⟨W, hW⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x => ∑ i, ‖(MetricBundle.trivial T ℝ).gradient (w i) x‖)
    (continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.2 fun x =>
      (MetricBundle.isSmoothAt_trivial.2 (hw i x)).gradient.continuousAt_norm).continuousOn
  set δ : ℝ := min (1 / 2) (ε / (4 * (|W| + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  -- the gauges
  set s₀ : Set κ := {k | ∀ i j x, ‖F.curvature (B k) i j x‖ ≤ K}
  choose! u hu using fun (i : t) (k : κ) (hk : k ∈ s₀) => hU i (B k) (hB k) hk
  have h0 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  -- the transition functions
  have htrans (i j : t) : ∃ s ∈ l, ∀ k ∈ s, ∀ m ∈ s, ∀ x ∈ tsupport (w i) ∩ tsupport (w j),
      ‖(u i k x)⁻¹ * u j k x - (u i m x)⁻¹ * u j m x‖ ≤ δ := by
    have key (x : M) (hx : x ∈ tsupport (w i) ∩ tsupport (w j)) : ∃ V ∈ 𝓝 x, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ᶠ k in (l : Filter κ), (∀ y ∈ V, F.IsSmoothAt (fun y => (u i k y)⁻¹ * u j k y) y ∧
          ‖(u i k y)⁻¹ * u j k y‖ₑ ≤ C) ∧ eLpNorm (F.gradient fun y => (u i k y)⁻¹ * u j k y)
            (n + 2) (T.volume.restrict V) ≤ C := by
      have hi := hwU i hx.1
      have hj := hwU j hx.2
      have h1 : ContinuousAt (fun y => ‖D i y‖ + ‖D j y‖) x :=
        (hD i x hi).continuousAt_norm.add (hD j x hj).continuousAt_norm
      obtain ⟨V', hV', hVfin⟩ := T.volume.finiteAt_nhds x
      obtain ⟨V, hVs, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hV'
        (((hUo i).inter (hUo j)).mem_nhds ⟨hi, hj⟩)) (h1.eventually_lt_const (lt_add_one _)))
      set C : ℝ := ‖D i x‖ + ‖D j x‖ + 1 + ε / 4 with hC
      set C' : ℝ≥0∞ := (T.volume.restrict V) univ ^ (n + 2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal C
      refine ⟨V, hVo.mem_nhds hxV, C' + 1, ?_, ?_⟩
      · have hV : (T.volume.restrict V) univ ≠ ⊤ := by
          rw [Measure.restrict_apply_univ]
          exact ((measure_mono fun y hy => (hVs hy).1.1).trans_lt hVfin).ne
        exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
          (by positivity) hV) ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
      filter_upwards [hK] with k hk
      have h2 (y : M) (hy : y ∈ V) := hu i k hk y (hVs hy).1.2.1
      have h3 (y : M) (hy : y ∈ V) := hu j k hk y (hVs hy).1.2.2
      refine ⟨fun y hy => ⟨isSmoothAt_mul (isSmoothAt_inv (h2 y hy).1.1 (h0 (h2 y hy).1.2))
        (h3 y hy).1.1, le_trans (le_of_eq ?_) le_add_self⟩, ?_⟩
      · rw [← ofReal_norm, norm_mul, norm_inv, (h2 y hy).1.2, (h3 y hy).1.2]
        simp
      refine (eLpNorm_le_of_ae_bound (C := C) ?_).trans le_self_add
      filter_upwards [ae_restrict_mem hVo.measurableSet] with y hy
      have h4 : ‖D i y‖ + ‖D j y‖ < ‖D i x‖ + ‖D j x‖ + 1 := (hVs hy).2
      refine (norm_gradient_transition_le (A := B k) (h2 y hy).1.1 (h2 y hy).1.2 (h3 y hy).1.1
        (h3 y hy).1.2).trans ?_
      linarith [(h2 y hy).2, (h3 y hy).2,
        norm_le_norm_add_norm_sub' (F.gaugeTransform (u i k) (B k) y) (D i y),
        norm_le_norm_add_norm_sub' (F.gaugeTransform (u j k) (B k) y) (D j y)]
    obtain ⟨s, hs, h⟩ := F.exists_forall_enorm_sub_le (p := n + 2)
      (by exact_mod_cast (by lia : 1 < n + 2)) (by exact_mod_cast (by lia : n < n + 2))
      (by norm_num) ((isClosed_tsupport (w i)).inter (isClosed_tsupport (w j))).isCompact key
      (ENNReal.ofReal_pos.2 hδ0)
    refine ⟨s, hs, fun k hk m hm x hx => ?_⟩
    have h1 := h k hk m hm x hx
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ0.le] at h1
  choose s hs hsδ using htrans
  refine ⟨s₀ ∩ ⋂ i, ⋂ j, s i j, inter_mem hK (iInter_mem.2 fun i => iInter_mem.2 fun j => hs i j),
    fun k hk m hm => ?_⟩
  have hk' (i j : t) : k ∈ s i j := mem_iInter₂.1 hk.2 i j
  have hm' (i j : t) : m ∈ s i j := mem_iInter₂.1 hm.2 i j
  obtain ⟨g, hg, h⟩ := exists_gauge_of_pieces (F := F) (A := B k) (B := B m) (w := w) (δ := δ)
    (u := fun i => u i k) (v := fun i => u i m) (hB k).2 (hB m).2 (fun i => ⟨hw i, hw0 i⟩) hw1
    (fun i x hx => ⟨(hu i k hk.1 x (hwU i hx)).1, (hu i m hm.1 x (hwU i hx)).1⟩)
    (min_le_left _ _) fun i j x hx => hsδ i j m (hm' i j) k (hk' i j) x hx
  refine ⟨g, hg, fun x => (h x).trans ?_⟩
  have h1 : ∑ i, w i x * ‖F.gaugeTransform (u i k) (B k) x - F.gaugeTransform (u i m) (B m) x‖ ≤
      ε / 4 := by
    rw [← one_mul (ε / 4), ← hw1 x, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hx : x ∈ tsupport (w i)
    · refine mul_le_mul_of_nonneg_left ?_ (hw0 i x)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (F.gaugeTransform (u i k) (B k) x) (D i x)
        (F.gaugeTransform (u i m) (B m) x)
      have h3 := (hu i m hm.1 x (hwU i hx)).2
      rw [norm_sub_rev] at h3
      linarith [(hu i k hk.1 x (hwU i hx)).2]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have h2 : (∑ i, ‖(MetricBundle.trivial T ℝ).gradient (w i) x‖) * δ ≤ ε / 4 := by
    have h3 := min_le_right (1 / 2) (ε / (4 * (|W| + 1)))
    rw [← hδ, le_div_iff₀ (by positivity)] at h3
    have h4 := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((hW x (mem_univ x)).trans (le_abs_self W))) hδ0.le
    linarith
  linarith

end FurtherProofs.InstantonKnot.QuaternionBundle
