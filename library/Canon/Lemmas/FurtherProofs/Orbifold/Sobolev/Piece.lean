/-
The inequality of Sobolev on pieces of Riemannian orbifolds of dimension four.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Piece
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Local
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Trivial

/-!
# The inequality of Sobolev on pieces of orbifolds

On a Riemannian orbifold of dimension four the fourth power of a function is bounded by the square
of its energy.  The constant of an orbifold which is covered by countably many pieces depends only
on those of the pieces and on the overlap of cut-offs.  A small piece is covered by an open set of
the manifold over the orbifold, where the inequality is known.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.energy`: the energy of a function.
* `FurtherProofs.Orbifold.MetricFrame.IsSobolevPiece`: the inequality for functions with support
  in a set.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSobolevPiece.of_cutoffs`: pieces together.
* `FurtherProofs.Orbifold.MetricFrame.exists_isSobolevPiece_of_isCompact`: the inequality on
  compact sets.
* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.isSobolevPiece`: pieces are carried along
  identifications.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

/-- The square of a sum. -/
private theorem enorm_add_sq_le (a b : ℝ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : (‖a‖₊ + ‖b‖₊) ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) := by
    simpa using add_pow_le (zero_le (a := ‖a‖₊)) (zero_le (a := ‖b‖₊)) 2
  calc ‖a + b‖ₑ ^ 2 ≤ (‖a‖ₑ + ‖b‖ₑ) ^ 2 := by gcongr; exact enorm_add_le a b
    _ ≤ _ := by
      simp only [enorm_eq_nnnorm]
      exact_mod_cast h

/-- The square of the values and of the derivatives of a product. -/
private theorem density_mul_le (T : MetricFrame I X n) {χ w : X → ℝ} {x : X}
    (hχ : IsDiffFunctionAt I χ x) (hw : IsDiffFunctionAt I w x) :
    ‖χ x * w x‖ₑ ^ 2 + ∑ i, ‖T.frameDeriv i (fun y => χ y * w y) x‖ₑ ^ 2 ≤
      2 * (‖χ x‖ₑ ^ 2 + ∑ i, ‖T.frameDeriv i χ x‖ₑ ^ 2) *
        (‖w x‖ₑ ^ 2 + ∑ i, ‖T.frameDeriv i w x‖ₑ ^ 2) := by
  have h (i : Fin n) : ‖T.frameDeriv i (fun y => χ y * w y) x‖ₑ ^ 2 ≤
      2 * (‖χ x‖ₑ ^ 2 * ‖T.frameDeriv i w x‖ₑ ^ 2 + ‖T.frameDeriv i χ x‖ₑ ^ 2 * ‖w x‖ₑ ^ 2) := by
    rw [T.frameDeriv_fun_mul i hχ hw, ← mul_pow, ← mul_pow, ← enorm_mul, ← enorm_mul]
    exact enorm_add_sq_le _ _
  refine (add_le_add (le_refl _) (Finset.sum_le_sum fun i _ => h i)).trans ?_
  rw [enorm_mul, mul_pow, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  generalize ‖χ x‖ₑ ^ 2 = a, ‖w x‖ₑ ^ 2 = b, ∑ i, ‖T.frameDeriv i χ x‖ₑ ^ 2 = c,
    ∑ i, ‖T.frameDeriv i w x‖ₑ ^ 2 = d
  calc a * b + 2 * (a * d + c * b) ≤ a * b + 2 * (a * d + c * b) + (a * b + 2 * (c * d)) :=
        le_self_add
    _ = _ := by ring

/-- A sum of squares is at most the square of the sum. -/
private theorem tsum_sq_le {κ : Type*} (a : κ → ℝ≥0∞) : ∑' k, a k ^ 2 ≤ (∑' k, a k) ^ 2 := by
  rw [sq, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [sq]
  gcongr
  exact ENNReal.le_tsum k

variable [MeasurableSpace X] [BorelSpace X]

/-- Derivatives of smooth functions along the frame are measurable. -/
theorem measurable_frameDeriv (T : MetricFrame I X n) {f : X → ℝ} (hf : IsSmoothFunction I f)
    (i : Fin n) : Measurable (T.frameDeriv i f) := by
  have h : (MetricBundle.trivial T ℝ).deriv i f = T.frameDeriv i f :=
    funext (MetricBundle.deriv_trivial i f)
  rw [← h]
  exact ((MetricBundle.isSmooth_trivial.2 hf).stronglyMeasurable_deriv i).measurable

private theorem measurable_density (T : MetricFrame I X n) {w : X → ℝ}
    (hw : IsSmoothFunction I w) :
    Measurable fun x => ‖w x‖ₑ ^ 2 + ∑ i, ‖T.frameDeriv i w x‖ₑ ^ 2 :=
  (hw.continuous.measurable.enorm.pow_const 2).add
    (Finset.measurable_fun_sum _ fun i _ => (T.measurable_frameDeriv hw i).enorm.pow_const 2)

variable [MeasurableSpace E] [BorelSpace E]

/-- The energy of a function: the integral of the squares of its values and of its derivatives. -/
def energy (T : MetricFrame I X n) (w : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖T.frameDeriv i w x‖ₑ ^ 2) ∂T.volume

/-- The inequality of Sobolev of dimension four, with the constant `C`, for smooth functions with
compact support in `S`. -/
def IsSobolevPiece (T : MetricFrame I X n) (S : Set X) (C : ℝ≥0) : Prop :=
  ∀ w : X → ℝ, IsSmoothFunction I w → HasCompactSupport w → tsupport w ⊆ S →
    ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume ≤ C * T.energy w ^ 2

variable {T : MetricFrame I X n}

namespace IsSobolevPiece

/-- Smaller pieces and larger constants. -/
theorem mono {S S' : Set X} {C D : ℝ≥0} (h : T.IsSobolevPiece S' C) (hS : S ⊆ S') (hC : C ≤ D) :
    T.IsSobolevPiece S D := fun w hw hwc hws =>
  (h w hw hwc (hws.trans hS)).trans (by gcongr)

/-- **Pieces together**: the constant depends only on those of the pieces and on the squares of the
cut-offs. -/
theorem of_cutoffs {κ : Type*} [Countable κ] {χ : κ → X → ℝ} (hχ : ∀ k, IsSmoothFunction I (χ k))
    {S : Set X} {P : κ → Set X} {C K : ℝ≥0} (h1 : ∀ x ∈ S, ∃ k, χ k x = 1)
    (hK : ∀ x, ∑' k, (‖χ k x‖ₑ ^ 2 + ∑ i, ‖T.frameDeriv i (χ k) x‖ₑ ^ 2) ≤ K)
    (hP : ∀ k, S ∩ tsupport (χ k) ⊆ P k) (h : ∀ k, T.IsSobolevPiece (P k) C) :
    T.IsSobolevPiece S (C * (2 * K) ^ 2) := by
  intro w hw hwc hws
  have hm (k : κ) : IsSmoothFunction I fun x => χ k x * w x := ContMDiff.mul (hχ k) hw
  have hE : ∑' k, T.energy (fun x => χ k x * w x) ≤ 2 * K * T.energy w := by
    unfold energy
    rw [← lintegral_tsum fun k => (T.measurable_density (hm k)).aemeasurable,
      ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun x => ?_
    refine (ENNReal.tsum_le_tsum fun k => T.density_mul_le ((hχ k).isDiffFunctionAt x)
      (hw.isDiffFunctionAt x)).trans ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    gcongr
    exact hK x
  calc ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume
      ≤ ∫⁻ x, ∑' k, ‖χ k x * w x‖ₑ ^ 4 ∂T.volume := lintegral_mono fun x => by
        by_cases hx : x ∈ S
        · obtain ⟨k, hk⟩ := h1 x hx
          exact le_of_eq_of_le (by rw [hk, one_mul]) (ENNReal.le_tsum k)
        · simp [image_eq_zero_of_notMem_tsupport fun h' => hx (hws h')]
    _ = ∑' k, ∫⁻ x, ‖χ k x * w x‖ₑ ^ 4 ∂T.volume :=
        lintegral_tsum fun k => ((hm k).continuous.measurable.enorm.pow_const 4).aemeasurable
    _ ≤ ∑' k, C * T.energy (fun x => χ k x * w x) ^ 2 := ENNReal.tsum_le_tsum fun k =>
        h k _ (hm k) hwc.mul_left fun x hx => hP k
          ⟨hws (tsupport_mul_subset_right hx), tsupport_mul_subset_left hx⟩
    _ ≤ C * (2 * K * T.energy w) ^ 2 := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact (tsum_sq_le _).trans (by gcongr)
    _ = _ := by
        push_cast
        ring

/-- **Finitely many pieces together.** -/
theorem exists_of_cutoffs {κ : Type*} [Finite κ] {χ : κ → X → ℝ}
    (hχ : ∀ k, T.IsBoundedCutoff (χ k)) {S : Set X} (h1 : ∀ x ∈ S, ∃ k, χ k x = 1)
    (h : ∀ k, ∃ C : ℝ≥0, T.IsSobolevPiece (tsupport (χ k)) C) :
    ∃ C : ℝ≥0, T.IsSobolevPiece S C := by
  have := Fintype.ofFinite κ
  choose C hC using h
  choose B hB using fun k => (hχ k).exists_bound
  have hle {a b : ℝ} (h : |a| ≤ b) : ‖a‖ₑ ^ 2 ≤ (b.toNNReal ^ 2 : ℝ≥0) := by
    rw [ENNReal.coe_pow]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h
  refine ⟨_, of_cutoffs (C := ∑ k, C k)
    (K := ∑ k, ((B k).toNNReal ^ 2 + n * (B k).toNNReal ^ 2)) (fun k => (hχ k).contMDiff) h1
    (fun x => ?_) (fun k => inter_subset_right) fun k => (hC k).mono subset_rfl
      (Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ k))⟩
  rw [tsum_fintype, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.coe_add]
  exact add_le_add (hle (hB k x).1) ((Finset.sum_le_sum fun i _ => hle ((hB k x).2 i)).trans
    (le_of_eq (by simp)))

end IsSobolevPiece

variable [I.Boundaryless] [T2Space X]

/-- Compact sets in the image of a uniformised set are pieces. -/
private theorem exists_isSobolevPiece_of_subset_image (T : MetricFrame I X 4)
    {W : Set (Cover I X)} {s : Finset (Move I X)} (hW : IsUniformized W s) {K : Set X}
    (hK : IsCompact K) (hKW : K ⊆ proj '' W) : ∃ C : ℝ≥0, T.IsSobolevPiece K C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, fun w _ _ hs => ?_⟩
    have h : w = 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 hs)
    simp [h]
  obtain ⟨C, hC⟩ := T.cover.exists_isSobolevPiece_of_isCompact (hW.isCompact_inter_preimage hK hKW)
  have hs : (1 : ℝ≥0∞) ≤ s.card := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨u, hu, -⟩ := hKW hx
    obtain ⟨m, hm, -⟩ := hW.surjOn hu ⟨hu, rfl⟩
    exact_mod_cast Finset.card_pos.2 ⟨m, hm⟩
  have hint {g : X → ℝ≥0∞} (hg : Measurable g) (h0 : ∀ x ∉ proj '' W, g x = 0) :
      ∫⁻ y, W.indicator (g ∘ proj) y ∂T.cover.volume = s.card * ∫⁻ x, g x ∂T.volume := by
    rw [lintegral_indicator hW.isOpen.measurableSet]
    refine (lintegral_map hg continuous_proj.measurable).symm.trans ?_
    rw [T.map_restrict_of_isUniformized hW, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_indicator (isOpenMap_proj W hW.isOpen).measurableSet,
      indicator_eq_self.2 fun x hx => by_contra fun h => hx (h0 x h)]
  refine ⟨C * s.card ^ 2, fun w hw hc hs' => ?_⟩
  have hw' := MetricBundle.isSmooth_trivial (T := T) |>.2 hw
  have h0 {x : X} (hx : x ∉ proj '' W) : x ∉ tsupport w := fun h => hx (hKW (hs' h))
  set u := W.indicator (w ∘ (proj : Cover I X → X))
  have hu : ContMDiff I 𝓘(ℝ) ∞ u := InstantonKnot.MetricBundle.isSmooth_trivial.1
    (hw'.indicator_comp_proj hc hW (hs'.trans hKW))
  have h1 := hC u hu (hW.hasCompactSupport_indicator_comp_proj hc (hs'.trans hKW))
    ((hW.tsupport_indicator_comp_proj_subset hc (hs'.trans hKW)).trans
      (inter_subset_inter_right _ (preimage_mono hs')))
  have h2 : ∫⁻ y, ‖u y‖ₑ ^ 4 ∂T.cover.volume = s.card * ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume := by
    rw [← hint (hw.continuous.measurable.enorm.pow_const 4) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (h0 hx)]]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ W <;> simp [u, hy]
  have h3 (i : Fin 4) (y : Cover I X) : Manifold.frameDeriv T.cover.frame i u y =
      W.indicator (T.frameDeriv i w ∘ proj) y := by
    have h4 := congrFun (hw'.deriv_indicator_comp_proj hc hW (hs'.trans hKW) i) y
    rw [show (MetricBundle.trivial T ℝ).deriv i w = T.frameDeriv i w from
      funext (MetricBundle.deriv_trivial i w)] at h4
    rw [← h4]
    exact (InstantonKnot.MetricBundle.deriv_trivial i u y).symm
  have h5 : PropertyP.frameEnergy T.cover.frame u = s.card * T.energy w := by
    rw [energy, ← hint (T.measurable_density hw) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (h0 hx),
        T.frameDeriv_eq_zero_of_notMem_tsupport _ (h0 hx)]]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ W <;> simp [u, h3, hy]
  calc ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume ≤ s.card * ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume :=
        le_mul_of_one_le_left zero_le hs
    _ ≤ C * (s.card * T.energy w) ^ 2 := by
        rw [← h2, ← h5]
        exact h1
    _ = _ := by
        push_cast
        ring

/-- **The inequality of Sobolev on compact sets.** -/
theorem exists_isSobolevPiece_of_isCompact (T : MetricFrame I X 4) {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ≥0, T.IsSobolevPiece K C := by
  have := locallyCompactSpace_quotient I X
  choose W s hxW hW using fun x : X => exists_isUniformized (lift x : Cover I X)
  have hU (x : X) : proj '' W x ∈ 𝓝 x := by
    have h := isOpenMap_proj.image_mem_nhds ((hW x).isOpen.mem_nhds (hxW x))
    rwa [proj_lift] at h
  choose L hL hLU hLc using fun x : X => local_compact_nhds (hU x)
  choose L' hL' hLL hLc' using fun x : X => local_compact_nhds (interior_mem_nhds.2 (hL x))
  choose f hf hf1 hf0 _ using fun x : X =>
    exists_isSmoothFunction_one_nhds I (hLc' x).isClosed (hLL x)
  have hfs (x : X) : tsupport (f x) ⊆ L x :=
    closure_minimal (fun y hy => by_contra fun h => hy (hf0 x y h)) (hLc x).isClosed
  have hfc (x : X) : HasCompactSupport (f x) := (hLc x).of_isClosed_subset (isClosed_tsupport _)
    (hfs x)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover L' fun x _ => hL' x
  refine IsSobolevPiece.exists_of_cutoffs (χ := fun x : t => f x)
    (fun x => MetricBundle.isBoundedCutoff_of_hasCompactSupport T (hf x) (hfc x)) (fun x hx => ?_)
    fun x => T.exists_isSobolevPiece_of_subset_image (hW x) (hfc x) ((hfs x).trans (hLU x))
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  exact ⟨⟨y, hy⟩, (hf1 y).self_of_nhdsSet x hxy⟩

/-- **Pieces are carried along identifications.** -/
theorem IsIdentification.isSobolevPiece {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] [MeasurableSpace X'] [BorelSpace X'] {T' : MetricFrame I' X' n}
    {j : OpenPartialHomeomorph X' X} (h : T'.IsIdentification T j) {S : Set X} {C : ℝ≥0}
    (hS : T.IsSobolevPiece S C) : T'.IsSobolevPiece (j.source ∩ j ⁻¹' S) C := by
  intro v hv hvc hvs
  have hsub : tsupport v ⊆ j.source := fun x hx => (hvs hx).1
  set u := j.target.indicator (v ∘ j.symm)
  have hK : IsCompact (j '' tsupport v) := hvc.image_of_continuousOn (j.continuousOn.mono hsub)
  have h0 : ∀ y ∉ j '' tsupport v, u y = 0 := fun y hy => by
    by_cases hyt : y ∈ j.target
    · exact (indicator_of_mem hyt _).trans (image_eq_zero_of_notMem_tsupport (f := v)
        fun h => hy ⟨_, h, j.right_inv hyt⟩)
    · exact indicator_of_notMem hyt _
  have huj : ∀ x ∈ j.source, u (j x) = v x := fun x hx =>
    (indicator_of_mem (j.map_source hx) _).trans (congrArg v (j.left_inv hx))
  have hts : tsupport u ⊆ j '' tsupport v :=
    closure_minimal (fun y hy => by_contra fun h => hy (h0 y h)) hK.isClosed
  have hu : IsSmoothFunction I u := by
    refine MetricBundle.isSmooth_trivial.1 (MetricBundle.isSmooth_iff (T := T).2 fun y => ?_)
    by_cases hy : y ∈ j.target
    · refine ((h.symm.trivial.isSmoothAt_comp_iff (f := v) hy).2
        (MetricBundle.isSmoothAt_trivial.2 (hv.isSmoothFunctionAt _))).congr_of_eventuallyEq ?_
      filter_upwards [j.open_target.mem_nhds hy] with z hz using indicator_of_mem hz _
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h' => hy ?_)
      obtain ⟨x, hx, rfl⟩ := hts h'
      exact j.map_source (hsub hx)
  have hd' (i : Fin n) : ∀ x ∈ j.source, T.frameDeriv i u (j x) = T'.frameDeriv i v x :=
    fun x hx => by
      rw [← h.frameDeriv_comp hx i (hu.isDiffFunctionAt _)]
      refine T'.frameDeriv_congr i ?_
      filter_upwards [j.open_source.mem_nhds hx] with z hz using huj z hz
  -- integrals of functions which vanish off the source and off the target
  have hint {f : X' → ℝ≥0∞} {g : X → ℝ≥0∞} (hg : Measurable g) (hf : ∀ x ∉ j.source, f x = 0)
      (hg0 : ∀ y ∉ j.target, g y = 0) (hfg : ∀ x ∈ j.source, g (j x) = f x) :
      ∫⁻ x, f x ∂T'.volume = ∫⁻ y, g y ∂T.volume := by
    have hf' : j.source.indicator f = f :=
      indicator_eq_self.2 fun x hx => by_contra fun h => hx (hf x h)
    have hg' : j.target.indicator g = g :=
      indicator_eq_self.2 fun x hx => by_contra fun h => hx (hg0 x h)
    rw [← hf', ← hg', lintegral_indicator j.open_source.measurableSet,
      lintegral_indicator j.open_target.measurableSet, ← h.lintegral_comp hg.aemeasurable]
    exact (setLIntegral_congr_fun j.open_source.measurableSet fun x hx => hfg x hx).symm
  have hv0 : ∀ x ∉ j.source, x ∉ tsupport v := fun x hx h => hx (hsub h)
  have hu0 : ∀ y ∉ j.target, y ∉ tsupport u := fun y hy h => hy <| by
    obtain ⟨x, hx, rfl⟩ := hts h
    exact j.map_source (hsub hx)
  have h4 : ∫⁻ x, ‖v x‖ₑ ^ 4 ∂T'.volume = ∫⁻ y, ‖u y‖ₑ ^ 4 ∂T.volume :=
    hint (hu.continuous.measurable.enorm.pow_const 4)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (hv0 x hx)])
      (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (hu0 y hy)])
      fun x hx => by rw [huj x hx]
  have h2 : T'.energy v = T.energy u := by
    refine hint (T.measurable_density hu) (fun x hx => ?_) (fun y hy => ?_) fun x hx => ?_
    · simp [image_eq_zero_of_notMem_tsupport (hv0 x hx),
        T'.frameDeriv_eq_zero_of_notMem_tsupport _ (hv0 x hx)]
    · simp [image_eq_zero_of_notMem_tsupport (hu0 y hy),
        T.frameDeriv_eq_zero_of_notMem_tsupport _ (hu0 y hy)]
    · rw [huj x hx]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hd' i x hx]
  rw [h4, h2]
  exact hS u hu (HasCompactSupport.intro hK h0) (hts.trans (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hvs hx).2))

end FurtherProofs.Orbifold.MetricFrame
