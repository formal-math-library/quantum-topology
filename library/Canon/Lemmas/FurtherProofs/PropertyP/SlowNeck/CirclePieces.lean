/-
Lower bounds for flat connections on slabs which are swept out by circles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleBound
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndSection
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.LocalTurn
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.FlatPieces

/-!
# Lower bounds on slabs which are swept out by circles

Let the circles of a motion of an open set end in an odd element of the group, in a frame which
differs from the given one by rotations.  Then the lower bound for the connection zero with a weight
is one for all connections which are flat on the set.

## Main results

* `FurtherProofs.PropertyP.IsCircleMotion.eLpNorm_le`: the bound for flat connections.
* `FurtherProofs.PropertyP.hasFlatBound_of_disjoint`: bounds on several disjoint open sets.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {hf : IsLocalFrameOn I E ∞ f univ} {O : Set M}

/-- Bounds in `L²` as bounds for integrals. -/
theorem eLpNorm_two_le_iff {X V W : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedAddCommGroup W] {μ : Measure X} {u : X → V} {v : X → W} (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) {C : ℝ≥0} : eLpNorm u 2 μ ≤ C * eLpNorm v 2 μ ↔
      ∫ x, ‖u x‖ ^ 2 ∂μ ≤ C ^ 2 * ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    hv.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff
    (by positivity), Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (integral_nonneg fun x => by positivity)]

omit [T2Space M] in
/-- Frames which differ by rotations on an open set have the same volume there. -/
theorem restrict_frameVolume_eq (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (hO : MeasurableSet O)
    (hR : ∀ x ∈ O, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    (frameVolume f).restrict O = (frameVolume e).restrict O := by
  rw [frameVolume_eq_withDensity_frameRatio he hf, restrict_withDensity hO]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [ae_restrict_mem hO] with x hx
  rw [frameRatio, (Matrix.mem_specialOrthogonalGroup_iff.1 (hR x hx)).2]
  simp

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {τ : M → ℝ}
  {δ : ℝ} {w : M → FormSpace} {A : Fin 4 → M → ℍ[ℝ]} {x : M}

omit [T2Space M] [SigmaCompactSpace M] in
/-- The operator with the weight is square integrable on smooth forms of compact support. -/
theorem memLp_deformationAt_add (he : IsLocalFrameOn I E ∞ e univ) (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (δ : ℝ) (hA : ∀ i, Continuous (A i)) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwc : HasCompactSupport w) : MemLp (fun x => deformationAt he A w x +
      δ • symbolAt e deformationSymbol τ x (w x)) 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hσ : Continuous (symbolAt e deformationSymbol τ) :=
    continuous_finsetSum _ fun i _ =>
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hτ).continuous.smul
        continuous_const
  exact ((continuous_deformationAt hA hw).1.add
    ((hσ.clm_apply hw.continuous).const_smul δ)).memLp_of_hasCompactSupport
      (hwc.mono' fun x hx => by_contra fun hx' => hx (by
        simp [deformationAt_eq_zero he hx', image_eq_zero_of_notMem_tsupport hx']))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] in
/-- The symbol of a function in the second frame. -/
theorem symbolAt_turned (f : Fin 4 → (x : M) → TangentSpace I x)
    (hR : frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (τ : M → ℝ)
    (a : FormSpace) :
    symbolAt f deformationSymbol τ x (formTurn (frameMatrix he f x) a) =
      formTurn (valueTurn (frameMatrix he f x)) (symbolAt e deformationSymbol τ x a) := by
  simp only [symbolAt, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, map_sum, map_smul,
    formTurn_deformationSymbol hR, frameDeriv_eq_sum_frameMatrix_smul he f _ τ,
    Finset.sum_smul, Finset.smul_sum, smul_smul, smul_eq_mul, mul_comm (frameDeriv e _ τ x)]
  exact Finset.sum_comm

omit [T2Space M] in
/-- A form with support in the set in the second frame. -/
theorem eLpNorm_turned (hO : IsOpen O)
    (hR : ∀ x ∈ O, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hwO : tsupport w ⊆ O) :
    eLpNorm (fun x => formTurn (frameMatrix he f x) (w x)) 2 (frameVolume f) =
        eLpNorm w 2 (frameVolume e) ∧
      eLpNorm (fun x => deformationAt hf (formIn he f A)
        (fun y => formTurn (frameMatrix he f y) (w y)) x + δ • symbolAt f deformationSymbol τ x
          (formTurn (frameMatrix he f x) (w x))) 2 (frameVolume f) =
        eLpNorm (fun x => deformationAt he A w x + δ • symbolAt e deformationSymbol τ x (w x)) 2
          (frameVolume e) := by
  have hv : tsupport (fun x => formTurn (frameMatrix he f x) (w x)) ⊆ tsupport w :=
    closure_mono fun x hx hx' => hx (by simp [hx'])
  have key : ∀ {u v : M → FormSpace}, (∀ x ∉ O, u x = 0) → (∀ x ∉ O, v x = 0) →
      (∀ x ∈ O, ‖u x‖ = ‖v x‖) → eLpNorm u 2 (frameVolume f) = eLpNorm v 2 (frameVolume e) :=
    fun hu hv h => by
      rw [← eLpNorm_restrict_eq_of_support_subset (s := O) fun x hx =>
          by_contra fun h => hx (hu x h),
        ← eLpNorm_restrict_eq_of_support_subset (s := O) fun x hx =>
          by_contra fun h => hx (hv x h), restrict_frameVolume_eq he hf hO.measurableSet hR]
      refine eLpNorm_congr_norm_ae ?_
      filter_upwards [ae_restrict_mem hO.measurableSet] with x hx using h x hx
  have h0 : ∀ {u : M → FormSpace} {x}, tsupport u ⊆ O → x ∉ O → u x = 0 := fun hu hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hu h)
  refine ⟨key (fun x => h0 (hv.trans hwO)) (fun x => h0 hwO) fun x hx =>
    norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (hR x hx)).1 _,
    key (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_⟩
  · rw [deformationAt_eq_zero hf fun h => hx (hwO (hv h)), h0 hwO hx]
    simp
  · rw [deformationAt_eq_zero he fun h => hx (hwO h), h0 hwO hx]
    simp
  · rw [deformationAt_formIn_of_mem hO hR hx (hw x), symbolAt_turned f (hR x hx), ← map_smul,
      ← map_add, norm_formTurn_valueTurn (hR x hx)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] in
/-- Twisted smooth forms in the second frame. -/
theorem isCarried_turned (ht : IsTwist e q) (ht' : IsTwist f q) (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwc : HasCompactSupport w) (hwG : IsCarried (twistForm q) imaginaryForms w) :
    ContMDiff I 𝓘(ℝ, FormSpace) ∞ (fun x => formTurn (frameMatrix he f x) (w x)) ∧
      HasCompactSupport (fun x => formTurn (frameMatrix he f x) (w x)) ∧
      IsCarried (twistForm q) imaginaryForms fun x => formTurn (frameMatrix he f x) (w x) :=
  ⟨fun x => contMDiffAt_turned (fun i k => contMDiff_frameMatrix he hf i k x) (hw x),
    hwc.mono fun x hx hx' => hx (by simp [hx']),
    fun x => TorusEnd.formTurn_mem_imaginaryForms _ (hwG.mem x), fun g x => by
      rw [ht.frameMatrix_smul ht' he, hwG.smul, TorusEnd.formTurn_twistForm]⟩

variable {p : Fin 4} {ℓ : ℝ} {g : G} {Θ : ℝ → M → M}

/-- **The bound for flat connections** on an open set with circles which end in an odd element, in a
frame which differs by rotations there. -/
theorem IsCircleMotion.eLpNorm_le (h : IsCircleMotion I f O p ℓ g Θ)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hp : IsParallelField hf p) (hO : IsOpen O) (hOc : IsPreconnected O)
    (hOG : ∀ k : G, ∀ x ∈ O, k • x ∈ O)
    (hR : ∀ x ∈ O, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {g' : G}
    (hg : q g' * q g = -(q g * q g')) (hgG : ∀ k, ∃ ε : ℝ, q k * q g = ε • (q g * q k))
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτ1 : ∀ x ∈ O, ∀ v, ‖symbolAt e deformationSymbol τ x v‖ ≤ ‖v‖) (hδ : 0 ≤ δ)
    (hℓ : |ℓ| * δ ≤ 1) {C : ℝ≥0}
    (h0 : ∀ v : M → FormSpace, ContMDiff I 𝓘(ℝ, FormSpace) ∞ v → HasCompactSupport v →
      IsCarried (twistForm q) imaginaryForms v → eLpNorm v 2 (frameVolume e) ≤
        C * eLpNorm (fun x => deformationAt he 0 v x + δ • symbolAt e deformationSymbol τ x (v x)) 2
          (frameVolume e))
    {B : Fin 4 → M → ℍ[ℝ]} (hB : IsConnection I q B)
    (hF : ∀ x ∈ O, ∀ i j, curvature he B i j x = 0) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwc : HasCompactSupport w) (hwO : tsupport w ⊆ O)
    (hwG : IsCarried (twistForm q) imaginaryForms w) :
    eLpNorm w 2 (frameVolume e) ≤ (max C ‖ℓ‖₊ : ℝ≥0) * eLpNorm (fun x => deformationAt he B w x +
      δ • symbolAt e deformationSymbol τ x (w x)) 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨hv, hvc, hvG⟩ := isCarried_turned ht ht' he hf hw hwc hwG
  obtain ⟨h1, h2⟩ := eLpNorm_turned (A := B) (τ := τ) (δ := δ) (hf := hf) hO hR hw hwO
  set v := fun x => formTurn (frameMatrix he f x) (w x)
  have hR' : ∀ x ∈ O, frameMatrix hf e x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun x hx => by
    obtain ⟨h4, h5⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 (hR x hx)
    have h6 : frameMatrix hf e x = star (frameMatrix he f x) := by
      rw [← one_mul (frameMatrix hf e x), ← (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 h4,
        mul_assoc, frameMatrix_mul_symm he hf, mul_one]
      rfl
    rw [h6]
    refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨Unitary.star_mem h4, ?_⟩
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, h5, star_one]
  have hd : ∀ i, Continuous (frameDeriv f i τ) := fun i =>
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (hf.contMDiffOn i)) hτ).continuous
  have hσ : Continuous (symbolAt f deformationSymbol τ) :=
    continuous_finsetSum _ fun i _ => (hd i).smul continuous_const
  have hW : Continuous fun x => δ • symbolAt f deformationSymbol τ x :=
    (continuous_const (y := δ)).fun_smul hσ
  have h3 := h.integral_norm_sq_le hf ht' hp hO hOc hOG hg hgG (hB.formIn ht ht' he hf)
    (fun x hx i j => ?_) hW (fun x T a => ?_) hδ (fun x hx => ?_) hℓ (C := C ^ 2)
    (fun u hu huc huO huG => ?_) hv hvc (fun x hx => ?_) hvG
  · have h4 : max ((C : ℝ) ^ 2) (ℓ ^ 2) = ((max C ‖ℓ‖₊ : ℝ≥0) : ℝ) ^ 2 := by
      rw [NNReal.coe_max, coe_nnnorm, Real.norm_eq_abs, ← sq_abs ℓ]
      rcases le_total (C : ℝ) |ℓ| with h4 | h4
      · rw [max_eq_right h4, max_eq_right (pow_le_pow_left₀ C.coe_nonneg h4 2)]
      · rw [max_eq_left h4, max_eq_left (pow_le_pow_left₀ (abs_nonneg ℓ) h4 2)]
    rw [h4] at h3
    rw [← h1, ← h2]
    exact (eLpNorm_two_le_iff (hv.continuous.memLp_of_hasCompactSupport hvc)
      (memLp_deformationAt_add hf hτ δ
        (fun i => ((hB.formIn ht ht' he hf) i).1.continuous) hv hvc)).2 h3
  · rw [curvature_formIn fun i => (hB i).1.mdifferentiableAt (by simp)]
    simp [rotated, hF x hx]
  · simp only [symbolAt, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
      deformationSymbol_mapForm, map_sum, map_smul]
  · refine ContinuousLinearMap.opNorm_le_bound _ hδ fun a => ?_
    have h4 : a = formTurn (frameMatrix he f x) (formTurn (frameMatrix hf e x) a) := by
      ext i : 1
      exact (congrFun (congrFun (formIn_formIn he hf fun k _ => a k) i) x).symm
    rw [_root_.smul_apply, norm_smul, Real.norm_of_nonneg hδ]
    refine mul_le_mul_of_nonneg_left ?_ hδ
    conv_lhs => rw [h4]
    rw [symbolAt_turned f (hR x hx), norm_formTurn_valueTurn (hR x hx)]
    exact (hτ1 x hx _).trans_eq
      (norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (hR' x hx)).1 a)
  · obtain ⟨hu', huc', huG'⟩ := isCarried_turned ht' ht hf he hu huc huG
    obtain ⟨h4, h5⟩ := eLpNorm_turned (A := 0) (τ := τ) (δ := δ) (he := hf) (hf := he) hO hR' hu huO
    have h6 := h0 _ hu' huc' huG'
    have h7 : formIn hf e (0 : Fin 4 → M → ℍ[ℝ]) = 0 := by
      funext i y
      simp [formIn]
    rw [h7] at h5
    rw [h4, h5] at h6
    exact (eLpNorm_two_le_iff (hu.continuous.memLp_of_hasCompactSupport huc)
      (memLp_deformationAt_add hf hτ δ (fun i => continuous_const) hu huc)).1 h6
  · have h4 : Function.support v ⊆ Function.support w := fun y hy hy' => hy (by simp [v, hy'])
    exact hwO (closure_mono h4 hx)

omit [T2Space M] [SigmaCompactSpace M] in
/-- **A bound for forms with support in one of several disjoint open sets** is one for the forms
with support in their union. -/
theorem hasFlatBound_of_disjoint {κ : Type*} [Fintype κ] {C : ℝ≥0} {K : Set M} {U : κ → Set M}
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hK : IsCompact K) (hU : ∀ k, IsOpen (U k))
    (hUG : ∀ k (g : G), ∀ x ∈ U k, g • x ∈ U k) (hd : Pairwise fun k l => Disjoint (U k) (U l))
    (hKU : K ⊆ ⋃ k, U k)
    (h : ∀ k (B : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace), IsConnection I q B →
      (∀ᶠ x in 𝓝ˢ K, ∀ i j, curvature he B i j x = 0) → ContMDiff I 𝓘(ℝ, FormSpace) ∞ w →
      tsupport w ⊆ K ∩ U k → IsCarried (twistForm q) imaginaryForms w →
      eLpNorm w 2 (frameVolume e) ≤ C * eLpNorm (fun x => deformationAt he B w x +
        δ • symbolAt e deformationSymbol τ x (w x)) 2 (frameVolume e)) :
    HasFlatBound he q τ δ C K := fun B w hB hF hw hwK hwG => by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hwK
  set v : κ → M → FormSpace := fun k => (U k).indicator w
  set T : (M → FormSpace) → M → FormSpace := fun u x =>
    deformationAt he B u x + δ • symbolAt e deformationSymbol τ x (u x)
  have h1 : ∀ {k x}, x ∈ U k → v k =ᶠ[𝓝 x] w := fun {k x} hx => by
    filter_upwards [(hU k).mem_nhds hx] with y hy using indicator_of_mem hy w
  have h2 : ∀ {k x}, x ∉ U k → v k =ᶠ[𝓝 x] 0 := fun {k x} hx => by
    by_cases hxU : x ∈ ⋃ l, U l
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hxU
      have hkl : k ≠ l := fun h => hx (h ▸ hl)
      filter_upwards [(hU l).mem_nhds hl] with y hy
      exact indicator_of_notMem (fun h => disjoint_left.1 (hd hkl) h hy) w
    · have h3 := notMem_tsupport_iff_eventuallyEq.1 fun h => hxU (hKU (hwK h))
      filter_upwards [h3] with y hy
      show (U k).indicator w y = 0
      rw [indicator_apply, hy, Pi.zero_apply, ite_self]
  have hT : ∀ {u u' : M → FormSpace} {x}, u =ᶠ[𝓝 x] u' → T u x = T u' x := fun h => by
    simp only [T, deformationAt, frameDeriv, h.mfderiv_eq, h.self_of_nhds]
    rfl
  have hT0 : ∀ {u : M → FormSpace} {x}, u =ᶠ[𝓝 x] 0 → T u x = 0 := fun {u x} h => by
    have h3 := notMem_tsupport_iff_eventuallyEq.2 h
    simp [T, deformationAt_eq_zero he h3, image_eq_zero_of_notMem_tsupport h3]
  have hTv : ∀ k, T (v k) = (U k).indicator (T w) := fun k => funext fun x => by
    by_cases hx : x ∈ U k
    · rw [indicator_of_mem hx, hT (h1 hx)]
    · rw [indicator_of_notMem hx, hT0 (h2 hx)]
  have hv : ∀ k, ContMDiff I 𝓘(ℝ, FormSpace) ∞ (v k) := fun k x => by
    by_cases hx : x ∈ U k
    · exact (hw x).congr_of_eventuallyEq (h1 hx)
    · exact contMDiffAt_const.congr_of_eventuallyEq (h2 hx)
  have hvK : ∀ k, tsupport (v k) ⊆ K ∩ U k := fun k x hx => by
    have h3 : Function.support (v k) ⊆ Function.support w := fun y hy hy' => hy (by
      show (U k).indicator w y = 0
      rw [indicator_apply, hy', ite_self])
    refine ⟨hwK (closure_mono h3 hx), by_contra fun hxU => ?_⟩
    exact notMem_tsupport_iff_eventuallyEq.2 (h2 hxU) hx
  have hvc : ∀ k, HasCompactSupport (v k) := fun k =>
    hK.of_isClosed_subset (isClosed_tsupport _) ((hvK k).trans inter_subset_left)
  have hvG : ∀ k, IsCarried (twistForm q) imaginaryForms (v k) := fun k => by
    have h3 : ∀ (g : G) x, g • x ∈ U k ↔ x ∈ U k := fun g x =>
      ⟨fun hx => by simpa using hUG k g⁻¹ _ hx, hUG k g x⟩
    refine ⟨fun x => ?_, fun g x => ?_⟩
    · by_cases hx : x ∈ U k
      · show (U k).indicator w x ∈ _
        rw [indicator_of_mem hx]
        exact hwG.mem x
      · show (U k).indicator w x ∈ _
        rw [indicator_of_notMem hx]
        exact zero_mem _
    · by_cases hx : x ∈ U k
      · exact (indicator_of_mem ((h3 g x).2 hx) w).trans
          ((hwG.smul g x).trans (congrArg _ (indicator_of_mem hx w).symm))
      · exact (indicator_of_notMem (fun h => hx ((h3 g x).1 h)) w).trans
          ((map_zero _).symm.trans (congrArg _ (indicator_of_notMem hx w).symm))
  have hsum : ∀ {u : M → FormSpace}, (∀ x ∉ K, u x = 0) → ∀ x,
      ‖u x‖ ^ 2 = ∑ k, ‖(U k).indicator u x‖ ^ 2 := fun {u} hu x => by
    by_cases hx : x ∈ K
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hKU hx)
      rw [Finset.sum_eq_single k (fun l _ hl => ?_) (by simp), indicator_of_mem hk]
      rw [indicator_of_notMem fun h => disjoint_left.1 (hd hl) h hk]
      simp
    · simp [indicator_apply, hu x hx]
  have hTm : ∀ {u : M → FormSpace}, ContMDiff I 𝓘(ℝ, FormSpace) ∞ u → HasCompactSupport u →
      MemLp (T u) 2 (frameVolume e) := fun hu huc =>
    memLp_deformationAt_add he hτ δ (fun i => (hB i).1.continuous) hu huc
  have hwm : ∀ {u : M → FormSpace}, ContMDiff I 𝓘(ℝ, FormSpace) ∞ u → HasCompactSupport u →
      MemLp u 2 (frameVolume e) := fun hu huc => hu.continuous.memLp_of_hasCompactSupport huc
  refine (eLpNorm_two_le_iff (hwm hw hwc) (hTm hw hwc)).2 ?_
  have h3 := fun k => (eLpNorm_two_le_iff (hwm (hv k) (hvc k)) (hTm (hv k) (hvc k))).1
    (h k B (v k) hB hF (hv k) (hvK k) (hvG k))
  have hint : ∀ {u : M → FormSpace}, MemLp u 2 (frameVolume e) →
      Integrable (fun x => ‖u x‖ ^ 2) (frameVolume e) := fun hu =>
    (memLp_two_iff_integrable_sq_norm hu.1).1 hu
  have hTwK : ∀ x ∉ K, T w x = 0 := fun x hx =>
    hT0 (notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hwK h))
  calc ∫ x, ‖w x‖ ^ 2 ∂frameVolume e = ∑ k, ∫ x, ‖v k x‖ ^ 2 ∂frameVolume e := by
        rw [← integral_finsetSum _ fun k _ => hint (hwm (hv k) (hvc k))]
        exact integral_congr_ae (ae_of_all _ (hsum fun x hx =>
          image_eq_zero_of_notMem_tsupport fun h => hx (hwK h)))
    _ ≤ ∑ k, C ^ 2 * ∫ x, ‖T (v k) x‖ ^ 2 ∂frameVolume e := Finset.sum_le_sum fun k _ => h3 k
    _ = C ^ 2 * ∫ x, ‖T w x‖ ^ 2 ∂frameVolume e := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ => hint (hTm (hv k) (hvc k))]
        refine congrArg _ (integral_congr_ae (ae_of_all _ fun x => ?_))
        simp only [hTv]
        exact (hsum hTwK x).symm

end FurtherProofs.PropertyP
