/-
Exponentially small forms on the ends of bifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.WeightedPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PairPath
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Readings

/-!
# Exponentially small forms on ends

A form on a bifold with cylindrical ends is exponentially small on an end, with all derivatives in
the charts of the slice, if and only if the covariant derivatives of its function on the orbifold
are bounded by multiples of an exponential of the time.

## Main results

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isExpSmall_iff`: sections of a bundle which
  is that of the pairs over the slices.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isExpSmall_oneForm_iff`: one-forms.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Filter InstantonWeb GaugeAnalysis
open FurtherProofs.InstantonKnot (IsWeightedOn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Charts

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ε η : ℝ}

omit [NormedSpace ℝ E] in
/-- A continuous function with exponential bounds at late times has them at all times. -/
private theorem exists_le_mul_exp (hε : ε * ε = 1) {h : ℝ × E → ℝ} {K : Set E} (hK : IsCompact K)
    {r : ℝ} (hh : ContinuousOn h ({t | r ≤ ε * t} ×ˢ K)) {R C : ℝ}
    (hC : ∀ t, R ≤ ε * t → ∀ x ∈ K, h (t, x) ≤ C * Real.exp (-η * |t|)) :
    ∃ C, ∀ t, r ≤ ε * t → ∀ x ∈ K, h (t, x) ≤ C * Real.exp (-η * |t|) := by
  have h1 : IsCompact ({t | ε * t ∈ Icc r R} ×ˢ K) := by
    refine IsCompact.prod ?_ hK
    convert (isCompact_Icc (a := r) (b := R)).image (continuous_const_mul ε) using 1
    refine Subset.antisymm (fun t ht => ⟨ε * t, ht, ?_⟩) ?_
    · show ε * (ε * t) = t
      rw [← mul_assoc, hε, one_mul]
    · rintro _ ⟨s, hs, rfl⟩
      show ε * (ε * s) ∈ Icc r R
      rwa [← mul_assoc, hε, one_mul]
  have h2 : ContinuousOn (fun z : ℝ × E => h z * Real.exp (η * |z.1|))
      ({t | ε * t ∈ Icc r R} ×ˢ K) :=
    (hh.mono (prod_mono (fun t ht => ht.1) subset_rfl)).mul (by fun_prop)
  obtain ⟨D, hD⟩ := h1.exists_bound_of_continuousOn h2
  refine ⟨max C D, fun t ht x hx => ?_⟩
  rcases le_total R (ε * t) with hR | hR
  · exact (hC t hR x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h3 := (le_abs_self _).trans (hD (t, x) ⟨⟨ht, hR⟩, hx⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C D) (Real.exp_pos _).le)
    calc h (t, x) = h (t, x) * Real.exp (η * |t|) * Real.exp (-η * |t|) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- Shifted exponential weights. -/
private theorem exp_abs_add_le (hη : 0 ≤ η) (s t : ℝ) :
    Real.exp (-η * |t + s|) ≤ Real.exp (η * |s|) * Real.exp (-η * |t|) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : |t| ≤ |t + s| + |s| := by simpa using abs_sub (t + s) s
  nlinarith

variable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t ≤ 1, φ t = 0) (h1 : ∀ t ≥ 2, φ t = 1)
include hφ h0 h1

/-- **Exponential bounds at late times** are weighted bounds after a cut-off in time. -/
private theorem isWeightedOn_smul_iff (hε : ε * ε = 1) (hη : 0 ≤ η) {U : Set E} (hU : IsOpen U)
    {f : ℝ × E → F} {ρ r c : ℝ} (hf : ContDiffOn ℝ ∞ f ({t | ρ < ε * t} ×ˢ U)) (hr : ρ < r)
    (hc : ρ ≤ ε * c) : IsWeightedOn (fun t => Real.exp (-η * |t|)) U
        (fun z => φ (ε * z.1) • f (z.1 + c, z.2)) ↔ ∀ K, IsCompact K → K ⊆ U → ∀ k : ℕ, ∃ C, ∀ t,
      r ≤ ε * t → ∀ x ∈ K, ‖iteratedFDeriv ℝ k f (t, x)‖ ≤ C * Real.exp (-η * |t|) := by
  set g : ℝ × E → F := fun z => φ (ε * z.1) • f (z.1 + c, z.2) with hg
  have hO : IsOpen ({t : ℝ | ρ < ε * t} ×ˢ U) :=
    (isOpen_lt continuous_const (continuous_const_mul ε)).prod hU
  have e0 {z : ℝ × E} (hz : ε * z.1 < 1) : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isOpen_lt (continuous_const.mul continuous_fst) continuous_const).mem_nhds hz]
      with y hy
    show φ (ε * y.1) • f (y.1 + c, y.2) = 0
    rw [h0 (ε * y.1) (le_of_lt hy), zero_smul]
  have e1 {z : ℝ × E} (hz : 2 < ε * z.1) : g =ᶠ[𝓝 z] fun y => f (y + (c, 0)) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hz]
      with y hy
    show φ (ε * y.1) • f (y.1 + c, y.2) = _
    rw [h1 (ε * y.1) (le_of_lt hy), one_smul]
    exact congrArg (fun x => f (y.1 + c, x)) (add_zero y.2).symm
  have d1 {t : ℝ} (ht : 2 < ε * t) (x : E) (k : ℕ) :
      iteratedFDeriv ℝ k g (t, x) = iteratedFDeriv ℝ k f (t + c, x) := by
    rw [((e1 (z := (t, x)) ht).iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_comp_add_right]
    exact congrArg (iteratedFDeriv ℝ k f) (Prod.ext rfl (add_zero x))
  have hgs : ContDiffOn ℝ ∞ g (univ ×ˢ U) := fun z hz => by
    rcases lt_or_ge (ε * z.1) 1 with hz1 | hz1
    · exact (contDiffAt_const.congr_of_eventuallyEq (e0 hz1)).contDiffWithinAt
    · refine ContDiffAt.contDiffWithinAt (.smul (by fun_prop) ?_)
      refine ContDiffAt.comp z (g := f) (f := fun z : ℝ × E => (z.1 + c, z.2))
        (hf.contDiffAt (hO.mem_nhds ⟨?_, hz.2⟩)) (by fun_prop)
      show ρ < ε * (z.1 + c)
      linarith [mul_add ε z.1 c]
  have hcont {f : ℝ × E → F} {O : Set (ℝ × E)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (k : ℕ) :
      ContinuousOn (fun z => ‖iteratedFDeriv ℝ k f z‖) O := fun z hz =>
    ((hf.contDiffAt (hO.mem_nhds hz)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).norm.continuousWithinAt
  refine (and_iff_right hgs).trans (forall₃_congr fun K hK hKU => ⟨fun h k => ?_,
    fun h N => ⟨fun k _ => ?_⟩⟩)
  · obtain ⟨C, hC0, hC⟩ := (h k).exists_le fun _ _ => (Real.exp_pos _).le
    refine exists_le_mul_exp hε hK ((hcont hO hf k).mono
      (prod_mono (fun t ht => hr.trans_le ht) hKU)) (R := 3 + ε * c)
        (C := C * Real.exp (η * |(-c)|)) fun t ht x hx => ?_
    have h2 : 2 < ε * (t - c) := by linarith [mul_sub ε t c]
    have h3 := hC k le_rfl (t - c, x) ⟨mem_univ _, hx⟩
    rw [d1 h2, sub_add_cancel] at h3
    rw [mul_assoc]
    exact h3.trans (mul_le_mul_of_nonneg_left (exp_abs_add_le hη (-c) t) hC0)
  · obtain ⟨C, hC⟩ := h k
    have h2 (t : ℝ) (ht : max 3 (r - ε * c) ≤ ε * t) (x : E) (hx : x ∈ K) :
        ‖iteratedFDeriv ℝ k g (t, x)‖ ≤ |C| * Real.exp (η * |c|) * Real.exp (-η * |t|) := by
      obtain ⟨h2, h3⟩ := max_le_iff.1 ht
      rw [d1 (by linarith) x k, mul_assoc]
      refine (hC (t + c) (by linarith [mul_add ε t c]) x hx).trans ?_
      exact mul_le_mul (le_abs_self C) (exp_abs_add_le hη c t) (Real.exp_pos _).le (abs_nonneg C)
    obtain ⟨D, hD⟩ := exists_le_mul_exp (r := 0) hε hK ((hcont (isOpen_univ.prod hU) hgs k).mono
      (prod_mono (subset_univ _) hKU)) h2
    refine ⟨max D 0, fun z hz => ?_⟩
    rcases lt_or_ge (ε * z.1) 0 with hz1 | hz1
    · rw [((e0 (hz1.trans one_pos)).iteratedFDeriv ℝ k).eq_of_nhds]
      have h2 : iteratedFDeriv ℝ k (0 : ℝ × E → F) z = 0 := congrFun iteratedFDeriv_fun_zero z
      rw [h2, norm_zero]
      positivity
    · exact (hD z.1 hz1 z.2 hz.2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end Charts

section Paths

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] {K : Set M}
  {A : BifoldAtlas 3 I M K} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ t ≤ 1, φ t = 0)
  (h1 : ∀ t ≥ 2, φ t = 1)
include hφ h0 h1

/-- **Exponentially small paths of pairs** after a cut-off in time. -/
private theorem isExpSmall_iff_isReadingPath {ε ρ r c : ℝ} (hε : ε * ε = 1) (hr : ρ < r)
    (hc : ρ ≤ ε * c) {u : ℝ → FramePair A}
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2)
      ({t | ρ < ε * t} ×ˢ A.domain i) ∧ ∀ μ, ContDiffOn ℝ ∞
        (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) ({t | ρ < ε * t} ×ˢ A.domain i))
    (hu : ∀ t, φ (ε * t) • u (t + c) ∈ pairForms P) : IsExpSmall {t | r ≤ ε * t} u ↔
      ∃ η > 0, IsReadingPath (quaternionBundle g ho hA hB).imaginaryPairs.readings
        (fun t => Real.exp (-η * |t|)) fun t => pairEquiv g ho hA hB ⟨_, hu t⟩ := by
  refine exists_congr fun η => and_congr_right fun hη => ?_
  rw [isReadingPath_pairEquiv_iff g ho hA hB (w := fun t => Real.exp (-η * |t|))
    (u := fun t => ⟨_, hu t⟩) fun t => (Real.exp_pos _).le]
  refine forall_congr' fun i => ?_
  have h2 := isWeightedOn_smul_iff hφ h0 h1 hε hη.le (A.isOpen_domain i) (hs i).1 hr hc
  have h3 (μ : Fin 3) :=
    isWeightedOn_smul_iff hφ h0 h1 hε hη.le (A.isOpen_domain i) ((hs i).2 μ) hr hc
  have h4 (C : Set (Coord 3)) (k : ℕ) := InstantonKnot.Official.exists_bound_iff (u := u)
    (S := {t | r ≤ ε * t}) (e := fun t => Real.exp (-η * |t|)) (fun t => (Real.exp_pos _).le)
    (i := i) (C := C) (k := k)
  refine Iff.trans ?_ (and_congr h2 (forall_congr' h3)).symm
  exact ⟨fun h => ⟨fun C hC hCi k => ((h4 C k).1 (h C hC hCi k)).1, fun μ C hC hCi k =>
    ((h4 C k).1 (h C hC hCi k)).2 μ⟩, fun h C hC hCi k => (h4 C k).2 ⟨h.1 C hC hCi k, fun μ =>
      h.2 μ C hC hCi k⟩⟩

end Paths

section Pull

open MetricFrame.End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X (n + 1)} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {e : T.End J} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Type*} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] {F : MetricBundle T V} {F₁ : MetricBundle e.frame S} {ρ : V ≃ₗᵢ[ℝ] S}
  [I.Boundaryless] [J.Boundaryless] [FiniteDimensional ℝ V] [FiniteDimensional ℝ S]
  (h : e.IsSliceBundle F F₁ ρ) {u : X → V} (hu : F.IsSmooth u) {δ : ℝ} (hδ : 0 < δ)
  (h0 : ∀ p ∈ e.map.source, e.sign * p.1 ≤ δ → u (e.map p) = 0)
include h hu hδ h0

/-- The sizes of a section on an end and over the cylinder. -/
private theorem orderSize_pull (m : ℕ) {p : ℝ × e.Slice} (hp : p ∈ e.map.source) :
    F₁.cylinder.orderSize m (fun p => ρ (e.pull u p)) p = F.orderSize m u (e.map p) := by
  obtain ⟨G, hG, hρ⟩ := h
  have hs := MetricFrame.End.isSmooth_pull hG hu hδ h0
  have h1 : G.orderSize m (e.pull u) p = F.orderSize m u (e.map p) :=
    (MetricBundle.orderSize_congr_of_eventuallyEq m (pull_eventuallyEq u hp)).trans
      (hG.orderSize_comp m hp (hu.isSmoothAt _))
  refine le_antisymm ((hρ.orderSize_le (fun v => (ρ.norm_map v).le) m hs p).trans_eq h1)
    (h1.symm.trans_le ?_)
  have h2 := hρ.symm.orderSize_le (fun v => (ρ.symm.norm_map v).le) m (hρ.isSmooth hs) p
  simpa using h2

end Pull

namespace BifoldEnds.Model

open FurtherProofs.InstantonKnot (imaginary pairsIn valuesIn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} [∀ e, IsInvolutive (𝓡 3) (N e).Slice] {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  (m : D.Model ho hA S δ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {G : MetricBundle m.frame V} {z : Bifold A → V}

/-- **Exponentially small sections on the ends** in the charts and over the orbifold. -/
theorem isExpSmall_iff (hδ : 0 ≤ δ) (e : κ) {σ : V ≃ₗᵢ[ℝ] pairsIn imaginary (valuesIn 3 imaginary)}
    (hG : (m.ends.toEnd e).toEnd.IsSliceBundle G (N e).quaternions.imaginaryPairs σ)
    (hz : G.IsSmooth z) {u : ℝ → FramePair (N e).atlas}
    (hu : ∀ t, ρ e < ε e * t → u t ∈ pairForms (N e).bundle)
    (hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2)
      ({t | ρ e < ε e * t} ×ˢ (N e).atlas.domain i) ∧ ∀ μ, ContDiffOn ℝ ∞
        (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) ({t | ρ e < ε e * t} ×ˢ (N e).atlas.domain i))
    (hzu : ∀ p : ℝ × (N e).Slice, 0 < ε e * p.1 → (σ (z ((m.ends.endAt e).map p))).1 =
      WithLp.toLp 2 (toSection (u (D.time δ e p.1)).1 p.2,
        toForm (N e).metric (N e).convex_domain (u (D.time δ e p.1)).2 p.2)) {r : ℝ}
    (hr : ρ e < r) : IsExpSmall {t | r ≤ ε e * t} u ↔ ∃ η > 0, ∀ k, ∃ C : ℝ≥0,
      ∀ p : ℝ × (N e).Slice, 0 < ε e * p.1 → G.orderSize k z ((m.ends.endAt e).map p) ≤
        C * ENNReal.ofReal (Real.exp (-η * (ε e * p.1))) := by
  set φ : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h0 (t : ℝ) (ht : t ≤ 1) : φ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 (t : ℝ) (ht : t ≥ 2) : φ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hu' (t : ℝ) : φ (ε e * t) • u (t + ε e * (ρ e + δ)) ∈ pairForms (N e).bundle := by
    rcases le_or_gt (ε e * t) 1 with ht | ht
    · rw [h0 _ ht]
      exact (zero_smul ℝ (u (t + ε e * (ρ e + δ)))).symm ▸ zero_mem _
    · refine Submodule.smul_mem _ _ (hu _ ?_)
      have := D.sign_mul_time δ e t
      rw [time] at this
      linarith
  refine (isExpSmall_iff_isReadingPath (N e).metric (N e).isOriented (N e).convex_domain
    (N e).isConnection hφ h0 h1 (D.sign_mul_self e) hr (c := ε e * (ρ e + δ)) ?_ hs hu').trans ?_
  · rw [← mul_assoc, D.sign_mul_self, one_mul]
    linarith
  set z' : Bifold A → V := fun x => φ (m.ends.time x) • z x
  have hz' : G.IsSmooth z' := hz.smul (hφ.contMDiff.comp m.ends.isEndSystem.contMDiff)
  have ht (p : ℝ × (N e).Slice) (hp : 0 < ε e * p.1) :
      m.ends.time ((m.ends.endAt e).map p) = ε e * p.1 :=
    m.ends.isEndSystem.apply_map e p (((m.ends.endAt e).mem_source_map p).2 hp)
  have hz0 (p : ℝ × (N e).Slice) (hp : p ∈ (m.ends.toEnd e).toEnd.map.source)
      (hp1 : ε e * p.1 ≤ 1) : z' ((m.ends.endAt e).map p) = 0 := by
    show φ _ • _ = _
    rw [ht p (((m.ends.endAt e).mem_source_map p).1 hp), h0 _ hp1, zero_smul]
  set v : ℝ × (N e).Slice → pairsIn imaginary (valuesIn 3 imaginary) :=
    fun p => σ ((m.ends.toEnd e).toEnd.pull z' p)
  have hv : (N e).quaternions.imaginaryPairs.cylinder.IsSmooth v :=
    hG.isSmooth_pull hz' one_pos hz0
  have hvu : (fun q : ℝ × (N e).Slice => pairEquiv (N e).metric (N e).isOriented
      (N e).convex_domain (N e).isConnection ⟨_, hu' q.1⟩ q.2) = v := by
    funext q
    refine Subtype.ext ?_
    by_cases hq : 0 < ε e * q.1
    · have h2 : (m.ends.toEnd e).toEnd.pull z' q = φ (ε e * q.1) • z ((m.ends.endAt e).map q) :=
        (MetricFrame.End.pull_apply z' (((m.ends.endAt e).mem_source_map q).2 hq)).trans
          (congrArg (fun s => φ s • _) (ht q hq))
      show _ = (σ ((m.ends.toEnd e).toEnd.pull z' q)).1
      rw [h2, map_smul, Submodule.coe_smul, hzu q hq]
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · exact congrFun (toSection_smul (φ (ε e * q.1)) (u (D.time δ e q.1)).1) q.2
      · exact congrFun (toForm_smul (N e).metric (N e).convex_domain (φ (ε e * q.1))
          (u (D.time δ e q.1)).2) q.2
    · have h2 : (m.ends.toEnd e).toEnd.pull z' q = 0 := indicator_of_notMem
        (fun h => hq (((m.ends.endAt e).mem_source_map q).1 h)) _
      have h3 : (⟨_, hu' q.1⟩ : pairForms (N e).bundle) = 0 := Subtype.ext <| by
        show φ (ε e * q.1) • u _ = 0
        rw [h0 _ (by linarith)]
        exact zero_smul ℝ (u (q.1 + ε e * (ρ e + δ)))
      show _ = (σ ((m.ends.toEnd e).toEnd.pull z' q)).1
      rw [h2, h3, map_zero, map_zero]
      rfl
  have hO {k : ℕ} {p : ℝ × (N e).Slice} (hp : 0 < ε e * p.1) :
      (N e).quaternions.imaginaryPairs.cylinder.orderSize k v p =
        G.orderSize k z' ((m.ends.endAt e).map p) :=
    orderSize_pull hG hz' one_pos hz0 k (((m.ends.endAt e).mem_source_map p).2 hp)
  have hO' {k : ℕ} {p : ℝ × (N e).Slice} (hp : 2 < ε e * p.1) :
      G.orderSize k z' ((m.ends.endAt e).map p) = G.orderSize k z ((m.ends.endAt e).map p) := by
    refine MetricBundle.orderSize_congr_of_eventuallyEq k ?_
    have h2 : 2 < m.ends.time ((m.ends.endAt e).map p) := by rwa [ht p (two_pos.trans hp)]
    filter_upwards [(isOpen_lt continuous_const m.ends.isEndSystem.contMDiff.continuous).mem_nhds
      h2] with x hx
    show φ _ • z x = z x
    rw [h1 _ (le_of_lt hx), one_smul]
  have hr (η : ℝ) := MetricBundle.isReadingPath_iff (w := fun t => Real.exp (-η * |t|))
    (F := (N e).quaternions.imaginaryPairs) (p := fun t => pairEquiv (N e).metric (N e).isOriented
      (N e).convex_domain (N e).isConnection ⟨_, hu' t⟩) fun t => (Real.exp_pos _).le
  refine exists_congr fun η => and_congr_right fun hη => (hr η).trans ?_
  rw [hvu]
  refine (and_iff_right hv).trans (forall_congr' fun k => ?_)
  have ha {t : ℝ} (ht : 0 < ε e * t) : |t| = ε e * t := by
    have h2 : |ε e| = 1 := by
      have h3 := D.sign_mul_self e
      rw [← abs_mul_abs_self] at h3
      nlinarith [abs_nonneg (ε e)]
    rw [← abs_of_pos ht, abs_mul, h2, one_mul]
  have hexp {t : ℝ} (ht : t ≤ 2) (D : ℝ≥0) : (D : ℝ≥0∞) ≤
      ((D * (Real.exp (η * 2)).toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-η * t)) := by
    rw [ENNReal.coe_mul, mul_assoc, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    refine le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
    nlinarith
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨D', hD⟩ := hz.exists_orderSize_le_of_isCompact (m.ends.isEndSystem.isCompact_le 2) k
    refine ⟨max C (D' * (Real.exp (η * 2)).toNNReal), fun p hp => ?_⟩
    rcases le_or_gt (ε e * p.1) 2 with h2 | h2
    · refine ((hD _ ((ht p hp).trans_le h2)).trans (hexp h2 D')).trans ?_
      gcongr
      exact le_max_right _ _
    · have h3 := hC p
      rw [hO hp, hO' h2, ha hp] at h3
      refine h3.trans ?_
      gcongr
      exact le_max_left _ _
  · rintro ⟨C, hC⟩
    obtain ⟨D', hD⟩ := hz'.exists_orderSize_le_of_isCompact (m.ends.isEndSystem.isCompact_le 2) k
    refine ⟨max C (D' * (Real.exp (η * 2)).toNNReal), fun p => ?_⟩
    rcases le_or_gt (ε e * p.1) 0 with h2 | hp
    · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport]
      · exact zero_le
      refine notMem_tsupport_iff_eventuallyEq.2 ?_
      filter_upwards [MetricFrame.End.pull_eventuallyEq_zero (e := (m.ends.toEnd e).toEnd) hz0
        (p := p) (h2.trans_lt one_pos)] with q hq
      show σ _ = 0
      rw [hq]
      exact map_zero σ
    rw [hO hp, ha hp]
    rcases le_or_gt (ε e * p.1) 2 with h2 | h2
    · refine ((hD _ ((ht p hp).trans_le h2)).trans (hexp h2 D')).trans ?_
      gcongr
      exact le_max_right _ _
    · rw [hO' h2]
      refine (hC p hp).trans ?_
      gcongr
      exact le_max_left _ _

/-- One-forms on the bifold are connections on the orbifold. -/
theorem isConnection_read {b : FrameOneForm A} (hb : P.IsOneForm b) :
    m.bundle.IsConnection (m.read b) := by
  have h := m.isBundleMap.isConnection rfl (isConnection_toForm g ho hA m.isConnection hb)
  simp only [Pi.zero_apply, add_zero] at h
  exact h

open FurtherProofs.InstantonKnot (imaginaryPair imaginaryPart norm_imaginaryPart_le
  toForm_imaginaryPart)

/-- **Exponentially small one-forms on the ends** in the charts and over the orbifold. -/
theorem isExpSmall_oneForm_iff (hδ : 0 ≤ δ) (e : κ) {b : FrameOneForm A} (hb : P.IsOneForm b)
    {r : ℝ} (hr : ρ e < r) : IsExpSmall {t | r ≤ ε e * t}
        (fun t => (timePart (D.index e) b t, slicePart (D.index e) b t)) ↔
      ∃ η > 0, ∀ k, ∃ C : ℝ≥0, ∀ p : ℝ × (N e).Slice, 0 < ε e * p.1 →
        m.bundle.forms.orderSize k (m.read b) ((m.ends.endAt e).map p) ≤
          C * ENNReal.ofReal (Real.exp (-η * (ε e * p.1))) := by
  have h := m.isConnection_read hb
  have hs (i : (N e).atlas.Index) (μ : Fin 4) : ContDiffOn ℝ ∞
      (fun p : ℝ × Coord 3 => b (D.index e i) (timeCons p.1 p.2) μ)
      ({t | ρ e < ε e * t} ×ˢ (N e).atlas.domain i) :=
    (hb.1 _ μ).comp timeEquiv.contDiff.contDiffOn fun p hp => (D.isPiece e).timeCons_mem hp.1 hp.2
  refine (m.isExpSmall_iff hδ e (m.ends.toEnd e).isSliceBundle_imaginaryForms
    h.isSmooth_imaginaryPart (fun t ht => (D.isPiece e).isOneForm_slicePart (D.isPullBack e) ht hb)
      (fun i => ⟨hs i 0, fun μ => hs i μ.succ⟩) (fun p hp => ?_) hr).trans ?_
  · show (InstantonKnot.consForm 3 ℍ[ℝ]).symm (InstantonKnot.toForm (imaginaryPart _)) = _
    rw [toForm_imaginaryPart fun i => h.2 _ i]
    exact (LinearIsometryEquiv.symm_apply_eq _).2 (m.formMap_toForm e p hb hp)
  · have hO (k : ℕ) (x : Bifold A) : m.bundle.imaginaryForms.orderSize k
        (fun x => imaginaryPart (m.read b x)) x = m.bundle.forms.orderSize k (m.read b) x := by
      refine le_antisymm (QuaternionBundle.isParallel_imaginaryPart.orderSize_le
        norm_imaginaryPart_le k h.1 x) ?_
      have h1 := QuaternionBundle.isParallel_toForm.orderSize_le
        (fun v => (InstantonKnot.toForm.norm_map v).le) k h.isSmooth_imaginaryPart x
      simpa [toForm_imaginaryPart fun i => h.2 _ i] using h1
    simp only [hO]

end BifoldEnds.Model

end FurtherProofs.Orbifold.Official
