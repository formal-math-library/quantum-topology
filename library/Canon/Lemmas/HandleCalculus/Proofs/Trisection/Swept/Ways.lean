/-
The boxes of a sweep read in the manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Transplant
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.PieceZero

/-!
# The boxes of a sweep in the manifold

The part of a box of a sweep which the sides cross on their way back to the boundary is compact
and is carried by the map of the middle piece off the surface and off the last piece.  So the
boxes give charts of the manifold around these parts, with disjoint sources, and a field linear in
these charts carries the sides to the boundary along the same ways.

## Main definitions

* `HandleCalculus.Trisect.sweepWay k e K`: the closed box with the ways of its side.

## Main results

* `HandleCalculus.Trisect.exists_boxCharts`: the charts.
* `HandleCalculus.Trisect.flow_symm_of_segment`: linear orbit segments in a linear chart.
* `HandleCalculus.Trisect.fderiv_diagForm_linField`: diagonal forms rise along linear fields.
-/

noncomputable section

open Set Filter Function Metric Topology Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

open PieceSplitting

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- An injective map which is a local diffeomorphism on an open set is inverse to a chart. -/
theorem exists_chart_of_injOn {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {F : EuclideanSpace ℝ (Fin n) → M} {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsOpen Q)
    (hinj : InjOn F Q) (hl : ∀ z ∈ Q, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ F z) :
    ∃ χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧ χ.target = Q ∧ χ.source = F '' Q ∧
      ∀ z, χ.symm z = F z := by
  have hc : ContinuousOn F Q := fun z hz => (hl z hz).contMDiffAt.continuousAt.continuousWithinAt
  have ho : IsOpenMap (Q.domRestrict F) := fun s hs => by
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hs
    rw [image_domRestrict, inter_comm]
    exact isOpen_image_of_isLocalDiffeomorphAt (hQ.inter hV) fun z hz => hl z hz.1
  set ε := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv F Q) hc ho hQ
  refine ⟨ε.symm, ε.symm.mem_maximalAtlas_of_contMDiffOn ?_
    (fun z hz => (hl z hz).contMDiffAt.contMDiffWithinAt), rfl, rfl, fun z => rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (isLocalDiffeomorphAt_invFunOn hQ hinj hz (hl z hz)).contMDiffAt.contMDiffWithinAt

/-- In a linear chart a linear orbit segment in the target is an orbit segment. -/
theorem flow_symm_of_segment {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {X : M → EuclideanSpace ℝ (Fin n)} {flow : ℝ → M → M} {p : M} {i : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hc : IsLinearChart X p i e)
    (hF : IsFlowOf flow X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} (hseg : ∀ s ∈ uIcc 0 t, linFlow i s y ∈ e.target) :
    flow t (e.symm y) = e.symm (linFlow i t y) := by
  have hcont : Continuous fun s => linFlow i s y :=
    (contDiff_linFlow (i := i)).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := t)).exists_thickening_subset_open
    (e.open_target.preimage hcont) hseg
  have hIoo : Ioo (min 0 t - δ) (max 0 t + δ) ⊆ {s | linFlow i s y ∈ e.target} := fun s hs => by
    refine hsub (Metric.mem_thickening_iff.2
      ⟨max (min 0 t) (min s (max 0 t)), ⟨le_max_left _ _, ?_⟩, ?_⟩)
    · exact max_le min_le_max (min_le_right _ _)
    · rw [Real.dist_eq, abs_lt]
      rcases le_total s (max 0 t) with h | h
      · rw [min_eq_left h]
        rcases le_total (min 0 t) s with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith [hs.1]
      · rw [min_eq_right h, max_eq_right (min_le_max)]
        constructor <;> linarith [hs.2]
  have h0mem : (0 : ℝ) ∈ Ioo (min 0 t - δ) (max 0 t + δ) :=
    ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
  refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0mem
    (hX.of_le (by simp)) ((hF.isIntegralCurve _).isMIntegralCurveOn _)
    (fun s hs => (hc.hasMFDerivAt_symm_linFlow (hIoo hs)).hasMFDerivWithinAt)
    (by simp [hF.map_zero]) ⟨?_, ?_⟩
  · linarith [min_le_right (0 : ℝ) t]
  · linarith [le_max_right (0 : ℝ) t]

/-- A function which crosses zero only downwards is negative after a zero. -/
theorem neg_of_crossing_down {u : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn u (Icc a b))
    (hd : ∀ s ∈ Icc a b, u s = 0 → ∃ d < 0, HasDerivAt u d s) (ha : u a = 0)
    {s : ℝ} (hs : s ∈ Ioc a b) : u s < 0 := by
  by_contra hn
  rw [not_lt] at hn
  -- a zero `z` after which there is a negative value, reached from above
  obtain ⟨d, hd0, hda⟩ := hd a (left_mem_Icc.2 (hs.1.le.trans hs.2)) ha
  obtain ⟨s', hs', hneg⟩ : ∃ s' ∈ Ioo a s, u s' < 0 := by
    have := ((hasDerivAt_iff_tendsto_slope.1 hda).mono_left
      (nhdsWithin_mono a (s := Ioi a) fun z (hz : a < z) => hz.ne')).eventually
      (eventually_lt_nhds hd0)
    obtain ⟨z, hz, hz'⟩ := (this.and (Ioo_mem_nhdsGT hs.1)).exists
    refine ⟨z, hz', ?_⟩
    simp only [slope_def_field, ha, sub_zero] at hz
    exact ((div_neg_iff.1 hz).resolve_left fun h => h.2.not_gt (sub_pos.2 hz'.1)).1
  have hsub : Icc s' s ⊆ Icc a b := Icc_subset_Icc hs'.1.le hs.2
  set A := {z ∈ Icc s' s | 0 ≤ u z}
  have hA : IsClosed A := by
    have := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      (t := Ici (0 : ℝ))
    exact this
  have hne : A.Nonempty := ⟨s, ⟨hs'.2.le, le_rfl⟩, hn⟩
  have hbd : BddBelow A := ⟨s', fun z hz => hz.1.1⟩
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hA.csInf_mem hne hbd
  set z := sInf A
  have hlt : s' < z := hz1.lt_of_ne fun e => by rw [e] at hneg; exact hz3.not_gt hneg
  have hbelow : ∀ x ∈ Ico s' z, u x < 0 := fun x hx => by
    by_contra hx'
    exact (csInf_le hbd ⟨⟨hx.1, hx.2.le.trans hz2⟩, not_lt.1 hx'⟩).not_gt hx.2
  have hz0 : u z = 0 := by
    refine le_antisymm ?_ hz3
    have hcz : ContinuousWithinAt u (Ico s' z) z :=
      ((hc.mono hsub) z ⟨hz1, hz2⟩).mono fun x hx => ⟨hx.1, hx.2.le.trans hz2⟩
    refine ContinuousWithinAt.closure_le ?_ hcz (continuousWithinAt_const (b := (0 : ℝ)))
      fun x hx => (hbelow x hx).le
    rw [closure_Ico hlt.ne]
    exact right_mem_Icc.2 hlt.le
  obtain ⟨d', hd', hdz⟩ := hd z (hsub ⟨hz1, hz2⟩) hz0
  have hev := ((hasDerivAt_iff_tendsto_slope.1 hdz).mono_left
    (nhdsWithin_mono z (s := Iio z) fun x (hx : x < z) => hx.ne)).eventually
    (eventually_lt_nhds hd')
  obtain ⟨x, hx, hx'⟩ := (hev.and (Ioo_mem_nhdsLT hlt)).exists
  simp only [slope_def_field, hz0, sub_zero] at hx
  rcases div_neg_iff.1 hx with h | h
  · exact h.1.not_gt (hbelow x ⟨hx'.1.le, hx'.2⟩)
  · exact h.2.not_gt (sub_neg.2 hx'.2)

/-! ### Diagonal forms -/

/-- The form with the coefficients `-a, -a, b, b`. -/
def diagForm (a b : ℝ) (y : E4) : ℝ := b * (y 2 ^ 2 + y 3 ^ 2) - a * (y 0 ^ 2 + y 1 ^ 2)

/-- The quadratic form of a box in coordinates. -/
theorem diagForm_boxCoords (a b : ℝ) (p : ℂ × ℂ) :
    diagForm a b (boxCoords p) = b * ‖p.2‖ ^ 2 - a * ‖p.1‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [diagForm, boxCoords, saddleEquiv_apply]
  ring

/-- The derivative of a diagonal form. -/
theorem fderiv_diagForm_apply (a b : ℝ) (y v : E4) :
    fderiv ℝ (diagForm a b) y v =
      2 * (b * (y 2 * v 2 + y 3 * v 3) - a * (y 0 * v 0 + y 1 * v 1)) := by
  have h : ∀ l : Fin 4, HasFDerivAt (fun z : E4 => z l ^ 2)
      ((2 * y l) • (EuclideanSpace.proj l : E4 →L[ℝ] ℝ)) y := fun l => by
    simpa using ((EuclideanSpace.proj l : E4 →L[ℝ] ℝ).hasFDerivAt (x := y)).pow 2
  have := (((h 2).add (h 3)).const_mul b).sub (((h 0).add (h 1)).const_mul a)
  rw [(this.congr_of_eventuallyEq (f₁ := diagForm a b)
    (Eventually.of_forall fun _ => rfl)).fderiv]
  simp
  ring

/-- A diagonal form with the signs of index two rises along the linear field. -/
theorem fderiv_diagForm_linField {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {y : E4} (hy : y ≠ 0) :
    0 < fderiv ℝ (diagForm a b) y (linField 2 y) := by
  obtain ⟨l, hl⟩ : ∃ l, y l ≠ 0 := by
    by_contra! h
    exact hy (PiLp.ext h)
  have hsum : 0 < a * (y 0 ^ 2 + y 1 ^ 2) + b * (y 2 ^ 2 + y 3 ^ 2) := by
    have h2 := pow_two_pos_of_ne_zero hl
    fin_cases l <;> simp at h2 <;>
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
  rw [fderiv_diagForm_apply]
  simp [linField_apply, morseSign]
  nlinarith

/-- The second derivative of a diagonal form is injective. -/
theorem injective_fderiv_fderiv_diagForm {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Injective (fderiv ℝ (fderiv ℝ (diagForm a b)) 0) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => PiLp.ext fun l => ?_
  set w : Fin 4 → ℝ := ![-a, -a, b, b]
  have hs : ContDiff ℝ ∞ (diagForm a b) := by unfold diagForm; fun_prop
  have e : (fun y : E4 => fderiv ℝ (diagForm a b) y (EuclideanSpace.single l 1)) =
      fun y => (2 * w l) * y l := funext fun y => by
    rw [fderiv_diagForm_apply]
    fin_cases l <;> simp [w] <;> ring
  have h1 := congrArg (fun F => fderiv ℝ F 0 v) e
  rw [fderiv_clm_apply ((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0)
    (differentiableAt_const _)] at h1
  have h2 : HasFDerivAt (fun y : E4 => (2 * w l) * y l)
      ((2 * w l) • (EuclideanSpace.proj l : E4 →L[ℝ] ℝ)) 0 :=
    ((EuclideanSpace.proj l : E4 →L[ℝ] ℝ).hasFDerivAt).const_mul _
  rw [h2.fderiv] at h1
  simp [hv] at h1
  fin_cases l <;> simpa [w, ha, hb] using h1

/-! ### The ways -/

/-- The closed box together with the part of `K` through which the side runs back to the
boundary. -/
def sweepWay (k : ℕ) (e : ℂ × ℂ → E4) (K : Set (ℂ × ℂ)) : Set (ℂ × ℂ) :=
  closedBall 0 2 ∪ (K ∩ e ⁻¹' Trisection.model k ∩ {p | 1 ≤ ‖p.1‖ ∧ ‖p.1‖ * ‖p.2‖ ≤ 1})

/-- A segment from the side backwards inside the model lies on the way. -/
theorem boxFlow_mem_sweepWay {k : ℕ} {e : ℂ × ℂ → E4} {K : Set (ℂ × ℂ)} {s : ℝ} {w : ℂ} {t : ℝ}
    (ht : t ≤ 0) (hK : boxFlow t (boxSide (s, w)) ∈ K)
    (hm : Model.height k (e (boxFlow t (boxSide (s, w)))) ≤ 0) :
    boxFlow t (boxSide (s, w)) ∈ sweepWay k e K := by
  refine .inr ⟨⟨hK, Model.mem_model_iff.2 hm⟩, ?_, ?_⟩
  · simp [boxFlow_apply, boxSide, norm_smul, abs_of_pos, Real.exp_pos, -Complex.real_smul,
      ht]
  · simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp, norm_boxSide_fst, mul_one,
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    exact (norm_squash_lt_one w).le

variable {k : ℕ} {h : E4 → ℝ} {e : ℂ × ℂ → E4} {W K : Set (ℂ × ℂ)}
  (hB : IsSweepBox k h e W K)
include hB

/-- The closed box lies in the compact part. -/
theorem IsSweepBox.closedBall_subset : closedBall (0 : ℂ × ℂ) 2 ⊆ K := by
  rw [← closure_ball (0 : ℂ × ℂ) two_ne_zero]
  refine closure_minimal (fun p hp => hB.boxDomain_subset ?_) hB.isCompact.isClosed
  rw [mem_ball_zero_iff] at hp
  exact ⟨(norm_fst_le p).trans_lt hp, (norm_snd_le p).trans_lt hp⟩

/-- The way is in the compact part and is carried into the model. -/
theorem IsSweepBox.sweepWay_subset : sweepWay k e K ⊆ K ∩ e ⁻¹' Trisection.model k := by
  rintro p (hp | hp)
  · rw [mem_closedBall_zero_iff] at hp
    exact ⟨hB.closedBall_subset (mem_closedBall_zero_iff.2 hp), Model.mem_model_iff.2
      (hB.height_neg p ((norm_fst_le p).trans hp) ((norm_snd_le p).trans hp)).le⟩
  · exact hp.1

/-- The way is compact. -/
theorem IsSweepBox.isCompact_sweepWay : IsCompact (sweepWay k e K) := by
  refine (isCompact_closedBall _ _).union ((hB.isCompact.of_isClosed_subset ?_
    inter_subset_left).inter_right ?_)
  · exact (show ContinuousOn e K from fun p hp =>
      (hB.isLocalDiffeomorphAt p (hB.subset hp)).contMDiffAt.continuousAt.continuousWithinAt)
      |>.preimage_isClosed_of_isClosed hB.isCompact.isClosed (Model.isClosed_model k)
  · exact (isClosed_le continuous_const continuous_fst.norm).inter
      (isClosed_le (continuous_fst.norm.mul continuous_snd.norm) continuous_const)

/-- Where the way meets the boundary the function is negative. -/
theorem IsSweepBox.neg_of_mem_sweepWay {p : ℂ × ℂ} (hp : p ∈ sweepWay k e K)
    (h0 : Model.height k (e p) = 0) : h (e p) < 0 := by
  have hbox : ¬(‖p.1‖ ≤ 2 ∧ ‖p.2‖ ≤ 2) := fun hn => (hB.height_neg p hn.1 hn.2).ne h0
  rcases hp with hp | ⟨⟨hpK, -⟩, h1, h2⟩
  · rw [mem_closedBall_zero_iff] at hp
    exact absurd ⟨(norm_fst_le p).trans hp, (norm_snd_le p).trans hp⟩ hbox
  · have h3 : ‖p.2‖ ≤ 1 := le_trans (le_mul_of_one_le_left (norm_nonneg _) h1) h2
    have h4 : 2 < ‖p.1‖ := lt_of_not_ge fun h => hbox ⟨h, h3.trans one_le_two⟩
    obtain ⟨a, b, ha, hb, hba, heq⟩ := hB.eq_quadratic
    rw [heq p (hB.subset hpK)]
    have h5 : b * ‖p.2‖ ^ 2 ≤ b := mul_le_of_le_one_right hb.le (pow_le_one₀ (norm_nonneg _) h3)
    have h6 : a * 4 ≤ a * ‖p.1‖ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) ha.le
    linarith

omit hB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M} {f : E4 → M}

/-- **The charts of the boxes.**  Charts of the manifold with disjoint sources off the last piece
inverse to the boxes around their ways, which read the middle piece in the model. -/
theorem exists_boxCharts (hT : IsTrisection g k T)
    (hfs : ContinuousOn f (Trisection.model (k 1))) (hinj : InjOn f (Trisection.model (k 1)))
    (himg : f '' Trisection.model (k 1) = T 1)
    (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model (k 1) \ f ⁻¹' ⋂ d, T d))
    {n : ℕ} {e : Fin n → ℂ × ℂ → E4} {W K : Fin n → Set (ℂ × ℂ)} {h : E4 → ℝ}
    (hB : ∀ i, IsSweepBox (k 1) h (e i) (W i) (K i))
    (hdis : Pairwise fun i j => Disjoint (e i '' W i) (e j '' W j))
    (hoff : ∀ i, ∀ p ∈ sweepWay (k 1) (e i) (K i), f (e i p) ∉ T 2)
    {A : Set M} (hA : IsClosed A)
    (hAdis : ∀ i, ∀ p ∈ sweepWay (k 1) (e i) (K i), f (e i p) ∉ A)
    {G : Set E4} (hG : IsOpen G) (hCG : ∀ i, ∀ p ∈ sweepWay (k 1) (e i) (K i), e i p ∈ G) :
    ∃ χ : Fin n → OpenPartialHomeomorph M E4,
      (∀ i, χ i ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) ∧
      (Pairwise fun i j => Disjoint (χ i).source (χ j).source) ∧
      (∀ i, Disjoint (χ i).source (T 2) ∧ Disjoint (χ i).source A) ∧
      (∀ i z, (χ i).symm z = f (e i (boxCoords.symm z))) ∧
      (∀ i, ∀ p ∈ sweepWay (k 1) (e i) (K i), boxCoords p ∈ (χ i).target) ∧
      (∀ i, ∀ z ∈ (χ i).target, boxCoords.symm z ∈ W i ∧ e i (boxCoords.symm z) ∈ G) ∧
      ∀ i, ∀ z ∈ (χ i).target, f (e i (boxCoords.symm z)) ∈ T 1 →
        e i (boxCoords.symm z) ∈ Trisection.model (k 1) ∧
        invFunOn f (Trisection.model (k 1)) (f (e i (boxCoords.symm z))) =
          e i (boxCoords.symm z) := by
  set C : Set E4 := ⋃ i, e i '' sweepWay (k 1) (e i) (K i)
  have hmem : ∀ i, ∀ p ∈ sweepWay (k 1) (e i) (K i), p ∈ W i ∧ e i p ∈ Trisection.model (k 1) ∧
      f (e i p) ∉ ⋂ d, T d := fun i p hp =>
    ⟨(hB i).subset ((hB i).sweepWay_subset hp).1, ((hB i).sweepWay_subset hp).2,
      fun hs => hoff i p hp (mem_iInter.1 hs _)⟩
  have hCc : IsCompact C := isCompact_iUnion fun i =>
    (hB i).isCompact_sweepWay.image_of_continuousOn fun p hp =>
      ((hB i).isLocalDiffeomorphAt p (hmem i p hp).1).contMDiffAt.continuousAt.continuousWithinAt
  have hCm : ∀ q ∈ C, q ∈ Trisection.model (k 1) ∧ IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f q := by
    simp only [C, mem_iUnion, forall_exists_index]
    rintro q i ⟨p, hp, rfl⟩
    exact ⟨(hmem i p hp).2.1, hfl ⟨_, (hmem i p hp).2.1, (hmem i p hp).2.2⟩⟩
  obtain ⟨V, hVo, hCV, hVinj⟩ := (hinj.mono fun q hq => (hCm q hq).1).exists_isOpen_superset hCc
    (fun q hq => (hCm q hq).2.contMDiffAt.continuousAt) fun q hq => by
      obtain ⟨Φ, hqΦ, he⟩ := (hCm q hq).2
      exact ⟨Φ.source, Φ.open_source.mem_nhds hqΦ, Φ.toPartialEquiv.injOn.congr he.symm⟩
  set D : Set E4 := {q | IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f q}
  have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun q hq => by
    obtain ⟨Φ, hqΦ, he⟩ := hq
    exact Filter.mem_of_superset (Φ.open_source.mem_nhds hqΦ) fun q' hq' => ⟨Φ, hq', he⟩
  let P : Fin n → Set (ℂ × ℂ) := fun i => {p | e i p ∈ V ∩ D ∧ e i p ∈ G ∧ f (e i p) ∉ T 2 ∧
    f (e i p) ∉ A ∧
    (f (e i p) ∈ T 1 → invFunOn f (Trisection.model (k 1)) (f (e i p)) = e i p)}
  have hP : ∀ i, ∀ p ∈ sweepWay (k 1) (e i) (K i), p ∈ W i ∩ interior (P i) := fun i p hp => by
    obtain ⟨hpW, hpm, hpS⟩ := hmem i p hp
    refine ⟨hpW, mem_interior_iff_mem_nhds.2 ?_⟩
    have hec : ContinuousAt (e i) p :=
      ((hB i).isLocalDiffeomorphAt p hpW).contMDiffAt.continuousAt
    have hfc : ContinuousAt f (e i p) := (hCm _ (mem_iUnion.2 ⟨i, p, hp, rfl⟩)).2.contMDiffAt
      |>.continuousAt
    obtain ⟨χ₀, -, hqχ, hχq, hsymm, hev⟩ := exists_pieceChart hfs hinj himg hfl hpm hpS
    have hC : e i p ∈ C := mem_iUnion.2 ⟨i, p, hp, rfl⟩
    filter_upwards [hec.preimage_mem_nhds ((hVo.inter hD).mem_nhds ⟨hCV hC, (hCm _ hC).2⟩),
      hec.preimage_mem_nhds (χ₀.open_target.mem_nhds (hχq ▸ χ₀.map_source hqχ)),
      (hfc.comp hec).preimage_mem_nhds ((hT.isClosed_piece 2).isOpen_compl.mem_nhds (hoff i p hp)),
      (hfc.comp hec).preimage_mem_nhds (hA.isOpen_compl.mem_nhds (hAdis i p hp)),
      (hfc.comp hec).preimage_mem_nhds hev,
      hec.preimage_mem_nhds (hG.mem_nhds (hCG i p hp))] with p' h1 h2 h3 h4 h5 h7
    refine ⟨h1, h7, h3, h4, fun h6 => (h5 h6).trans ?_⟩
    show χ₀ (f (e i p')) = e i p'
    rw [← hsymm _ h2, χ₀.right_inv h2]
  set Q : Fin n → Set E4 := fun i => boxCoords.symm ⁻¹' (W i ∩ interior (P i))
  have hQP : ∀ i z, z ∈ Q i → boxCoords.symm z ∈ P i := fun i z hz => interior_subset hz.2
  have hcharts : ∀ i, ∃ χ : OpenPartialHomeomorph M E4, χ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧
      χ.target = Q i ∧ χ.source = (fun z => f (e i (boxCoords.symm z))) '' Q i ∧
      ∀ z, χ.symm z = f (e i (boxCoords.symm z)) := fun i => by
    refine exists_chart_of_injOn (((hB i).isOpen.inter isOpen_interior).preimage
      boxCoords.symm.continuous) (fun z hz z' hz' he => ?_) fun z hz => ?_
    · exact boxCoords.symm.injective ((hB i).injOn hz.1 hz'.1
        (hVinj (hQP i z hz).1.1 (hQP i z' hz').1.1 he))
    · exact (((boxCoords.symm).toDiffeomorph.isLocalDiffeomorph z).comp (K := 𝓡 4) (g := e i)
        (hg := (hB i).isLocalDiffeomorphAt _ hz.1)).comp (K := 𝓡 4) (P := M) (g := f)
        (hg := (hQP i z hz).1.2)
  choose χ hχ htgt hsrc hsymm using hcharts
  refine ⟨χ, hχ, fun i j hij => ?_, fun i => ?_, hsymm, fun i p hp => ?_, fun i z hz => ?_,
    fun i z hz h1 => ?_⟩
  · simp only [hsrc]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    have h' := hVinj (hQP j z' hz').1.1 (hQP i z hz).1.1 he
    exact disjoint_left.1 (hdis hij) ⟨_, hz.1, rfl⟩ ⟨_, hz'.1, h'⟩
  · rw [hsrc]
    constructor <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨z, hz, rfl⟩
    exacts [(hQP i z hz).2.2.1, (hQP i z hz).2.2.2.1]
  · rw [htgt, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    exact hP i p hp
  · rw [htgt] at hz
    exact ⟨hz.1, (hQP i z hz).2.1⟩
  · rw [htgt] at hz
    have h2 := (hQP i z hz).2.2.2.2 h1
    exact ⟨h2 ▸ invFunOn_mem (himg.symm.subset h1), h2⟩

end HandleCalculus.Trisect

end
