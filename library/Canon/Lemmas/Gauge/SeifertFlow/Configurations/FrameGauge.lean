/-
Two frames of the same lines differ by a gauge transformation of the manifold.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Reading

/-!
# Changing the frame

Two frames `g`, `g'` of the same lines differ by a smooth unitary function on the manifold, `g' g*`
over the chart, and forms which read alike in the two frames are gauge equivalent by it.

## Main results

* `Gauge.SeifertFlow.exists_function_of_frames`: the function.
* `Gauge.SeifertFlow.HasReading.isMatrixGauge`: the gauge equivalence.
-/

open Set Metric Function Filter Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A function is smooth at the image of a point of a local parametrisation at which its
composition with it is smooth. -/
theorem contMDiffAt_of_comp {T : ℝ × ℂ → M} {p : ℝ × ℂ}
    (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T p) {u : M → Matrix (Fin 2) (Fin 2) ℂ}
    {F : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hF : ContDiffAt ℝ ∞ F p)
    (h : ∀ᶠ q in 𝓝 p, u (T q) = F q) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ u (T p) := by
  have hsrc := hT.localInverse.open_source.mem_nhds hT.localInverse_mem_source
  have hS := hT.localInverse_contMDiffOn.contMDiffAt hsrc
  have hSp := hT.localInverse_left_inv hT.localInverse_mem_target
  refine (ContMDiffAt.comp_of_eq hF.contMDiffAt hS hSp).congr_of_eventuallyEq ?_
  have ht : Tendsto (hT.localInverse : M → ℝ × ℂ) (𝓝 (T p)) (𝓝 p) := by
    simpa [ContinuousAt, hSp] using hS.continuousAt
  filter_upwards [hsrc, ht.eventually h] with y hy hq
  rw [hT.localInverse_right_inv hy] at hq
  exact hq

variable (B : Manifold3.SeifertBlocks o α β a b)

/-- **The change of frames.** Two frames of the same lines differ over the chart by a smooth
unitary function on the manifold. -/
theorem exists_function_of_frames (hβ : ∀ i, 1 ≤ β i) {n : Fin 3 → Fin 2 → ℤ}
    {g g' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsPantsFrame α β a b n g)
    (h' : IsPantsFrame α β a b n g') :
    ∃ u : M → Matrix (Fin 2) (Fin 2) ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ u ∧
      (∀ x, u x ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → u (B.chart p) = g' p * star (g p) := by
  classical
  have hβ' : ∀ i, 0 < β i := fun i => lt_of_lt_of_le one_pos (hβ i)
  have hP : IsOpen ((univ : Set ℝ) ×ˢ ({0, 1} : Set ℂ)ᶜ) :=
    isOpen_univ.prod (((finite_singleton _).insert _).isClosed.isOpen_compl)
  choose r₀ hr₀ hr₀1 K hK hgK using h.nearCusp
  choose r₀' hr₀' hr₀1' K' hK' hgK' using h'.nearCusp
  set r : Fin 3 → ℝ := fun i => min (r₀ i) (r₀' i)
  have hr : ∀ i, 0 < r i := fun i => lt_min (hr₀ i) (hr₀' i)
  set U : Fin 3 → ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun i q => K' i q * star (K i q)
  have hU : ∀ i (q : ℝ × ℂ), q.2 ∈ ball (0 : ℂ) (r i) → ContDiffAt ℝ ∞ (U i) q := fun i q hq => by
    have h1 : ContDiffAt ℝ ∞ (K' i) q := (hK' i).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
      ⟨mem_univ _, ball_subset_ball (min_le_right _ _) hq⟩)
    have h2 : ContDiffAt ℝ ∞ (K i) q := (hK i).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
      ⟨mem_univ _, ball_subset_ball (min_le_left _ _) hq⟩)
    exact h1.mul ((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ]
      Matrix (Fin 2) (Fin 2) ℂ).contDiff.contDiffAt.comp q h2)
  have hcov := B.exists_eq_chart_or_core hβ'
  let u : M → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    if hx : ∃ φ, ∃ z ∈ ({0, 1}ᶜ : Set ℂ), B.chart (φ, z) = x then
      g' (hx.choose, hx.choose_spec.choose) * star (g (hx.choose, hx.choose_spec.choose))
    else U ((hcov x).resolve_left hx).choose (((hcov x).resolve_left hx).choose_spec.choose, 0)
  have hchart : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → u (B.chart p) = g' p * star (g p) := by
    intro p hp
    have hx : ∃ φ, ∃ z ∈ ({0, 1}ᶜ : Set ℂ), B.chart (φ, z) = B.chart p :=
      ⟨p.1, p.2, hp, rfl⟩
    obtain ⟨hz', he⟩ := hx.choose_spec.choose_spec
    obtain ⟨hzz, k, hk⟩ := (B.chart_eq_iff hβ' hx.choose p.1 hz' hp).1 he
    have hu : u (B.chart p) = g' (hx.choose, hx.choose_spec.choose) *
        star (g (hx.choose, hx.choose_spec.choose)) := dif_pos hx
    have hper : ∀ {f : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ},
        (∀ φ z, z ∈ ({0, 1} : Set ℂ)ᶜ → f (φ + 2 * Real.pi, z) = f (φ, z)) →
          f (hx.choose, hx.choose_spec.choose) = f p := fun {f} hf => by
      have h1 : Function.Periodic (fun φ => f (φ, p.2)) (2 * Real.pi) := fun φ => hf φ p.2 hp
      rw [hzz, show hx.choose = p.1 + k * (2 * Real.pi) by linarith]
      exact h1.int_mul k p.1
    rw [hu, hper h.periodic, hper h'.periodic]
  have hoff : ∀ i (q : ℝ × ℂ), q.2 ≠ 0 → q.2 ∈ ball (0 : ℂ) (r i) →
      u (B.torus i q) = U i q ∧ U i q * star (U i q) = 1 := by
    intro i q hq0 hqr
    obtain ⟨p, rfl⟩ := exists_torusPoint_eq hq0
    have hp : Real.exp p.2.re < r i := norm_torusPoint p ▸ mem_ball_zero_iff.1 hqr
    have hr1 : r i ≤ 1 := (min_le_left _ _).trans (hr₀1 i)
    have hu : p.2.re ≤ 0 := (Real.exp_le_one_iff).1 (hp.le.trans hr1)
    have hP' : (torusToChart α β a b i p).2 ∈ ({0, 1} : Set ℂ)ᶜ := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact cusp_ne (Complex.exp_ne_zero _)
        (norm_torusCusp_lt hβ b i p.1 p.2.im le_rfl (hp.trans_le hr1)) i
    have hx : B.torus i (torusPoint p) = B.chart (torusToChart α β a b i p) := by
      have := B.torus_eq_chart hβ' i p.1 hu p.2.im
      rwa [Complex.re_add_im] at this
    have h1 : g (torusToChart α β a b i p) =
        K i (torusPoint p) * phase fun j => -(n i j : ℝ) * p.2.im := by
      have := hgK i p.1 p.2.re p.2.im (hp.trans_le (min_le_left _ _))
      rwa [Complex.re_add_im] at this
    have h2 : g' (torusToChart α β a b i p) =
        K' i (torusPoint p) * phase fun j => -(n i j : ℝ) * p.2.im := by
      have := hgK' i p.1 p.2.re p.2.im (hp.trans_le (min_le_right _ _))
      rwa [Complex.re_add_im] at this
    have hval : g' (torusToChart α β a b i p) * star (g (torusToChart α β a b i p)) =
        U i (torusPoint p) := by
      rw [h1, h2, star_mul, mul_assoc, ← mul_assoc (phase _),
        Matrix.mem_unitaryGroup_iff.1 (phase_mem_unitaryGroup _), one_mul]
    refine ⟨by rw [hx, hchart _ hP', hval], ?_⟩
    rw [← hval]
    exact Matrix.mem_unitaryGroup_iff.1 (mul_mem
      (h'.mem_unitaryGroup (torusToChart α β a b i p).1 _ hP')
      (Unitary.star_mem (h.mem_unitaryGroup (torusToChart α β a b i p).1 _ hP')))
  have hlim : ∀ i (t : ℝ), Tendsto (fun w => U i (t, w)) (𝓝[≠] 0) (𝓝 (U i (t, 0))) := fun i t =>
    Tendsto.mono_left (ContinuousAt.tendsto (f := fun w : ℂ => U i (t, w))
      ((hU i (t, 0) (mem_ball_self (hr i))).continuousAt.comp'
        (by fun_prop : ContinuousAt (fun w : ℂ => ((t, w) : ℝ × ℂ)) 0))) nhdsWithin_le_nhds
  have hnear : ∀ i, {0}ᶜ ∩ ball (0 : ℂ) (r i) ∈ 𝓝[≠] (0 : ℂ) := fun i =>
    inter_mem_nhdsWithin _ (ball_mem_nhds _ (hr i))
  have htorus : ∀ i (q : ℝ × ℂ), q.2 ∈ ball (0 : ℂ) (r i) →
      u (B.torus i q) = U i q ∧ U i q * star (U i q) = 1 := by
    intro i q hqr
    rcases ne_or_eq q.2 0 with hq0 | hq0
    · exact hoff i q hq0 hqr
    obtain ⟨t, w⟩ := q
    simp only at hq0
    subst hq0
    refine ⟨?_, tendsto_nhds_unique ((hlim i t).mul (hlim i t).star) (tendsto_const_nhds.congr' ?_)⟩
    · have hx : ¬ ∃ φ, ∃ z ∈ ({0, 1}ᶜ : Set ℂ), B.chart (φ, z) = B.torus i (t, 0) :=
        fun ⟨φ, z, hz, he⟩ => B.torus_zero_ne_chart hβ' i t φ hz he.symm
      set i' := ((hcov (B.torus i (t, 0))).resolve_left hx).choose
      set t' := ((hcov (B.torus i (t, 0))).resolve_left hx).choose_spec.choose
      have hu : u (B.torus i (t, 0)) = U i' (t', 0) := dif_neg hx
      obtain ⟨hi, -, k, hk⟩ := (B.torus_eq_iff i' i t' t 0 0).1
        ((hcov (B.torus i (t, 0))).resolve_left hx).choose_spec.choose_spec
      clear_value i' t'
      subst hi
      rw [hu]
      refine tendsto_nhds_unique (hlim i' t') ((hlim i' t).congr' ?_)
      filter_upwards [hnear i'] with w hw
      rw [← (hoff i' (t, w) hw.1 hw.2).1, ← (hoff i' (t', w) hw.1 hw.2).1,
        (B.torus_eq_iff i' i' t' t w w).2 ⟨rfl, rfl, k, hk⟩]
    · filter_upwards [hnear i] with w hw
      exact (hoff i (t, w) hw.1 hw.2).2.symm
  refine ⟨u, fun x => ?_, fun x => ?_, hchart⟩
  · rcases hcov x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · refine contMDiffAt_of_comp (B.isLocalDiffeomorphAt_chart hβ' hz)
        (F := fun p => g' p * star (g p)) ?_ ?_
      · exact (h'.contDiffOn.contDiffAt (hP.mem_nhds ⟨mem_univ _, hz⟩)).mul
          ((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2)
            ℂ).contDiff.contDiffAt.comp _ (h.contDiffOn.contDiffAt
              (hP.mem_nhds ⟨mem_univ _, hz⟩)))
      · filter_upwards [hP.mem_nhds (mk_mem_prod (mem_univ φ) hz)] with q hq
        exact hchart q hq.2
    · refine contMDiffAt_of_comp (B.isLocalDiffeomorph_torus i (t, 0))
        (hU i (t, 0) (mem_ball_self (hr i))) ?_
      filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
        (mk_mem_prod (mem_univ t) (mem_ball_self (x := (0 : ℂ)) (hr i)))] with q hq
      exact (htorus i q hq.2).1
  · rw [Matrix.mem_unitaryGroup_iff]
    rcases hcov x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · rw [hchart (φ, z) hz]
      exact Matrix.mem_unitaryGroup_iff.1 (mul_mem (h'.mem_unitaryGroup φ z hz)
        (Unitary.star_mem (h.mem_unitaryGroup φ z hz)))
    · rw [(htorus i (t, 0) (mem_ball_self (hr i))).1]
      exact (htorus i (t, 0) (mem_ball_self (hr i))).2

/-- **Gauge equivalence.** Smooth forms which read alike in two frames of the same lines differ by
the change of frames. -/
theorem HasReading.isMatrixGauge {B : Manifold3.SeifertBlocks o α β a b} (hβ : ∀ i, 1 ≤ β i)
    {n : Fin 3 → Fin 2 → ℤ} {g g' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsPantsFrame α β a b n g) (h' : IsPantsFrame α β a b n g')
    {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    {A A' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hA : HasReading B g D A) (hA' : HasReading B g' D A')
    (hs : Manifold.IsSmoothForm (𝓡 3) A) (hs' : Manifold.IsSmoothForm (𝓡 3) A')
    {u : M → Matrix (Fin 2) (Fin 2) ℂ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ u)
    (hug : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → u (B.chart p) = g' p * star (g p)) :
    IsMatrixGauge u (fun x => star (u x)) A A' := by
  have hβ' : ∀ i, 0 < β i := fun i => lt_of_lt_of_le one_pos (hβ i)
  have hP : IsOpen ((univ : Set ℝ) ×ˢ ({0, 1} : Set ℂ)ᶜ) :=
    isOpen_univ.prod (((finite_singleton _).insert _).isClosed.isOpen_compl)
  set S : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := starL' ℝ
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ fun x => star (u x) :=
    S.contDiff.contMDiff.comp hu
  -- both sides pulled back along a parametrisation
  set E : M → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ := fun x v =>
    u x * A x ![v] * star (u x) + u x * NormedSpace.fromTangentSpace (star (u x))
      (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => star (u y)) x v)
  have hpull : ∀ (T : ℝ × ℂ → M) (p v : ℝ × ℂ), MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p →
      E (T p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p v) = u (T p) *
        A (T p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p v] * star (u (T p)) +
          u (T p) * fderiv ℝ (fun q => star (u (T q))) p v := fun T p v hT => by
    have h1 := mfderiv_comp_apply p ((hw (T p)).mdifferentiableAt (by simp)) hT v
    rw [mfderiv_eq_fderiv] at h1
    exact congrArg (fun X => u (T p) * A (T p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p v] *
      star (u (T p)) + u (T p) * X) h1.symm
  have hchart : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → ∀ v : ℝ × ℂ,
      A' (B.chart p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p v] =
        E (B.chart p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p v) := fun p hp v => by
    have hg : ∀ {f : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}, IsPantsFrame α β a b n f →
        DifferentiableAt ℝ f p := fun hf =>
      (hf.contDiffOn.contDiffAt (hP.mem_nhds ⟨mem_univ _, hp⟩)).differentiableAt (by simp)
    set G : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q => g' q * star (g q)
    have hG : DifferentiableAt ℝ G p := (hg h').mul (hg h).star
    have hev : ∀ᶠ q in 𝓝 p, g' q = G q * g q ∧ u (B.chart q) = G q ∧ G q * star (G q) = 1 := by
      filter_upwards [hP.mem_nhds ⟨mem_univ _, hp⟩] with q hq
      refine ⟨?_, hug q hq.2, Matrix.mem_unitaryGroup_iff.1 (mul_mem
        (h'.mem_unitaryGroup q.1 q.2 hq.2) (Unitary.star_mem (h.mem_unitaryGroup q.1 q.2 hq.2)))⟩
      simp only [G, mul_assoc,
        Matrix.mem_unitaryGroup_iff'.1 (h.mem_unitaryGroup q.1 q.2 hq.2), mul_one]
    have hd : (fun q => star (u (B.chart q))) =ᶠ[𝓝 p] fun q => star (G q) :=
      hev.mono fun q hq => congrArg star hq.2.1
    have hone : fderiv ℝ (fun q => G q * star (G q)) p v = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (hev.mono fun q hq => hq.2.2)]
      simp
    rw [fderiv_fun_mul' hG hG.star] at hone
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op] at hone
    rw [hpull _ p v ((B.contMDiffAt_chart hβ' hp).mdifferentiableAt (by simp)), hd.fderiv_eq,
      hev.self_of_nhds.2.1, hA p hp v, hA' p hp v,
      gaugeForm_congr (g' := fun q => G q * g q) (hev.mono fun q hq => hq.1) (D' := D) rfl,
      gaugeForm_mul hG (hg h) D
        (Matrix.mem_unitaryGroup_iff.1 (h.mem_unitaryGroup p.1 p.2 hp)),
      gaugeForm_apply, eq_neg_of_add_eq_zero_left hone]
    abel
  intro x v
  change A' x ![v] = E x v
  rcases B.exists_eq_chart_or_core hβ' x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · obtain ⟨v', rfl⟩ := (B.bijective_mfderiv_chart hβ' (p := (φ, z)) hz).2 v
    exact hchart (φ, z) hz v'
  obtain ⟨v', rfl⟩ := (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
    (B.preserves_torus i (t, 0))).2 v
  have hT : ∀ q : ℝ × ℂ, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) q := fun q =>
    (B.contMDiff_torus i).mdifferentiableAt (by simp)
  have hcont : ∀ {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ},
      Manifold.IsSmoothForm (𝓡 3) η → Continuous fun w : ℂ =>
        η (B.torus i (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, w) v'] := fun {η} hη => by
    have h1 := (Manifold.isSmoothForm_self_iff _).1 (hη.pullback (B.contMDiff_torus i))
    refine ((ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) (Matrix (Fin 2) (Fin 2) ℂ)
      (![(v' : ℝ × ℂ)])).continuous.comp (h1.continuous.comp
        ((continuous_const (y := t)).prodMk continuous_id))).congr fun w => ?_
    refine (Manifold.pullback_apply _ _ _ _).trans (congrArg _ ?_)
    funext k
    fin_cases k
    rfl
  have hF : ContDiff ℝ ∞ fun q => star (u (B.torus i q)) :=
    contMDiff_iff_contDiff.1 (hw.comp (B.contMDiff_torus i))
  have hline : Continuous fun w : ℂ => ((t, w) : ℝ × ℂ) := by fun_prop
  have huc : Continuous fun w : ℂ => u (B.torus i (t, w)) :=
    hu.continuous.comp ((B.contMDiff_torus i).continuous.comp hline)
  have hE : Continuous fun w : ℂ =>
      E (B.torus i (t, w)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, w) v') := by
    refine (((huc.mul (hcont hs)).mul huc.star).add (huc.mul
      (((hF.continuous_fderiv (by simp)).comp hline).clm_apply
        (continuous_const (y := (v' : ℝ × ℂ)))))).congr fun w => ?_
    exact (hpull _ _ _ (hT _)).symm
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (hcont hs') hE
    fun w hw => ?_) 0
  rcases B.exists_eq_chart_or_core hβ' (B.torus i (t, w)) with ⟨φ, z, hz, he⟩ | ⟨j, t', he⟩
  swap
  · exact absurd ((B.torus_eq_iff _ _ _ _ _ _).1 he).2.1.symm hw
  obtain ⟨v'', hv''⟩ := (B.bijective_mfderiv_chart hβ' (p := (φ, z)) hz).2
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, w) v')
  have key : ∀ (y : M), y = B.chart (φ, z) → ∀ w' : EuclideanSpace ℝ (Fin 3),
      (A' (B.chart (φ, z)) ![w'] = E (B.chart (φ, z)) w') → A' y ![w'] = E y w' := by
    rintro y rfl w' hw'
    exact hw'
  have hv3 : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart (φ, z) v'' : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, w) v' := hv''
  refine key _ he.symm _ ?_
  erw [← hv3]
  exact hchart (φ, z) hz v''

end Gauge.SeifertFlow

end
