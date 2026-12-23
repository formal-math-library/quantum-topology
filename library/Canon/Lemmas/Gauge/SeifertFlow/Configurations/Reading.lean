/-
Forms on a small Seifert manifold from forms on its chart.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.TorusForm
import Canon.Lemmas.Gauge.SeifertFlow.MatrixPair
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold3.SeifertBlocks.Coordinates

/-!
# Reading forms in a frame over the chart

A one-form with matrix values on a manifold with Seifert blocks has the form `D` in the frame `g`
over the chart if its pull-back is `g D g* - dg g*`. For a frame of the lines `n`, every periodic
smooth skew-Hermitian `D` that is a configuration of these lines near the cusps is the form in
this frame of exactly one smooth skew-Hermitian form on the manifold.

## Main definitions and results

* `Gauge.SeifertFlow.HasReading`: the relation.
* `Gauge.SeifertFlow.exists_hasReading`: existence.
* `Gauge.SeifertFlow.HasReading.unique`: uniqueness.
-/

open Set Metric Function Filter Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- A linear map as a form of degree one. -/
def oneForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (F →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ≃ₗᵢ[ℝ] (F [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := F)
    (F := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)

/-- The one-form `A` has the form `D` in the frame `g` over the chart. -/
def HasReading (B : Manifold3.SeifertBlocks o α β a b) (g : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (A : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → ∀ v : ℝ × ℂ,
    A (B.chart p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p v] = gaugeForm g D p v

/-- A form is smooth at the image of a point of a local parametrisation at which its pull-back is
smooth. -/
theorem contDiffWithinAt_formInChart_of_pullback {T : ℝ × ℂ → M} {p : ℝ × ℂ}
    (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T p)
    {A : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} (hG : ContDiffAt ℝ ∞ G p)
    (h : ∀ᶠ q in 𝓝 p, ∀ v : ℝ × ℂ,
      A (T q) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T q v] = G q v) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB (𝓡 3) (T p) A) (range (𝓡 3))
      (extChartAt (𝓡 3) (T p) (T p)) := by
  set S : M → ℝ × ℂ := ⇑hT.localInverse
  have hSp : S (T p) = p := hT.localInverse_left_inv hT.localInverse_mem_target
  have hsrc : hT.localInverse.source ∈ 𝓝 (T p) :=
    hT.localInverse.open_source.mem_nhds hT.localInverse_mem_source
  have hS : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ S (T p) :=
    hT.localInverse_contMDiffOn.contMDiffAt hsrc
  have hTev : ∀ᶠ q in 𝓝 p, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T q := by
    obtain ⟨Φ, hmem, heq⟩ := hT
    filter_upwards [Φ.open_source.mem_nhds hmem] with q hq
    exact ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hq)).congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem (Φ.open_source.mem_nhds hq))).mdifferentiableAt (by simp)
  have hev : ∀ᶠ y in 𝓝 (T p), T (S y) = y ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (S y) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) S y v) :
        EuclideanSpace ℝ (Fin 3)) = v := by
    filter_upwards [hsrc, eventually_mem_nhds_iff.2 hsrc,
      (show Tendsto S (𝓝 (T p)) (𝓝 p) by simpa [ContinuousAt, hSp] using
        hS.continuousAt).eventually hTev] with y hy hy' hTd
    refine ⟨hT.localInverse_right_inv hy, fun v => ?_⟩
    have hSd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) S y :=
      (hT.localInverse_contMDiffOn.contMDiffAt hy').mdifferentiableAt (by simp)
    have h3 := mfderiv_comp_apply y hTd hSd v
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := T ∘ S) (f := id)
      (Filter.eventually_of_mem hy' fun z hz => hT.localInverse_right_inv hz), mfderiv_id] at h3
    exact h3.symm
  let η : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun q => oneForm (G q)
  have ht : Tendsto S (𝓝 (T p)) (𝓝 p) := by simpa [ContinuousAt, hSp] using hS.continuousAt
  have heq : ∀ᶠ y in 𝓝 (T p), A y = Manifold.pullback (𝓡 3) 𝓘(ℝ, ℝ × ℂ) S η y := by
    filter_upwards [hev, ht.eventually h] with y ⟨hy, hd⟩ hq
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : ![w 0] = w := by funext k; fin_cases k; rfl
    have h2 := hq (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) S y (w 0))
    rw [hd (w 0)] at h2
    have key : ∀ z : M, z = y → ∀ u : Fin 1 → EuclideanSpace ℝ (Fin 3),
        (A z : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) u =
          (A y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) u := by
      rintro z rfl u
      rfl
    exact (congrArg (A y) hw).symm.trans ((key _ hy _).symm.trans h2)
  have hη : ContDiffAt ℝ ∞ η (S (T p)) := by
    rw [hSp]
    exact oneForm.contDiff.contDiffAt.comp p hG
  have hSev : ∀ᶠ y in 𝓝 (T p), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ S y := by
    filter_upwards [eventually_mem_nhds_iff.2 hsrc] with y hy
    exact hT.localInverse_contMDiffOn.contMDiffAt hy
  have hsmooth : ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB 𝓘(ℝ, ℝ × ℂ) (S (T p)) η) (range 𝓘(ℝ, ℝ × ℂ))
      (extChartAt 𝓘(ℝ, ℝ × ℂ) (S (T p)) (S (T p))) := by
    erw [Manifold.formInChart_modelSpace]
    exact hη.contDiffWithinAt
  have hloc := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := 𝓡 3)
    (η := A) (η' := Manifold.pullback (𝓡 3) 𝓘(ℝ, ℝ × ℂ) S η) (T p)
    (mem_extChartAt_target (T p)) (by rwa [extChartAt_to_inv])
  exact (Manifold.contDiffWithinAt_formInChart_pullback hSev hsmooth).congr_of_eventuallyEq hloc
    (hloc.self_of_nhdsWithin (mem_range_self _))

variable (B : Manifold3.SeifertBlocks o α β a b)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a periodic map is periodic. -/
theorem mfderiv_add_right {T : ℝ × ℂ → M} {p d : ℝ × ℂ}
    (hd : ∀ᶠ q in 𝓝 p, T (q + d) = T q)
    (hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (p + d)) (v : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (p + d) v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p v := by
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q => q + d) p :=
    (differentiableAt_id.add_const d).mdifferentiableAt
  have h := mfderiv_comp p hT hm
  have e : fderiv ℝ (fun q : ℝ × ℂ => q + d) p = ContinuousLinearMap.id ℝ (ℝ × ℂ) :=
    ((hasFDerivAt_id p).add_const d).fderiv
  erw [mfderiv_eq_fderiv, e] at h
  have e' : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T ∘ fun q => q + d) p = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p :=
    Filter.EventuallyEq.mfderiv_eq hd
  erw [e'] at h
  exact (congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) h).symm

/-- **Existence.** A periodic smooth skew-Hermitian form on the chart that is a configuration of
the lines of a frame near the cusps is the form in this frame of a smooth skew-Hermitian form. -/
theorem exists_hasReading (hβ : ∀ i, 1 ≤ β i) {n : Fin 3 → Fin 2 → ℤ}
    {g : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsPantsFrame α β a b n g) {c : Fin 2 → ℝ}
    {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hD : ContDiffOn ℝ ∞ D (univ ×ˢ {0, 1}ᶜ))
    (hper : ∀ φ z, z ∈ ({0, 1} : Set ℂ)ᶜ → D (φ + 2 * Real.pi, z) = D (φ, z))
    (hskew : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → ∀ v, star (D p v) = -D p v)
    (hcusp : ∀ i, ∃ s : ℝ, 0 < s ∧ ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ →
      cuspRadius i p.2 < s → D p = lineForm α β n c p) :
    ∃ A ∈ skewHermitianForms (𝓡 3) M, HasReading B g D A := by
  classical
  have hβ' : ∀ i, 0 < β i := fun i => lt_of_lt_of_le one_pos (hβ i)
  have hP : IsOpen ((univ : Set ℝ) ×ˢ ({0, 1} : Set ℂ)ᶜ) :=
    isOpen_univ.prod (((finite_singleton _).insert _).isClosed.isOpen_compl)
  have hG := contDiffOn_gaugeForm hP h.contDiffOn hD
  choose s hs hsD using hcusp
  choose r hr hr1 F hF hFskew hFeq using fun i => h.exists_torusForm hβ i (hs i) (hsD i)
  -- the differentials of the parametrisations
  have hchart : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ →
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ,
        ∀ v, L (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p v) = v := by
    intro p hp
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
      (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p).toLinearMap
      (LinearMap.ker_eq_bot.2 (B.bijective_mfderiv_chart hβ' hp).1)
    exact ⟨LinearMap.toContinuousLinearMap L, fun v => LinearMap.congr_fun hL v⟩
  have hcore : ∀ (i : Fin 3) (q : ℝ × ℂ),
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ,
        ∀ v, L (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) q v) = v := by
    intro i q
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
      (show ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) q).toLinearMap
      (LinearMap.ker_eq_bot.2 (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
        (B.preserves_torus i q)).1)
    exact ⟨LinearMap.toContinuousLinearMap L, fun v => LinearMap.congr_fun hL v⟩
  choose Lc hLc using hchart
  choose Lt hLt using hcore
  have hcov := B.exists_eq_chart_or_core hβ'
  let A : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    if hx : ∃ φ, ∃ z ∈ ({0, 1}ᶜ : Set ℂ), B.chart (φ, z) = x then
      oneForm ((gaugeForm g D (hx.choose, hx.choose_spec.choose)).comp
        (Lc (hx.choose, hx.choose_spec.choose) hx.choose_spec.choose_spec.1))
    else
      oneForm ((F ((hcov x).resolve_left hx).choose
          (((hcov x).resolve_left hx).choose_spec.choose, 0)).comp
        (Lt ((hcov x).resolve_left hx).choose (((hcov x).resolve_left hx).choose_spec.choose, 0)))
  -- periodicity of the moved form
  have hgperz : ∀ (k : ℤ) φ z, z ∈ ({0, 1} : Set ℂ)ᶜ →
      g (φ + k * (2 * Real.pi), z) = g (φ, z) ∧ D (φ + k * (2 * Real.pi), z) = D (φ, z) := by
    intro k φ z hz
    have h1 : Function.Periodic (fun φ => g (φ, z)) (2 * Real.pi) := fun φ => h.periodic φ z hz
    have h2 : Function.Periodic (fun φ => D (φ, z)) (2 * Real.pi) := fun φ => hper φ z hz
    exact ⟨h1.int_mul k φ, h2.int_mul k φ⟩
  have hchartval : HasReading B g D A := by
    intro p hp v
    have hx : ∃ φ, ∃ z ∈ ({0, 1}ᶜ : Set ℂ), B.chart (φ, z) = B.chart p :=
      ⟨p.1, p.2, hp, rfl⟩
    obtain ⟨hz', he⟩ := hx.choose_spec.choose_spec
    set φ' := hx.choose
    set z' := hx.choose_spec.choose
    obtain ⟨hzz, k, hk⟩ := (B.chart_eq_iff hβ' φ' p.1 hz' hp).1 he
    have hpd : p + ((k : ℝ) * (2 * Real.pi), 0) = (φ', z') :=
      Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp [hzz])
    have hnear : ∀ᶠ q in 𝓝 p, B.chart (q + ((k : ℝ) * (2 * Real.pi), 0)) = B.chart q := by
      filter_upwards [hP.mem_nhds ⟨mem_univ _, hp⟩] with q hq
      refine (B.chart_eq_iff hβ' _ _ ?_ hq.2).2 ⟨add_zero _, k, by simp⟩
      simpa using hq.2
    have hdiff : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart (φ', z') v : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p v := by
      rw [← hpd]
      refine mfderiv_add_right hnear ?_ v
      rw [hpd]
      exact (B.contMDiffAt_chart hβ' hz').mdifferentiableAt (by simp)
    have hgg : gaugeForm g D (φ', z') = gaugeForm g D p := by
      have hev : ∀ᶠ q in 𝓝 p, g (q + ((k : ℝ) * (2 * Real.pi), 0)) = g q := by
        filter_upwards [hP.mem_nhds ⟨mem_univ _, hp⟩] with q hq
        rw [show q + ((k : ℝ) * (2 * Real.pi), 0) = (q.1 + k * (2 * Real.pi), q.2) from
          Prod.ext rfl (add_zero _)]
        exact (hgperz k q.1 q.2 hq.2).1
      have hfd : fderiv ℝ g (φ', z') = fderiv ℝ g p := by
        rw [← hpd, ← fderiv_comp_add_right, Filter.EventuallyEq.fderiv_eq hev]
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [gaugeForm_apply, hfd]
      rw [← hpd, show p + ((k : ℝ) * (2 * Real.pi), 0) = (p.1 + k * (2 * Real.pi), p.2) from
        Prod.ext rfl (add_zero _), (hgperz k p.1 p.2 hp).1, (hgperz k p.1 p.2 hp).2]
    have hA : A (B.chart p) = oneForm ((gaugeForm g D (φ', z')).comp (Lc (φ', z') hz')) :=
      dif_pos hx
    rw [hA]
    change gaugeForm g D (φ', z') (Lc (φ', z') hz' (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p v)) = _
    erw [← hdiff, hLc, hgg]
  -- the solid tori off their cores
  have hoff : ∀ i (q : ℝ × ℂ), q.2 ≠ 0 → q.2 ∈ ball (0 : ℂ) (r i) → ∀ v : ℝ × ℂ,
      A (B.torus i q) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) q v] = F i q v := by
    intro i q hq0 hqr v
    obtain ⟨p, rfl⟩ := exists_torusPoint_eq hq0
    have hp : Real.exp p.2.re < r i := norm_torusPoint p ▸ mem_ball_zero_iff.1 hqr
    have hu : p.2.re ≤ 0 := (Real.exp_le_one_iff).1 (hp.le.trans (hr1 i))
    have hP' : (torusToChart α β a b i p).2 ∈ ({0, 1} : Set ℂ)ᶜ := by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact cusp_ne (Complex.exp_ne_zero _)
        (norm_torusCusp_lt hβ b i p.1 p.2.im le_rfl (hp.trans_le (hr1 i))) i
    obtain ⟨w, rfl⟩ : ∃ w, fderiv ℝ torusPoint p w = v := by
      refine ⟨(v.1, (Complex.exp p.2)⁻¹ * v.2), ?_⟩
      rw [(hasFDerivAt_torusPoint p).fderiv]
      exact Prod.ext rfl (mul_inv_cancel_left₀ (Complex.exp_ne_zero _) _)
    have hev : B.torus i ∘ torusPoint =ᶠ[𝓝 p] B.chart ∘ torusToChart α β a b i := by
      filter_upwards [(show Continuous fun q : ℝ × ℂ => Real.exp q.2.re by
        fun_prop).continuousAt.eventually_lt continuousAt_const hp] with q' hq'
      have hu' : q'.2.re ≤ 0 := (Real.exp_le_one_iff).1 (hq'.le.trans (hr1 i))
      have := B.torus_eq_chart hβ' i q'.1 hu' q'.2.im
      rwa [Complex.re_add_im] at this
    have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (torusPoint p) :=
      (B.contMDiff_torus i).mdifferentiableAt (by simp)
    have hCd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart (torusToChart α β a b i p) :=
      (B.contMDiffAt_chart hβ' hP').mdifferentiableAt (by simp)
    have h1 := mfderiv_comp p hTd
      (hasFDerivAt_torusPoint p).differentiableAt.mdifferentiableAt
    have h2 := mfderiv_comp p hCd
      (hasFDerivAt_torusToChart i p).differentiableAt.mdifferentiableAt
    rw [hev.mfderiv_eq, h2, mfderiv_eq_fderiv, mfderiv_eq_fderiv] at h1
    have h3 : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart (torusToChart α β a b i p)
        (fderiv ℝ (torusToChart α β a b i) p w) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (torusPoint p) (fderiv ℝ torusPoint p w) :=
      congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L w) h1
    have hx : B.torus i (torusPoint p) = B.chart (torusToChart α β a b i p) := hev.eq_of_nhds
    have h4 := hchartval _ hP' (fderiv ℝ (torusToChart α β a b i) p w)
    rw [h3] at h4
    have key : ∀ z : M, z = B.chart (torusToChart α β a b i p) →
        ∀ u : Fin 1 → EuclideanSpace ℝ (Fin 3),
        (A z : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) u =
          (A (B.chart (torusToChart α β a b i p)) :
            EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) u := by
      rintro z rfl u
      rfl
    refine (key _ hx _).trans (h4.trans ?_)
    exact congrArg (fun L : ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L w) (hFeq i p hp)
  have htrans : ∀ i (k : ℤ) (q : ℝ × ℂ) (v : ℝ × ℂ),
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (q + ((k : ℝ) * (2 * Real.pi), 0)) v :
        EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) q v := fun i k q v =>
    mfderiv_add_right (.of_forall fun q' => (B.torus_eq_iff _ _ _ _ _ _).2
      ⟨rfl, add_zero _, k, by simp⟩) ((B.contMDiff_torus i).mdifferentiableAt (by simp)) v
  have hFc : ∀ i (q : ℝ × ℂ), q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) (r i) →
      ContDiffAt ℝ ∞ (F i) q := fun i q hq =>
    (hF i).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hq)
  have hFper : ∀ i (k : ℤ) (t : ℝ) (v : ℝ × ℂ),
      F i (t + k * (2 * Real.pi), 0) v = F i (t, 0) v := by
    intro i k t v
    have hline : ∀ t' : ℝ, Tendsto (fun w : ℂ => F i (t', w) v) (𝓝[≠] 0) (𝓝 (F i (t', 0) v)) :=
      fun t' => Tendsto.mono_left (ContinuousAt.tendsto (f := fun w : ℂ => F i (t', w) v) <|
        ((hFc i (t', 0) ⟨mem_univ _, mem_ball_self (hr i)⟩).continuousAt.comp'
          (by fun_prop)).clm_apply continuousAt_const) nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hline _) ((hline t).congr' ?_)
    filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) (hr i))] with w hw
    rw [← hoff i (t, w) hw.1 hw.2, ← hoff i (t + k * (2 * Real.pi), w) hw.1 hw.2]
    have hpt : B.torus i (t + k * (2 * Real.pi), w) = B.torus i (t, w) :=
      (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, k, by ring⟩
    have hd := htrans i k (t, w) v
    simp only [Prod.mk_add_mk] at hd
    have key : ∀ z : M, z = B.torus i (t, w) → ∀ u : EuclideanSpace ℝ (Fin 3),
        (A z : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ![u] =
          (A (B.torus i (t, w)) :
            EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ![u] := by
      rintro z rfl u
      rfl
    have hd' : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t + k * (2 * Real.pi), w) v :
        EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, w) v := by
      rw [add_zero] at hd
      exact hd
    exact ((key _ hpt _).trans (congrArg (fun u : EuclideanSpace ℝ (Fin 3) =>
      (A (B.torus i (t, w)) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ]
        Matrix (Fin 2) (Fin 2) ℂ) ![u]) hd')).symm
  -- the cores
  have htorus : ∀ i (q : ℝ × ℂ), q.2 ∈ ball (0 : ℂ) (r i) → ∀ v : ℝ × ℂ,
      A (B.torus i q) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) q v] = F i q v := by
    intro i q hqr v
    rcases ne_or_eq q.2 0 with hq0 | hq0
    · exact hoff i q hq0 hqr v
    obtain ⟨t, w⟩ := q
    simp only at hq0
    subst hq0
    have hx : ¬ ∃ φ, ∃ z ∈ ({0, 1}ᶜ : Set ℂ), B.chart (φ, z) = B.torus i (t, 0) :=
      fun ⟨φ, z, hz, he⟩ => B.torus_zero_ne_chart hβ' i t φ hz he.symm
    set i' := ((hcov (B.torus i (t, 0))).resolve_left hx).choose
    set t' := ((hcov (B.torus i (t, 0))).resolve_left hx).choose_spec.choose
    have hA : A (B.torus i (t, 0)) = oneForm ((F i' (t', 0)).comp (Lt i' (t', 0))) := dif_neg hx
    obtain ⟨hi, -, k, hk⟩ := (B.torus_eq_iff i' i t' t 0 0).1
      ((hcov (B.torus i (t, 0))).resolve_left hx).choose_spec.choose_spec
    clear_value i' t'
    subst hi
    have ht : t' = t + k * (2 * Real.pi) := by linarith
    have hd : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i') (t', 0) v : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i') (t, 0) v := by
      have h' := htrans i' k (t, 0) v
      rw [show ((t, (0 : ℂ)) : ℝ × ℂ) + ((k : ℝ) * (2 * Real.pi), 0) = (t', 0) from
        Prod.ext ht.symm (add_zero _)] at h'
      exact h'
    rw [hA]
    change F i' (t', 0) (Lt i' (t', 0) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i') (t, 0) v)) = _
    erw [← hd, hLt]
    rw [ht, hFper]
  refine ⟨A, ⟨Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_, fun x u => ?_⟩,
    hchartval⟩
  · rcases hcov x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · refine contDiffWithinAt_formInChart_of_pullback (B.isLocalDiffeomorphAt_chart hβ' hz)
        (hG.contDiffAt (hP.mem_nhds ⟨mem_univ _, hz⟩)) ?_
      filter_upwards [hP.mem_nhds (mk_mem_prod (mem_univ φ) hz)] with q hq v
      exact hchartval q hq.2 v
    · refine contDiffWithinAt_formInChart_of_pullback (B.isLocalDiffeomorph_torus i (t, 0))
        (hFc i (t, 0) ⟨mem_univ _, mem_ball_self (hr i)⟩) ?_
      filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
        (mk_mem_prod (mem_univ t) (mem_ball_self (x := (0 : ℂ)) (hr i)))] with q hq v
      exact htorus i q hq.2 v
  · have hu : ![u 0] = u := by funext k; fin_cases k; rfl
    rw [← Matrix.star_eq_conjTranspose, ← hu]
    rcases hcov x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · obtain ⟨v, hv⟩ := (B.bijective_mfderiv_chart hβ' (p := (φ, z)) hz).2 (u 0)
      rw [← hv]
      erw [hchartval (φ, z) hz]
      refine star_gaugeForm ((h.contDiffOn.contDiffAt
        (hP.mem_nhds ⟨mem_univ _, hz⟩)).differentiableAt (by simp)) ?_ v (hskew _ hz v)
      filter_upwards [hP.mem_nhds (mk_mem_prod (mem_univ φ) hz)] with q hq
      exact Matrix.mem_unitaryGroup_iff.1 (h.mem_unitaryGroup q.1 q.2 hq.2)
    · obtain ⟨v, hv⟩ := (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
        (B.preserves_torus i (t, 0))).2 (u 0)
      rw [← hv]
      erw [htorus i (t, 0) (mem_ball_self (hr i))]
      exact hFskew i _ ⟨mem_univ _, mem_ball_self (hr i)⟩ v

/-- **Uniqueness.** A smooth form is determined by its form in a frame over the chart. -/
theorem HasReading.unique {B : Manifold3.SeifertBlocks o α β a b} (hβ : ∀ i, 1 ≤ β i)
    {g : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    {A A' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hA : HasReading B g D A) (hA' : HasReading B g D A') (hs : Manifold.IsSmoothForm (𝓡 3) A)
    (hs' : Manifold.IsSmoothForm (𝓡 3) A') : A = A' := by
  have hβ' : ∀ i, 0 < β i := fun i => lt_of_lt_of_le one_pos (hβ i)
  funext x
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hu : ![u 0] = u := by funext k; fin_cases k; rfl
  rw [← hu]
  rcases B.exists_eq_chart_or_core hβ' x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · obtain ⟨v, hv⟩ := (B.bijective_mfderiv_chart hβ' (p := (φ, z)) hz).2 (u 0)
    rw [← hv]
    exact (hA (φ, z) hz v).trans (hA' (φ, z) hz v).symm
  obtain ⟨v, hv⟩ := (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
    (B.preserves_torus i (t, 0))).2 (u 0)
  rw [← hv]
  have hcont : ∀ {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ},
      Manifold.IsSmoothForm (𝓡 3) η → Continuous fun w : ℂ =>
        η (B.torus i (t, w)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, w) v] := fun {η} hη => by
    have h1 := (Manifold.isSmoothForm_self_iff _).1 (hη.pullback (B.contMDiff_torus i))
    refine ((ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) (Matrix (Fin 2) (Fin 2) ℂ)
      (![(v : ℝ × ℂ)])).continuous.comp (h1.continuous.comp
        ((continuous_const (y := t)).prodMk continuous_id))).congr fun w => ?_
    refine (Manifold.pullback_apply _ _ _ _).trans (congrArg _ ?_)
    funext k
    fin_cases k
    rfl
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (hcont hs) (hcont hs')
    fun w hw => ?_) 0
  obtain ⟨p, hp⟩ := exists_torusPoint_eq (q := (t, w)) hw
  obtain ⟨φ, z, hz, he⟩ : ∃ φ, ∃ z ∈ ({0, 1}ᶜ : Set ℂ), B.chart (φ, z) = B.torus i (t, w) := by
    rcases B.exists_eq_chart_or_core hβ' (B.torus i (t, w)) with h | ⟨j, t', h⟩
    · exact h
    · exact absurd ((B.torus_eq_iff _ _ _ _ _ _).1 h).2.1.symm hw
  obtain ⟨v', hv'⟩ := (B.bijective_mfderiv_chart hβ' (p := (φ, z)) hz).2
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, w) v)
  have key : ∀ (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
      (y : M), y = B.chart (φ, z) → ∀ u' : EuclideanSpace ℝ (Fin 3),
      (η y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ![u'] =
        (η (B.chart (φ, z)) :
          EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ![u'] := by
    rintro η y rfl u'
    rfl
  refine (key A _ he.symm _).trans (Eq.trans ?_ (key A' _ he.symm _).symm)
  have hv'' : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart (φ, z) v' : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t, w) v := hv'
  erw [← hv'']
  exact (hA (φ, z) hz v').trans (hA' (φ, z) hz v').symm

end Gauge.SeifertFlow

end
