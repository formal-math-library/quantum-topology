/-
Smooth forms from their readings on the blocks.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Reading
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.TorusForm
import Canon.Lemmas.Gauge.TwistedSignature.Basic

/-!
# Forms from readings on the blocks

A smooth periodic form on the chart which, carried to the solid tori, extends smoothly over every
point of the cores is the reading of a smooth form on the manifold.

## Main results

* `Gauge.SeifertFlow.exists_form_of_blocks`: forms of any degree.
* `Gauge.SeifertFlow.exists_valuedForm_zero_of_blocks`,
  `Gauge.SeifertFlow.exists_valuedForm_one_of_blocks`: functions and one-forms.
-/

open Set Function Filter Topology Manifold3.SeifertBlocks
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

include hβ in
/-- Near a core the torus in its parameters is the chart in the parameters of the cusp. -/
theorem exists_eq_chart_of_torusPoint (i : Fin 3) {s : ℝ × ℂ} (hs : s.2.re < 0) :
    (torusToChart α β a b i s).2 ∈ ({0, 1}ᶜ : Set ℂ) ∧
      B.torus i (torusPoint s) = B.chart (torusToChart α β a b i s) ∧
      ∀ v : ℝ × ℂ,
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (torusPoint s) (fderiv ℝ torusPoint s v) :
            EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart (torusToChart α β a b i s)
            (fderiv ℝ (torusToChart α β a b i) s v) := by
  have hn : ‖torusCusp β b i s.1 s.2.re s.2.im‖ < 1 :=
    norm_torusCusp_lt (fun j => hβ j) b i s.1 s.2.im le_rfl (Real.exp_lt_one_iff.2 hs)
  have hP : (torusToChart α β a b i s).2 ∈ ({0, 1}ᶜ : Set ℂ) := by
    simpa [torusToChart, torusCusp] using
      Manifold3.SeifertBlocks.cusp_ne (Complex.exp_ne_zero _) hn i
  have hev : B.torus i ∘ torusPoint =ᶠ[𝓝 s] B.chart ∘ torusToChart α β a b i := by
    filter_upwards [(Complex.continuous_re.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const hs] with q hq
    have := B.torus_eq_chart hβ i q.1 (le_of_lt hq) q.2.im
    rwa [comp_apply, Complex.re_add_im] at this
  have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (torusPoint s) :=
    (B.contMDiff_torus i).mdifferentiableAt (by simp)
  have hCd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart (torusToChart α β a b i s) :=
    (B.contMDiffAt_chart hβ hP).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp s hTd (hasFDerivAt_torusPoint s).differentiableAt.mdifferentiableAt
  have h2 := mfderiv_comp s hCd
    (hasFDerivAt_torusToChart i s).differentiableAt.mdifferentiableAt
  rw [hev.mfderiv_eq, h2, mfderiv_eq_fderiv, mfderiv_eq_fderiv] at h1
  exact ⟨hP, hev.eq_of_nhds, fun v =>
    (congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) h1).symm⟩

include hβ in
/-- **Forms from readings on the blocks.** A smooth periodic form on the chart that extends
smoothly to every point of the cores is the pull-back of a smooth form. -/
theorem exists_form_of_blocks {k : ℕ} (G : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin k]→L[ℝ] W)
    (hG : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ContDiffAt ℝ ∞ G p)
    (hper : ∀ φ z, z ∈ ({0, 1}ᶜ : Set ℂ) → G (φ + 2 * Real.pi, z) = G (φ, z))
    (hcore : ∀ i t, ∃ T : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin k]→L[ℝ] W, ContDiffAt ℝ ∞ T (t, 0) ∧
      ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℂ), ∀ s, torusPoint s = q → ∀ v : Fin k → ℝ × ℂ,
        T q (fun j => fderiv ℝ torusPoint s (v j)) =
          G (torusToChart α β a b i s) (fun j => fderiv ℝ (torusToChart α β a b i) s (v j))) :
    ∃ η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W, Manifold.IsSmoothForm (𝓡 3) η ∧
      ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
        Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart η p = G p := by
  choose T hT hTev using hcore
  obtain ⟨V, hV⟩ : ∃ V : Option (Fin 3) × (ℝ × ℂ) → (ℝ × ℂ) [⋀^Fin k]→L[ℝ] W,
      V = fun q => q.1.elim (G q.2) fun i => T i q.2.1 q.2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] W, η = fun x =>
      show EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] W from
        (V (B.blockSource x)).compContinuousLinearMap (B.coframe x) := ⟨_, rfl⟩
  -- the chart
  have hchart : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart η p = G p := by
    intro p hp
    obtain ⟨⟨φ, hs⟩, hc⟩ := B.exists_blockSource_chart hβ hp
    have hx : ∃ q : ℝ × ℂ, q.2 ∈ ({0, 1}ᶜ : Set ℂ) ∧ B.chart q = B.chart p := ⟨p, hp, rfl⟩
    have he : B.chart (φ, p.2) = B.chart p := by
      have h := hs
      rw [blockSource, dif_pos hx] at h
      have h2 : hx.choose = (φ, p.2) := (Prod.ext_iff.1 h).2
      rw [← h2]
      exact hx.choose_spec.2
    obtain ⟨-, n, hn⟩ := (B.chart_eq_iff hβ φ p.1 hp hp).1 he
    have hGp : G (φ, p.2) = G p := by
      have h : Periodic (fun φ => G (φ, p.2)) (2 * Real.pi) := fun φ => hper φ p.2 hp
      rw [show φ = p.1 + n * (2 * Real.pi) by linarith]
      exact h.int_mul n p.1
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply, hη]
    change V (B.blockSource (B.chart p))
      (fun j => B.coframe (B.chart p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p (v j))) = _
    rw [hs, hV]
    simp only [Option.elim_none, hGp]
    exact congrArg (G p) (funext fun j => hc (v j))
  -- the solid tori off the cores
  have hoff : ∀ i t, ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℂ), q.2 ≠ 0 →
      Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) η q = T i t q := by
    intro i t
    filter_upwards [hTev i t, eventually_norm_lt t] with q hq hq' hq0
    obtain ⟨s, rfl⟩ := exists_torusPoint_eq hq0
    have hs : s.2.re < 0 := Real.exp_lt_one_iff.1
      (by rw [← norm_torusPoint]; linarith)
    obtain ⟨hP, hx, hd⟩ := exists_eq_chart_of_torusPoint B hβ i hs
    refine ContinuousAlternatingMap.ext fun u => ?_
    obtain ⟨v, rfl⟩ : ∃ v : Fin k → ℝ × ℂ, (fun j => fderiv ℝ torusPoint s (v j)) = u := by
      refine ⟨fun j => ((u j).1, (Complex.exp s.2)⁻¹ * (u j).2), funext fun j => ?_⟩
      rw [(hasFDerivAt_torusPoint s).fderiv]
      exact Prod.ext rfl (mul_inv_cancel_left₀ (Complex.exp_ne_zero _) _)
    refine Eq.trans ?_ (hq s rfl v).symm
    rw [← hchart _ hP]
    have key : ∀ z y : M, z = y → ∀ w : Fin k → EuclideanSpace ℝ (Fin 3),
        (η z : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] W) w =
          (η y : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] W) w := by
      rintro z _ rfl w
      rfl
    exact (key _ _ hx _).trans (congrArg (η (B.chart (torusToChart α β a b i s)))
      (funext fun j => hd (v j)))
  -- the cores
  have hcores : ∀ i t, ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℂ),
      Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) η q = T i t q := by
    intro i t
    filter_upwards [(hoff i t).eventually_nhds, ((hT i t).of_le (m := 1) (by simp)).eventually
      (by simp)] with q hq hqT
    rcases ne_or_eq q.2 0 with h0 | h0
    · exact hq.self_of_nhds h0
    obtain ⟨t₁, rfl⟩ : ∃ t₁, q = ((t₁, 0) : ℝ × ℂ) := ⟨q.1, Prod.ext rfl h0⟩
    obtain ⟨⟨t', hs⟩, hc⟩ := B.exists_blockSource_core hβ i t₁
    have hne : ¬∃ q : ℝ × ℂ, q.2 ∈ ({0, 1}ᶜ : Set ℂ) ∧ B.chart q = B.torus i (t₁, 0) :=
      fun ⟨q, hq, he⟩ => B.torus_zero_ne_chart hβ i t₁ q.1 hq he.symm
    have hx : ∃ q : Fin 3 × ℝ, B.torus q.1 (q.2, 0) = B.torus i (t₁, 0) := ⟨(i, t₁), rfl⟩
    have he : B.torus i (t', 0) = B.torus i (t₁, 0) := by
      have h := hs
      rw [blockSource, dif_neg hne, dif_pos hx] at h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      have h' := hx.choose_spec
      rw [h.1, h.2.1] at h'
      exact h'
    obtain ⟨-, -, n, hn⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 he
    set d : ℝ × ℂ := ((n : ℝ) * (2 * Real.pi), 0) with hd
    have hsh : ((t₁, 0) : ℝ × ℂ) + d = (t', 0) :=
      Prod.ext (by simp only [hd, Prod.fst_add]; linarith) (by simp [hd])
    have htor : ∀ q : ℝ × ℂ, B.torus i (q + d) = B.torus i q := fun q =>
      (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, by simp [hd], n, by simp [hd]⟩
    have hpull : ∀ q : ℝ × ℂ, Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) η (q + d) =
        Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) η q := fun q => by
      refine ContinuousAlternatingMap.ext fun u => ?_
      have hm : ∀ v : ℝ × ℂ,
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (q + d) v : EuclideanSpace ℝ (Fin 3)) =
            mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) q v := by
        have hm' : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q => q + d) q
            (ContinuousLinearMap.id ℝ (ℝ × ℂ)) :=
          ((hasFDerivAt_id q).add_const d).hasMFDerivAt
        have h := mfderiv_comp q ((B.contMDiff_torus i).mdifferentiableAt (by simp) :
          MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (q + d)) hm'.mdifferentiableAt
        rw [show B.torus i ∘ (fun q => q + d) = B.torus i from funext htor, hm'.mfderiv] at h
        exact fun v =>
          (congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) h).symm
      have key : ∀ z y : M, z = y → ∀ w : Fin k → EuclideanSpace ℝ (Fin 3),
          (η z : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] W) w =
            (η y : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] W) w := by
        rintro z _ rfl w
        rfl
      exact (key _ _ (htor q) _).trans (congrArg (η (B.torus i q)) (funext fun j => hm (u j)))
    have hval : T i t' (t', 0) = T i t (t₁, 0) := by
      have : (𝓝[{p : ℝ × ℂ | p.2 ≠ 0}] ((t₁, 0) : ℝ × ℂ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (by
          rw [show {p : ℝ × ℂ | p.2 ≠ 0} = (univ : Set ℝ) ×ˢ {(0 : ℂ)}ᶜ by ext; simp,
            closure_prod_eq, closure_univ, closure_compl_singleton]
          exact ⟨mem_univ _, mem_univ _⟩)
      have hlim : Tendsto (fun q => T i t' (q + d)) (𝓝[{p : ℝ × ℂ | p.2 ≠ 0}] (t₁, 0))
          (𝓝 (T i t' (t', 0))) := by
        refine ((hT i t').continuousAt.tendsto.comp ?_).mono_left nhdsWithin_le_nhds
        exact hsh ▸ (continuous_id.add continuous_const).tendsto _
      refine tendsto_nhds_unique hlim
        ((hqT.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      have h' : ∀ᶠ q in 𝓝 ((t₁, 0) : ℝ × ℂ), (q + d).2 ≠ 0 →
          Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) η (q + d) = T i t' (q + d) :=
        (hsh ▸ (continuous_id.add continuous_const).tendsto _ :
          Tendsto (fun q : ℝ × ℂ => q + d) (𝓝 (t₁, 0)) (𝓝 (t', 0))).eventually (hoff i t')
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hq, nhdsWithin_le_nhds h']
        with r hr hr1 hr2
      rw [← hr1 hr, ← hr2 (by simpa [hd] using hr), hpull]
    refine ContinuousAlternatingMap.ext fun u => ?_
    rw [Manifold.pullback_apply, hη]
    change V (B.blockSource (B.torus i (t₁, 0)))
      (fun j => B.coframe (B.torus i (t₁, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) (t₁, 0) (u j))) = _
    rw [hs, hV]
    simp only [Option.elim_some, hval]
    exact congrArg (T i t (t₁, 0)) (funext fun j => hc (u j))
  refine ⟨η, Manifold.isSmoothForm_of_forall_contDiffWithinAt
    (B.forall_blocks hβ (fun p hp => ?_) fun i t => ?_), hchart⟩
  · exact Manifold.contDiffWithinAt_formInChart_of_pullback (B.isLocalDiffeomorphAt_chart hβ hp)
      (hG p hp) (eventually_of_mem
        (((toFinite _).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hp) hchart)
  · exact Manifold.contDiffWithinAt_formInChart_of_pullback (B.isLocalDiffeomorph_torus i (t, 0))
      (hT i t) (hcores i t)

include hβ in
/-- **Functions from readings on the blocks.** -/
theorem exists_valuedForm_zero_of_blocks (g : ℝ × ℂ → W)
    (hg : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ContDiffAt ℝ ∞ g p)
    (hper : ∀ φ z, z ∈ ({0, 1}ᶜ : Set ℂ) → g (φ + 2 * Real.pi, z) = g (φ, z))
    (hcore : ∀ i t, ∃ T : ℝ × ℂ → W, ContDiffAt ℝ ∞ T (t, 0) ∧
      ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℂ), ∀ s, torusPoint s = q →
        T q = g (torusToChart α β a b i s)) :
    ∃ h : valuedForms (𝓡 3) M W 0, ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) →
      chartFunction B h.1 p = g p := by
  let c := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ℝ × ℂ) W (Fin 0)
  obtain ⟨η, hη, heq⟩ := exists_form_of_blocks B hβ (fun p => c (g p))
    (fun p hp => c.contDiff.contDiffAt.comp p (hg p hp))
    (fun φ z hz => congrArg c (hper φ z hz)) fun i t => by
      obtain ⟨T, hT, hev⟩ := hcore i t
      refine ⟨fun q => c (T q), c.contDiff.contDiffAt.comp _ hT, ?_⟩
      filter_upwards [hev] with q hq s hs v
      exact hq s hs
  refine ⟨⟨η, hη⟩, fun p hp => ?_⟩
  rw [← pullback_chart_zero, heq p hp]
  rfl

include hβ in
/-- **One-forms from readings on the blocks.** -/
theorem exists_valuedForm_one_of_blocks (G : ℝ × ℂ → ℝ × ℂ →L[ℝ] W)
    (hG : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ContDiffAt ℝ ∞ G p)
    (hper : ∀ φ z, z ∈ ({0, 1}ᶜ : Set ℂ) → G (φ + 2 * Real.pi, z) = G (φ, z))
    (hcore : ∀ i t, ∃ T : ℝ × ℂ → ℝ × ℂ →L[ℝ] W, ContDiffAt ℝ ∞ T (t, 0) ∧
      ∀ᶠ q in 𝓝 ((t, 0) : ℝ × ℂ), ∀ s, torusPoint s = q → ∀ v : ℝ × ℂ,
        T q (fderiv ℝ torusPoint s v) =
          G (torusToChart α β a b i s) (fderiv ℝ (torusToChart α β a b i) s v)) :
    ∃ η : valuedForms (𝓡 3) M W 1, ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → ∀ v : ℝ × ℂ,
      chartValue B η.1 v p = G p v := by
  let c := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℂ) (F := W) (0 : Fin 1)
  obtain ⟨η, hη, heq⟩ := exists_form_of_blocks B hβ (fun p => c (G p))
    (fun p hp => c.contDiff.contDiffAt.comp p (hG p hp))
    (fun φ z hz => congrArg c (hper φ z hz)) fun i t => by
      obtain ⟨T, hT, hev⟩ := hcore i t
      refine ⟨fun q => c (T q), c.contDiff.contDiffAt.comp _ hT, ?_⟩
      filter_upwards [hev] with q hq s hs v
      exact hq s hs (v 0)
  refine ⟨⟨η, hη⟩, fun p hp v => ?_⟩
  rw [← pullback_chart_one, heq p hp]
  rfl

end Gauge.SeifertFlow

end
