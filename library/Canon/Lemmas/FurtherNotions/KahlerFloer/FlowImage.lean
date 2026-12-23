/-
Images of graded Lagrangian submanifolds under Hamiltonian flows of Kähler submanifolds.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.HamiltonianField
import Canon.Lemmas.FurtherProofs.SeidelSmith.GradedImages
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.AmbientHamiltonian

/-!
# Hamiltonian flows of Kähler submanifolds

On a compact subset of a Kähler submanifold a Hamiltonian flow is the restriction of a smooth flow
of the ambient space.  It carries compact graded exact Lagrangian submanifolds to such ones, with
the continued grading.

## Main results

* `FurtherNotions.KahlerFloer.exists_eqOn_flow`: the flow of the ambient space.
* `FurtherNotions.KahlerFloer.exists_isGradedLagrangian_flow`: images of Lagrangian submanifolds.
-/

open Set Function Topology Filter EmbeddedKahler SeidelSmith
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace FurtherNotions.KahlerFloer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} (hι : IsKahlerEmbedding (d := d) ι)
  {H : ℝ → E → ℝ} {Φ : ℝ → E → E} (hΦ : IsHamiltonianFlow (range ι) H Φ)
include hι hΦ

omit [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] hι in
/-- The flow keeps the submanifold. -/
theorem flow_mem {y : E} (hy : y ∈ range ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Φ s y ∈ range ι :=
  (hΦ.bijOn s hs).mapsTo hy

/-- The velocity of the flow is the Hamiltonian field. -/
theorem hasDerivWithinAt_flow (hH : ContDiff ℝ ∞ (uncurry H)) {X : ℝ × E → E}
    (hX : ∀ s, ∀ y ∈ range ι, X (s, y) ∈ tangent (range ι) y ∧
      ∀ w ∈ tangent (range ι) y, symplecticForm (X (s, y)) w = fderiv ℝ (H s) y w)
    {y : E} (hy : y ∈ range ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => Φ r y) (X (s, Φ s y)) (Icc 0 1) s := by
  obtain ⟨V, hV, hd, hw⟩ := hΦ.exists_velocity_of_contDiff hH hy hs
  have hsy := flow_mem hΦ hy hs
  obtain ⟨h1, h2⟩ := hX s _ hsy
  rwa [← eq_of_hamiltonian hι hsy hV h1 fun w hw' => (hw w hw').trans (h2 w hw').symm]

/-- The flow near the orbit of one point is that of a field of the ambient space that is cut off, so
it is continuous. -/
theorem continuousOn_flow : ContinuousOn (uncurry Φ) (Icc 0 1 ×ˢ range ι) := by
  obtain ⟨H, hH, hΦ⟩ := hΦ.exists_contDiff
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨X, hX, hXY⟩ := exists_hamiltonianField hι hH
  rintro ⟨s₀, y₀⟩ ⟨hs₀, hy₀⟩
  have hΦd : ∀ {y}, y ∈ range ι → ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => Φ r y) (X (s, Φ s y)) (Icc 0 1) s := fun hy s hs =>
    hasDerivWithinAt_flow hι hΦ hH hXY hy hs
  have hK : IsCompact ((fun s => Φ s y₀) '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn fun s hs => (hΦd hy₀ s hs).continuousWithinAt
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_cutoff isOpen_univ hK (subset_univ _)
  obtain ⟨N, hN, hKN, hN1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  have hχX : ContDiff ℝ ∞ fun q : ℝ × E => χ q.2 • X q := (hχ.comp contDiff_snd).smul hX
  obtain ⟨Θ, hΘ, hΘ0, hΘd, -⟩ := exists_evolution hχX hχc fun s y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy]
  have h1 : EqOn (fun s => Φ s y₀) (fun s => Θ 0 s y₀) (Icc 0 1) := by
    refine eqOn_of_isSolution isOpen_univ hχX.contDiffOn (fun s hs => ⟨trivial, ?_⟩)
      (fun s hs => ⟨trivial, (hΘd 0 s y₀).hasDerivWithinAt⟩) ?_
    · simp only [hN1 _ (hKN ⟨s, hs, rfl⟩), one_smul]
      exact hΦd hy₀ s hs
    · simp only [hΘ0, hΦ.map_zero y₀ hy₀]
  have h2 : ∀ᶠ y in 𝓝 y₀, ∀ s ∈ Icc (0 : ℝ) 1, Θ 0 s y ∈ N := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h3 : Continuous fun p : E × ℝ => Θ 0 p.2 p.1 :=
      hΘ.continuous.comp (by fun_prop : Continuous fun p : E × ℝ => ((0 : ℝ), p.2, p.1))
    exact h3.continuousAt.preimage_mem_nhds (hN.mem_nhds (by
      simp only [← h1 hs]
      exact hKN ⟨s, hs, rfl⟩))
  have h3 : ∀ᶠ y in 𝓝 y₀, y ∈ range ι → ∀ s ∈ Icc (0 : ℝ) 1, Φ s y = Θ 0 s y := by
    filter_upwards [h2] with y hy hyY
    refine eqOn_of_isSolution isOpen_univ hX.contDiffOn (fun s hs => ⟨trivial, hΦd hyY s hs⟩)
      (fun s hs => ⟨trivial, ?_⟩) ?_
    · have h4 := (hΘd 0 s y).hasDerivWithinAt (s := Icc 0 1)
      simpa only [hN1 _ (hy s hs), one_smul] using h4
    · rw [hΘ0, hΦ.map_zero y hyY]
  have h4 : Continuous fun p : ℝ × E => Θ 0 p.1 p.2 :=
    hΘ.continuous.comp (by fun_prop : Continuous fun p : ℝ × E => ((0 : ℝ), p.1, p.2))
  refine h4.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
    (h3.self_of_nhds hy₀ s₀ hs₀)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.eventually h3)] with p hp hp'
  exact hp' hp.2 p.1 hp.1

/-- **The flow of the ambient space.**  On a compact subset of the submanifold a Hamiltonian flow is
the restriction of a smooth evolution of the ambient space. -/
theorem exists_eqOn_flow {L : Set E} (hL : IsCompact L) (hLY : L ⊆ range ι) :
    ∃ Θ : ℝ → ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × ℝ × E => Θ p.1 p.2.1 p.2.2) ∧
      (∀ s y, Θ s s y = y) ∧ (∀ r s t y, Θ s t (Θ r s y) = Θ r t y) ∧
      ∀ y ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, Φ s y = Θ 0 s y := by
  obtain ⟨H, hH, hΦ⟩ := hΦ.exists_contDiff
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨X, hX, hXY⟩ := exists_hamiltonianField hι hH
  have hK : IsCompact (uncurry Φ '' Icc 0 1 ×ˢ L) := (isCompact_Icc.prod hL).image_of_continuousOn
    ((continuousOn_flow hι hΦ).mono (prod_mono_right hLY))
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_cutoff isOpen_univ hK (subset_univ _)
  have hχX : ContDiff ℝ ∞ fun q : ℝ × E => χ q.2 • X q := (hχ.comp contDiff_snd).smul hX
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘt⟩ := exists_evolution hχX hχc fun s y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy]
  refine ⟨Θ, hΘ, hΘ0, hΘt, fun y hy => ?_⟩
  refine eqOn_of_isSolution isOpen_univ hχX.contDiffOn (fun s hs => ⟨trivial, ?_⟩)
    (fun s hs => ⟨trivial, (hΘd 0 s y).hasDerivWithinAt⟩) ?_
  · have h1 : χ (Φ s y) = 1 := hχ1.self_of_nhdsSet _ ⟨(s, y), ⟨hs, hy⟩, rfl⟩
    simp only [h1, one_smul]
    exact hasDerivWithinAt_flow hι hΦ hH hXY (hLY hy) hs
  · rw [hΘ0, hΦ.map_zero y (hLY hy)]

/-- **Images of Lagrangian submanifolds.**  The time one map of a Hamiltonian flow carries a compact
graded exact Lagrangian submanifold to such a one, with the phases that the flow continues. -/
theorem exists_isGradedLagrangian_flow {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L : Set E} {θ a : E → ℝ}
    (hL : IsGradedLagrangian (range ι) η L θ) (hc : IsCompact L) (ha : ContinuousOn a L)
    (hp : ∀ y ∈ L, HasSquaredPhase (η (Φ 1 y)) (tangent (Φ 1 '' L) (Φ 1 y))
      (Circle.exp (2 * Real.pi * a y))) :
    IsCompact (Φ 1 '' L) ∧ ∃ θ', IsGradedLagrangian (range ι) η (Φ 1 '' L) θ' ∧
      ∀ y ∈ L, θ' (Φ 1 y) = a y := by
  obtain ⟨H, hH, hΦ⟩ := hΦ.exists_contDiff
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨Θ, hΘ, hΘ0, hΘt, hΦΘ⟩ := exists_eqOn_flow hι hΦ hc hL.1
  let u : E × ℝ → E := fun p => Θ 0 p.2 p.1
  let k : E × ℝ → ℝ := fun p => H p.2 (u p)
  have hu : ContDiff ℝ ∞ u := hΘ.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst))
  have hk : ContDiff ℝ ∞ k := hH.comp (contDiff_snd.prodMk hu)
  have hud := hu.differentiable (by simp)
  have hΘs : ∀ s t, ContDiff ℝ ∞ (Θ s t) := fun s t =>
    hΘ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hinv : ∀ y, Θ 1 0 (Θ 0 1 y) = y := fun y => by rw [hΘt, hΘ0]
  have himg : Θ 0 1 '' L = Φ 1 '' L := image_congr fun y hy => (hΦΘ y hy 1 h1).symm
  -- the primitive of the change of the Liouville form
  let g : E × ℝ → ℝ := fun p => (⟪u p, fderiv ℝ u p (0, 1)⟫_ℂ).im / 2 + k p
  have hg : ContDiff ℝ ∞ g := ((((imInner E).contDiff.comp hu).clm_apply
    ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).div_const 2).add hk
  let κ : E → ℝ := fun q => ∫ t in (0 : ℝ)..1, g (q, t)
  have hκ : ContDiff ℝ ∞ κ := contDiff_iff_contDiffAt.2 fun q =>
    FurtherTheory.Faithful.contDiffAt_integral fun t _ => hg.contDiffAt
  obtain ⟨k₁, hk₁, hkL⟩ := exists_contDiff_primitive hL hc.isClosed
  have huv : ∀ (q : E) (t : ℝ) (v : E), fderiv ℝ u (q, t) (v, 0) = fderiv ℝ (Θ 0 t) q v :=
    fun q t v => FurtherTheory.Faithful.fderiv_left (hud (q, t)) v
  have he : ∀ y ∈ L, ∀ v ∈ tangent L y,
      liouvilleForm (Θ 0 1 y) (fderiv ℝ (Θ 0 1) y v) = fderiv ℝ (k₁ + κ) y v := by
    intro y hy v hv
    have hyY := hL.1 hy
    have h2 := liouville_sub_eq_fderiv_integral (u := u) (k := k) (p := y) (w := v)
      (fun t _ => hu.contDiffAt) (fun t _ => hk.contDiffAt) fun t ht => by
        obtain ⟨V, hV, hd, hw⟩ := hΦ.exists_velocity_of_contDiff hH hyY ht
        -- the velocity
        have h3 : fderiv ℝ u (y, t) (0, 1) = V := by
          have hpath : HasDerivAt (fun r : ℝ => (y, r)) ((0 : E), (1 : ℝ)) t :=
            (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
          have h4 := ((hud (y, t)).hasFDerivAt.comp_hasDerivAt t hpath).hasDerivWithinAt
            (s := Icc 0 1)
          exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
            (h4.congr (fun r hr => hΦΘ y hy r hr) (hΦΘ y hy t ht)) hd
        -- moved tangent vectors are tangent
        have h4 : fderiv ℝ (Θ 0 t) y v ∈ tangent (range ι) (Φ t y) := by
          have h5 : HasFDerivWithinAt (Θ 0 t) (fderiv ℝ (Θ 0 t) y) L y :=
            ((hΘs 0 t).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
          have h6 : tangent L y ≤
              (tangent (range ι) (Φ t y)).comap (fderiv ℝ (Θ 0 t) y : E →ₗ[ℝ] E) := by
            refine Submodule.span_le.2 fun w hw => Submodule.subset_span ?_
            have h7 := h5.mapsTo_tangent_cone hw
            rw [← hΦΘ y hy t ht] at h7
            refine tangentConeAt_mono (image_subset_iff.2 fun z hz => ?_) h7
            rw [mem_preimage, ← hΦΘ z hz t ht]
            exact flow_mem hΦ (hL.1 hz) ht
          exact h6 hv
        have h5 : HasFDerivAt (fun q => k (q, t))
            ((fderiv ℝ (H t) (u (y, t))).comp (fderiv ℝ (Θ 0 t) y)) y :=
          ((hH.comp (contDiff_prodMk_right t)).differentiable (by simp) _).hasFDerivAt.comp y
            ((hΘs 0 t).differentiable (by simp) y).hasFDerivAt
        rw [h3, huv, FurtherTheory.Faithful.fderiv_left (hk.differentiable (by simp) (y, t)),
          h5.fderiv]
        have h6 := hw _ h4
        rw [hΦΘ y hy t ht] at h6
        exact h6
    have h0 : Θ 0 0 = id := funext fun q => hΘ0 0 q
    rw [huv, huv, h0, fderiv_id] at h2
    have h3 : u (y, 0) = y := hΘ0 0 y
    rw [h3] at h2
    rw [fderiv_add (hk₁.differentiable (by simp) y) (hκ.differentiable (by simp) y), add_apply,
      hkL y hy v hv]
    exact (sub_eq_iff_eq_add'.1 h2)
  have := isGradedLagrangian_image (Y := range ι) (η := η) (θ := a) hc hL.2.1 (hΘs 0 1) (hΘs 1 0)
    (fun y _ => hinv y) (fun y hy => by rw [← hΦΘ y hy 1 h1]; exact flow_mem hΦ (hL.1 hy) h1)
    (hk₁.add hκ) he ha fun y hy => by rw [himg, ← hΦΘ y hy 1 h1]; exact hp y hy
  rw [himg] at this
  exact ⟨himg ▸ hc.image (hΘs 0 1).continuous, _, this, fun y hy => by
    rw [comp_apply, hΦΘ y hy 1 h1, hinv y]⟩

end FurtherNotions.KahlerFloer
