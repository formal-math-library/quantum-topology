/-
Strips of a page that cross a curve at the same points are made equal there.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LineGerm
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageHomogeneity

/-!
# Matching strips

Two families of strips of a page cross a curve at the same points, along the same line and in the
same direction.  Near a crossing, the one strip is the other one after a change of coordinates of
the plane that keeps the line; so an isotopy inside the pages with support near the crossings, which
keeps the curve, carries the one to the other.

## Main results

* `FurtherProofs.ContactClass.exists_pageReader`: coordinates of a page near a point, as functions
  on the manifold.
* `FurtherProofs.ContactClass.exists_isotopy_strip_eq`: the isotopy.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {B : Set M} {π : M → ℂ}

/-- **Coordinates of a page**: near a point of the page of angle `π` two functions separate the
points of the page, and with the angle they separate the tangent vectors. -/
theorem exists_pageReader (hB : IsClosed B)
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {x : M} (hx : x ∉ B) (hπ : π x = -1) :
    ∃ (ρ : M → ℝ × ℝ) (U : Set M), IsOpen U ∧ x ∈ U ∧ U ⊆ Bᶜ ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ ρ U ∧ InjOn ρ (U ∩ {y | π y = -1}) ∧
        ∀ y ∈ U, ∀ v : TangentSpace (𝓡 3) y, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π y v = 0 →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ρ y v = 0 → v = 0 := by
  have hs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (π x).im) Bᶜ := fun x hx =>
    (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x (hsm x hx).1).contMDiffWithinAt
  obtain ⟨φ, hφ, hxφ, hφU, hφ0⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero
    hB.isOpen_compl hx hs (mfderiv_im_ne_zero ((hsm x hx).1.mdifferentiableAt (by simp))
      (eventually_of_mem (hB.isOpen_compl.mem_nhds hx) fun y hy => (hsm y hy).2.1)
        (hsm x hx).2.2 hπ)
  have hφs := contMDiffOn_of_mem_maximalAtlas hφ
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))
  refine ⟨P ∘ φ, φ.source, φ.open_source, hxφ, hφU, P.contMDiff.comp_contMDiffOn hφs, ?_, ?_⟩
  · rintro y ⟨hy, hy1⟩ z ⟨hz, hz1⟩ h
    refine φ.injOn hy hz (PiLp.ext fun i => ?_)
    fin_cases i
    · exact (hφ0 y hy).trans ((by rw [hy1, hz1] : (π y).im = (π z).im).trans (hφ0 z hz).symm)
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro y hy v hv1 hv2
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) φ y :=
      (hφs.contMDiffAt (φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    refine OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
      ⟨hφs.mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩ hy ?_
    rw [map_zero]
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), w = mfderiv (𝓡 3) (𝓡 3) φ y v := ⟨_, rfl⟩
    have h1 : P w = 0 := by
      have h := mfderiv_comp_apply (g := P) (f := φ) y P.mdifferentiableAt hd v
      rw [P.mfderiv_eq] at h
      rw [hw]
      exact h.symm.trans hv2
    have h2 : w 0 = 0 := by
      have h := mfderiv_comp_apply (g := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (f := φ) y
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).mdifferentiableAt hd v
      have h3 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) ∘ φ =ᶠ[𝓝 y] Complex.imCLM ∘ π :=
        eventually_of_mem (φ.open_source.mem_nhds hy) hφ0
      have h4 := mfderiv_comp_apply (g := Complex.imCLM) (f := π) y
        Complex.imCLM.mdifferentiableAt ((hsm y (hφU hy)).1.mdifferentiableAt (by simp)) v
      rw [hv1, map_zero] at h4
      rw [ContinuousLinearMap.mfderiv_eq] at h
      rw [hw]
      exact h.symm.trans ((DFunLike.congr_fun h3.mfderiv_eq v).trans h4)
    refine hw.symm.trans (PiLp.ext fun i => ?_)
    fin_cases i
    · exact h2
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1

variable [T2Space M] [CompactSpace M]

/-- One crossing. -/
private theorem exists_isotopy_germ_eq (hB : IsClosed B)
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {F f : ℝ × ℝ → M}
    (hF : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p) ∧ π (F p) = -1 ∧ F p ∉ B)
    (hf : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p) ∧ π (f p) = -1 ∧ f p ∉ B) {β : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hβ : HasDerivAt β b 0) (hβ0 : β 0 = 0)
    (hline : ∀ᶠ u : ℝ in 𝓝 0, F (1 / 2, u) = f (1 / 2, β u))
    (hdir : ∃ a c : ℝ, 0 < a ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F (1 / 2, 0) ((1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (1 / 2, 0) (a, c))
    {Γ : Set M} (hΓ : ∃ r > 0, (∀ u ∈ Ioo (-r) r, f (1 / 2, u) ∈ Γ) ∧
      ∀ ε > 0, ∀ᶠ x in 𝓝 (f (1 / 2, 0)), x ∈ Γ → ∃ u ∈ Ioo (-ε) ε, f (1 / 2, u) = x)
    {N : Set M} (hN : IsOpen N) (hfN : f (1 / 2, 0) ∈ N) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∉ N, ψ t x = x) ∧ (∀ t, ∀ x ∈ B, ψ t x = x) ∧
      (∀ t, ∀ x ∉ B, ψ t x ∉ B ∧ π (ψ t x) = π x) ∧ ψ 1 '' Γ = Γ ∧
      ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ψ 1 (F p) = f p := by
  set p₀ : ℝ × ℝ := (1 / 2, 0)
  have hF0 : F p₀ = f p₀ := by
    have h := hline.self_of_nhds
    rwa [hβ0] at h
  obtain ⟨hf0, hf0i, hπ0, hB0⟩ := hf.self_of_nhds
  obtain ⟨ρ, U, hU, hxU, -, hρ, hρi, hρd⟩ := exists_pageReader hB hsm hB0 hπ0
  -- the strip `f` is an embedding near the crossing
  let V' : Set (ℝ × ℝ) := {p | (ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f p ∧
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p) ∧ π (f p) = -1 ∧ f p ∉ B) ∧ f p ∈ U}
  let V : Set (ℝ × ℝ) := interior V'
  have hV : ∀ p ∈ V, (ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p) ∧ π (f p) = -1 ∧ f p ∉ B) ∧ f p ∈ U := fun p hp =>
    (interior_subset hp : p ∈ V')
  have hp₀V : p₀ ∈ V := mem_interior_iff_mem_nhds.2
    (hf.and (hf0.continuousAt.eventually (hU.mem_nhds hxU)))
  have hJ : ContDiffOn ℝ ∞ (ρ ∘ f) V := fun p hp => (contMDiffAt_iff_contDiffAt.1
    ((hρ.contMDiffAt (hU.mem_nhds (hV p hp).2)).comp p (hV p hp).1.1)).contDiffWithinAt
  have hJi : Injective (fderiv ℝ (ρ ∘ f) p₀) := (injective_iff_map_eq_zero _).2 fun v hv => by
    refine (injective_iff_map_eq_zero _).1 hf0i v (hρd _ hxU _ ?_ ?_)
    · have h1 := mfderiv_comp_apply (g := π) (f := f) p₀ ((hsm _ hB0).1.mdifferentiableAt (by simp))
        (hf0.mdifferentiableAt (by simp)) v
      have h2 : π ∘ f =ᶠ[𝓝 p₀] fun _ => -1 := hf.mono fun p hp => hp.2.2.1
      rw [h2.mfderiv_eq, mfderiv_const] at h1
      exact h1.symm
    · have h1 := mfderiv_comp_apply (g := ρ) (f := f) p₀
        ((hρ.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
        (hf0.mdifferentiableAt (by simp)) v
      rw [mfderiv_eq_fderiv] at h1
      exact h1.symm.trans hv
  obtain ⟨A, hA⟩ : ∃ A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ (ρ ∘ f) p₀ :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hJi) (LinearMap.range_eq_top.2
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ (ρ ∘ f) p₀).toLinearMap).1 hJi)), by
        ext <;> rfl⟩
  obtain ⟨e, hp₀e, heV, heJ, -, hes⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (G := ρ ∘ f) (A := A) isOpen_interior hp₀V hJ (hA ▸ DifferentiableAt.hasFDerivAt
      ((hJ.contDiffAt (isOpen_interior.mem_nhds hp₀V)).differentiableAt (by simp)))
  have hρf : ∀ p ∈ e.source, f p ∈ U ∩ {y | π y = -1} := fun p hp =>
    ⟨(hV p (heV hp)).2, (hV p (heV hp)).1.2.2.1⟩
  -- the strip `F` is the strip `f` after a change of coordinates `h`
  let h : ℝ × ℝ → ℝ × ℝ := fun p => e.symm (ρ (F p))
  have hρF : ρ (F p₀) = e p₀ := by rw [hF0, heJ]; rfl
  have hh0 : h p₀ = p₀ := by
    simp only [h, hρF]
    exact e.left_inv hp₀e
  have hFU : ∀ᶠ p in 𝓝 p₀, F p ∈ U := hF.self_of_nhds.1.continuousAt.eventually
    (hU.mem_nhds (hF0 ▸ hxU))
  have hFt : ∀ᶠ p in 𝓝 p₀, ρ (F p) ∈ e.target := by
    have hc : ContinuousAt (ρ ∘ F) p₀ := ContinuousAt.comp
      (hρ.continuousOn.continuousAt (hU.mem_nhds (hF0 ▸ hxU))) hF.self_of_nhds.1.continuousAt
    exact hc.eventually (e.open_target.mem_nhds (by
      rw [comp_apply, hρF]
      exact e.map_source hp₀e))
  have hhs : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ h p := by
    filter_upwards [hF, hFU, hFt] with p hp hpU hpt
    exact (hes.contDiffAt (e.open_target.mem_nhds hpt)).comp p (contMDiffAt_iff_contDiffAt.1
      ((hρ.contMDiffAt (hU.mem_nhds hpU)).comp p hp.1))
  have hFh : ∀ᶠ p in 𝓝 p₀, h p ∈ e.source ∧ f (h p) = F p := by
    filter_upwards [hF, hFU, hFt] with p hp hpU hpt
    refine ⟨e.map_target hpt, hρi (hρf _ (e.map_target hpt)) ⟨hpU, hp.2.2.1⟩ ?_⟩
    exact (heJ _).symm.trans (e.right_inv hpt)
  have hhl : ∀ᶠ u : ℝ in 𝓝 0, h (1 / 2, u) = (1 / 2, β u) := by
    have hc : ContinuousAt (fun u : ℝ => ((1 / 2 : ℝ), β u)) 0 :=
      continuousAt_const.prodMk hβ.continuousAt
    have hm : ((1 / 2 : ℝ), β 0) ∈ e.source := by rwa [hβ0]
    filter_upwards [hline, hc.eventually (e.open_source.mem_nhds hm)] with u hu hue
    simp only [h, hu]
    rw [show ρ (f (1 / 2, β u)) = e (1 / 2, β u) from (heJ _).symm]
    exact e.left_inv hue
  have hhd : HasFDerivAt h (fderiv ℝ h p₀) p₀ :=
    (hhs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hd2 : fderiv ℝ h p₀ (0, 1) = (0, b) := by
    have h1 : HasDerivAt (fun u : ℝ => ((1 / 2 : ℝ), u)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 : HasDerivAt (fun u : ℝ => h (1 / 2, u)) (fderiv ℝ h p₀ (0, 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := h) 0 hhd h1
    have h3 : HasDerivAt (fun u : ℝ => ((1 / 2 : ℝ), β u)) ((0 : ℝ), b) 0 :=
      (hasDerivAt_const _ _).prodMk hβ
    exact h2.unique (h3.congr_of_eventuallyEq hhl)
  obtain ⟨a, c, ha, hac⟩ := hdir
  have hd1 : fderiv ℝ h p₀ (1, 0) = (a, c) := by
    refine hf0i (Eq.trans ?_ hac)
    have h1 : F =ᶠ[𝓝 p₀] f ∘ h := hFh.mono fun p hp => hp.2.symm
    have h2 := mfderiv_comp_apply_of_eq (f := h) (g := f) (x := p₀)
      (hf0.mdifferentiableAt (by simp)) hhd.differentiableAt.mdifferentiableAt hh0
      ((1 : ℝ), (0 : ℝ))
    rw [mfderiv_eq_fderiv] at h2
    exact h2.symm.trans (DFunLike.congr_fun h1.mfderiv_eq.symm _)
  -- a small neighbourhood of the crossing, where `Γ` is the line
  obtain ⟨r, hr, hrΓ, hΓr⟩ := hΓ
  have hc0 : ContinuousAt (fun u : ℝ => ((1 / 2 : ℝ), u)) 0 := by fun_prop
  obtain ⟨ε, hε, hεe⟩ := Metric.eventually_nhds_iff_ball.1
    (hc0.eventually (e.open_source.mem_nhds hp₀e))
  obtain ⟨N', hN', hN'o, hfN'⟩ := mem_nhds_iff.1
    (inter_mem (hN.mem_nhds hfN) (hΓr (min ε r) (lt_min hε hr)))
  have hfc : ContinuousOn f e.source := fun p hp =>
    (hV p (heV hp)).1.1.continuousAt.continuousWithinAt
  let O : Set (ℝ × ℝ) := (e.source ∩ f ⁻¹' N') ∩ {p | |p.2| < r}
  have hO : IsOpen O := (hfc.isOpen_inter_preimage e.open_source hN'o).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  obtain ⟨Θ, hΘ, hΘl, hΘh⟩ := exists_supportedFamily_lineGerm hO
    (p₀ := p₀) ⟨⟨hp₀e, hfN'⟩, by simpa [p₀] using hr⟩ hhs hh0
    (hhl.mono fun u hu => (congrArg Prod.fst hu : (h (1 / 2, u)).1 = 1 / 2))
    (by rw [hd1]; exact ha) (by rw [hd2]; exact hb)
  obtain ⟨g, hg, hgΘ⟩ := hΘ.exists_inverse
  obtain ⟨C, hC, hCO, hgC⟩ := hg.2.2.2
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_isotopy_of_page hB hsm (ι := Unit)
    (f := fun _ => f) (R := e.source) e.open_source
    (fun _ p hp => (hV p (heV hp)).1.1.contMDiffWithinAt) (fun _ p hp => (hV p (heV hp)).1.2.1)
    (fun _ p hp q hq hpq => e.injOn hp hq (by rw [heJ, heJ, comp_apply, comp_apply, hpq]))
    (fun _ p hp => (hV p (heV hp)).1.2.2) (fun i j h => absurd (Subsingleton.elim i j) h) hC
    (fun p hp => (hCO hp).1.1) hg.1 hg.2.1 hg.bijective hg.bijective_fderiv hgC hN'o
    fun _ => image_subset_iff.2 fun p hp => (hCO hp).1.2
  -- a family of the plane that keeps the line moves `Γ` in itself
  have hline' : ∀ {k : ℝ × ℝ → ℝ × ℝ}, (∀ p ∉ O, k p = p) → MapsTo k O O →
      (∀ p, (k p).1 = 1 / 2 ↔ p.1 = 1 / 2) → ∀ u ∈ Ioo (-min ε r) (min ε r),
        k (1 / 2, u) ∈ e.source ∧ f (k (1 / 2, u)) ∈ Γ := fun {k} hkO hkm hkl u hu => by
    have hu' : |u| < min ε r := abs_lt.2 hu
    by_cases hp : ((1 / 2 : ℝ), u) ∈ O
    · have hk := hkm hp
      refine ⟨hk.1.1, ?_⟩
      rw [show k (1 / 2, u) = (1 / 2, (k (1 / 2, u)).2) from Prod.ext ((hkl _).2 rfl) rfl]
      exact hrΓ _ (abs_lt.1 hk.2)
    · rw [hkO _ hp]
      exact ⟨hεe u (by simpa using hu'.trans_le (min_le_left _ _)),
        hrΓ u (abs_lt.1 (hu'.trans_le (min_le_right _ _)))⟩
  have hgl : ∀ p, (g 1 p).1 = 1 / 2 ↔ p.1 = 1 / 2 := fun p => by
    have := hΘl 1 (g 1 p)
    rw [(hgΘ 1 p).2] at this
    exact this.symm
  refine ⟨ψ, h1, fun t x hx => h2 t x fun hx' => hx (hN' hx').1, h3, h4, Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hxN : x ∈ N'
    · obtain ⟨u, hu, rfl⟩ := (hN' hxN).2 hx
      rw [h5 () _ (hεe u (by simpa using (abs_lt.2 hu).trans_le (min_le_left _ _)))]
      exact (hline' (fun p hp => hg.eq_of_notMem 1 hp) (hg.mapsTo 1) hgl u hu).2
    · rwa [h2 1 x hxN]
  · intro x hx
    by_cases hxN : x ∈ N'
    · obtain ⟨u, hu, rfl⟩ := (hN' hxN).2 hx
      obtain ⟨h6, h7⟩ := hline' (fun p hp => hΘ.eq_of_notMem 1 hp) (hΘ.mapsTo 1) (hΘl 1) u hu
      exact ⟨_, h7, by rw [h5 () _ h6, (hgΘ 1 _).1]⟩
    · exact ⟨x, hx, h2 1 x hxN⟩
  · filter_upwards [hFh, hΘh] with p hp hpΘ
    rw [← hp.2, h5 () _ hp.1, ← hpΘ, (hgΘ 1 p).1]

/-- **Strips that cross a curve are matched.**  Two families of strips of a page cross a set `Γ` at
the same points, along the line over `1 / 2` and in the same direction.  An isotopy near these
points that keeps the pages and ends in a diffeomorphism that keeps the set `Γ` makes the strips
equal near the points. -/
theorem exists_isotopy_strip_eq (hB : IsClosed B)
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {κ : Type*} [Finite κ] {F f : κ → ℝ × ℝ → M}
    (hF : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (F k) p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F k) p) ∧ π (F k p) = -1 ∧ F k p ∉ B)
    (hf : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (f k) p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (f k) p) ∧ π (f k p) = -1 ∧ f k p ∉ B)
    (hinj : Injective fun k => f k (1 / 2, 0))
    -- the crossings agree
    {β : κ → ℝ → ℝ} {b : κ → ℝ} (hb : ∀ k, 0 < b k) (hβ : ∀ k, HasDerivAt (β k) (b k) 0)
    (hβ0 : ∀ k, β k 0 = 0) (hline : ∀ k, ∀ᶠ u : ℝ in 𝓝 0, F k (1 / 2, u) = f k (1 / 2, β k u))
    (hdir : ∀ k, ∃ a c : ℝ, 0 < a ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F k) (1 / 2, 0) ((1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (f k) (1 / 2, 0) (a, c))
    -- near the crossings `Γ` is the line over `1 / 2`
    {Γ : Set M} (hΓ : ∀ k, ∃ r > 0, (∀ u ∈ Ioo (-r) r, f k (1 / 2, u) ∈ Γ) ∧
      ∀ ε > 0, ∀ᶠ x in 𝓝 (f k (1 / 2, 0)), x ∈ Γ → ∃ u ∈ Ioo (-ε) ε, f k (1 / 2, u) = x)
    {N : Set M} (hN : IsOpen N) (hfN : ∀ k, f k (1 / 2, 0) ∈ N) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∉ N, ψ t x = x) ∧ (∀ t, ∀ x ∈ B, ψ t x = x) ∧
      (∀ t, ∀ x ∉ B, ψ t x ∉ B ∧ π (ψ t x) = π x) ∧ ψ 1 '' Γ = Γ ∧
      ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ψ 1 (F k p) = f k p := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨U, hU, hUd⟩ := (finite_range fun k => f k (1 / 2, 0)).t2_separation
  have hUd' : ∀ {k l}, k ≠ l → Disjoint (U (f k (1 / 2, 0))) (U (f l (1 / 2, 0))) := fun h =>
    hUd (mem_range_self _) (mem_range_self _) fun h' => h (hinj h')
  have hfU : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), f k p ∈ U (f k (1 / 2, 0)) := fun k =>
    (hf k).self_of_nhds.1.continuousAt.eventually ((hU _).2.mem_nhds (hU _).1)
  have hFU : ∀ k, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), F k p ∈ U (f k (1 / 2, 0)) := fun k =>
    (hF k).self_of_nhds.1.continuousAt.eventually ((hU _).2.mem_nhds (by
      have h := (hline k).self_of_nhds
      rw [hβ0] at h
      rw [h]
      exact (hU _).1))
  suffices h : ∀ s : Finset κ, ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x, (∀ k ∈ s, x ∉ N ∩ U (f k (1 / 2, 0))) → ψ t x = x) ∧ (∀ t, ∀ x ∈ B, ψ t x = x) ∧
      (∀ t, ∀ x ∉ B, ψ t x ∉ B ∧ π (ψ t x) = π x) ∧ ψ 1 '' Γ = Γ ∧
      ∀ k ∈ s, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ψ 1 (F k p) = f k p by
    obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := h Finset.univ
    exact ⟨ψ, h1, fun t x hx => h2 t x fun k _ h => hx h.1, h3, h4, h5,
      fun k => h6 k (Finset.mem_univ k)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl _ M ∞, ⟨contMDiff_snd, rfl, ∅, isCompact_empty,
      fun _ _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ hx => ⟨hx, rfl⟩,
      image_id Γ, fun k hk => by simp at hk⟩
  | insert i s his ih =>
    obtain ⟨ψ, ⟨hψ, hψ0, -⟩, hψN, hψB, hψπ, hψΓ, hψf⟩ := ih
    obtain ⟨φ, ⟨hφ, hφ0, -⟩, hφN, hφB, hφπ, hφΓ, hφf⟩ := exists_isotopy_germ_eq hB hsm (hF i)
      (hf i) (hb i) (hβ i) (hβ0 i) (hline i) (hdir i) (hΓ i) (hN.inter (hU (f i (1 / 2, 0))).2)
      ⟨hfN i, (hU _).1⟩
    refine ⟨fun t => (ψ t).trans (φ t), ⟨hφ.comp (contMDiff_fst.prodMk hψ), ?_, univ,
      isCompact_univ, fun t x hx => absurd trivial hx⟩, fun t x hx => ?_, fun t x hx => ?_,
      fun t x hx => ?_, ?_, fun k hk => ?_⟩
    · show (ψ 0).trans (φ 0) = _
      rw [hψ0, hφ0]
      rfl
    · simp [hψN t x fun k hk => hx k (Finset.mem_insert_of_mem hk),
        hφN t x (hx i (Finset.mem_insert_self i s))]
    · simp [hψB t x hx, hφB t x hx]
    · obtain ⟨h1, h2⟩ := hψπ t x hx
      obtain ⟨h3, h4⟩ := hφπ t _ h1
      exact ⟨h3, h4.trans h2⟩
    · show (φ 1 ∘ ψ 1) '' Γ = Γ
      rw [image_comp, hψΓ, hφΓ]
    · show ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), φ 1 (ψ 1 (F k p)) = f k p
      rcases Finset.mem_insert.1 hk with rfl | hks
      · filter_upwards [hφf, hFU k] with p hp hpU
        rwa [hψN 1 _ fun l hl h =>
          disjoint_left.1 (hUd' (ne_of_mem_of_not_mem hl his).symm) hpU h.2]
      · filter_upwards [hψf k hks, hfU k] with p hp hpU
        rw [hp, hφN 1 _ fun h =>
          disjoint_left.1 (hUd' (ne_of_mem_of_not_mem hks his)) hpU h.2]

end FurtherProofs.ContactClass
