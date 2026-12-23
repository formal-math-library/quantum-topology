/-
A function that rises across the region between two arcs.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.LensCoordinates
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateField

/-!
# A function that rises across the region between two arcs

In lens coordinates about the closed region between two arcs the distance from the first arc is a
smooth function, and one direction at each point raises it, raises the height of the first circle
along the first arc and lowers that of the second along the second.  Along the first arc the
function rises wherever the height does.

## Main results

* `FloerTheory.AbsoluteGrading.exists_lens_function`: the function and the direction.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric FloerAnalysis HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [CompactSpace S] [RiemannSurface S] in
/-- Surjectivity of the derivative of a composite depends only on the middle point. -/
theorem surjective_fderiv_comp {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : S → F} {φ : E₁ → S} {ψ : E₂ → S} {p : E₁} {z : E₂}
    (hφ : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, ℂ) φ p) (hψ : MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, ℂ) ψ z)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f (φ p))
    (hb : Surjective (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, ℂ) ψ z)) (he : φ p = ψ z)
    (h : Surjective (fderiv ℝ (f ∘ φ) p)) : Surjective (fderiv ℝ (f ∘ ψ) z) := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp p hf hφ] at h
  rw [← mfderiv_eq_fderiv, mfderiv_comp z (he ▸ hf) hψ, ← he]
  intro a
  obtain ⟨u, hu⟩ := h a
  obtain ⟨v, hv⟩ := hb (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, ℂ) φ p u)
  exact ⟨v, (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f (φ p)) hv).trans hu⟩

omit [CompactSpace S] in
omit [RiemannSurface S] in
/-- The rate along an image vector. -/
theorem rate_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : S → ℝ} {ψ : E → S}
    {z : E} (hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ψ z)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) f (ψ z)) (w : E) :
    rate f (ψ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ψ z w) = fderiv ℝ (f ∘ ψ) z w := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp z hf hψ]
  rfl

/-- A function on an open set of the plane that is nonnegative on a set is nonnegative on its
closure. -/
theorem nonneg_of_mem_closure {O T : Set ℂ} {F : ℂ → ℝ} (hF : ContinuousOn F O)
    (hcl : closure T ⊆ O) (h : ∀ u ∈ T, 0 ≤ F u) {u : ℂ} (hu : u ∈ closure T) : 0 ≤ F u :=
  le_on_closure h continuousOn_const (hF.mono hcl) hu

omit [CompactSpace S] [RiemannSurface S] in
/-- A multiple of the height of a band has a derivative onto the line at the core. -/
theorem surjective_fderiv_height {K : ℝ × ℝ → S} (hK : IsBand K) {f : S → ℝ}
    (hf : ∀ p : ℝ × ℝ, |p.2| < 1 → f (K p) = p.2)
    (hfs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f (K '' {p | |p.2| < 1})) {ψ : ℂ → S} {z : ℂ}
    (hψ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z)
    (hb : Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z))
    (hz : ψ z ∈ range fun s => K (s, 0)) {σ : ℝ} (hσ : σ ≠ 0) :
    Surjective (fderiv ℝ ((fun x => σ * f x) ∘ ψ) z) := by
  obtain ⟨s, hs⟩ := hz
  have hd : HasFDerivAt ((fun x => σ * f x) ∘ K) (σ • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) := by
    refine ((hasFDerivAt_snd (p := ((s, 0) : ℝ × ℝ))).const_smul σ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_strip.mem_nhds (show |((s, 0) : ℝ × ℝ).2| < 1 by simp)] with p hp
    simp [hf p hp]
  refine surjective_fderiv_comp (hK.contMDiff.mdifferentiableAt (by simp)) hψ
    ((((contMDiffOn_const (c := σ)).mul hfs).contMDiffAt ((isOpen_image_band hK isOpen_strip
      fun _ h => h).mem_nhds ⟨(s, 0), by simp, rfl⟩)).mdifferentiableAt (by simp)) hb hs ?_
  rw [hd.fderiv]
  exact fun a => ⟨(0, a / σ), by simp [mul_div_cancel₀ _ hσ]⟩

/-- A function that vanishes at a point and is nonnegative shortly after along a direction has a
nonnegative derivative along it. -/
theorem nonneg_fderiv_of_eventually {F : ℂ → ℝ} {u v : ℂ} (hF : DifferentiableAt ℝ F u)
    (h0 : F u = 0) (h : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ F (u + (t : ℂ) * v)) : 0 ≤ fderiv ℝ F u v := by
  have hd : HasDerivAt (fun t : ℝ => F (u + (t : ℂ) * v)) (fderiv ℝ F u v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt_of_eq (f := fun t : ℝ => u + (t : ℂ) * v) 0
      hF.hasFDerivAt ?_ (by simp)
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add u
  refine ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsWithin_mono 0
    fun t (ht : t ∈ Ioi (0 : ℝ)) => (mem_Ioi.1 ht).ne')) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht'
  rw [slope_def_field]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, h0, sub_zero]
  exact div_nonneg ht (mem_Ioi.1 ht').le

/-- **A function that rises across the region between two arcs**, and a direction for it. -/
theorem exists_lens_function {d : ℕ} (hS : Surface.IsOfType S d 0 0) {b : Fin d → Circle → S}
    (hb : MOV.IsSystem ∅ b) (i : Fin d) {G H : ℝ × ℝ → S} (hG : IsBand G) (hH : IsBand H)
    (hcore : (range fun s => G (s, 0)) = range (b i)) {W R : Set S}
    (hGW : Disjoint (G '' {p | |p.2| < 1}) W) (hbW : ∀ j, j ≠ i → range (b j) ⊆ W)
    {g₀ h₀ g h : S → ℝ} (hg₀ : ∀ p : ℝ × ℝ, |p.2| < 1 → g₀ (G p) = p.2)
    (hg₀s : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ g₀ (G '' {p | |p.2| < 1}))
    (hh₀ : ∀ p : ℝ × ℝ, |p.2| < 1 → h₀ (H p) = p.2)
    (hh₀s : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h₀ (H '' {p | |p.2| < 1}))
    (hg : g = g₀ ∨ g = -g₀) (hh : h = h₀ ∨ h = -h₀)
    (hsB : IsSided (range fun s => G (s, 0)) g) (hsC : IsSided (range fun r => H (r, 0)) h)
    (hx : ∀ s r, H (r, 0) = G (s, 0) →
      signedArea (bandDeriv G (s, 0) (1, 0)) (bandDeriv H (r, 0) (1, 0)) ≠ 0)
    (hR : IsLensRegion R W (fun s => G (s, 0)) (fun r => H (r, 0)) g h) :
    ∃ (O : Set S) (y : S → ℝ), IsOpen O ∧ closure R ⊆ O ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ y O ∧
      ∀ x ∈ closure R, ∃ v : TangentSpace 𝓘(ℝ, ℂ) x, 0 < rate y x v ∧
        ((x ∈ range fun s => G (s, 0)) →
          0 < rate g x v ∧ ∀ u : TangentSpace 𝓘(ℝ, ℂ) x, 0 < rate g x u → 0 < rate y x u) ∧
        ((x ∈ range fun r => H (r, 0)) → rate h x v < 0) := by
  have := SmoothEmbedding.isManifold_real S
  set γ : ℝ → S := fun s => G (s, 0)
  set δ : ℝ → S := fun r => H (r, 0)
  set OG := G '' {p : ℝ × ℝ | |p.2| < 1}
  set OH := H '' {p : ℝ × ℝ | |p.2| < 1}
  have hOG : IsOpen OG := isOpen_image_band hG isOpen_strip fun _ h => h
  have hOH : IsOpen OH := isOpen_image_band hH isOpen_strip fun _ h => h
  have hγO : ∀ {x}, x ∈ range γ → x ∈ OG := fun ⟨s, hs⟩ => ⟨(s, 0), by simp, hs⟩
  have hδO : ∀ {x}, x ∈ range δ → x ∈ OH := fun ⟨s, hs⟩ => ⟨(s, 0), by simp, hs⟩
  have hgd : ∀ {x}, x ∈ OG → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) g₀ x := fun hx =>
    (hg₀s.contMDiffAt (hOG.mem_nhds hx)).mdifferentiableAt (by simp)
  have hhd : ∀ {x}, x ∈ OH → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) h₀ x := fun hx =>
    (hh₀s.contMDiffAt (hOH.mem_nhds hx)).mdifferentiableAt (by simp)
  obtain ⟨ψ, Ω, hΩ, hHΩ, hψ, hψi, hψb', hcov, hinner, hsides⟩ :=
    exists_lens_coordinates hS hb i hG hH hcore hGW hbW hg₀ hg₀s hh₀ hg hsB hsC hx hR
  have hψd : ∀ {z}, z ∈ Ω → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z := fun {z} hz =>
    (hψ.contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt (by simp)
  have hloc : ∀ {z}, z ∈ Ω → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ z := fun {z} hz =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hΩ.mem_nhds hz) fun u hu => hψ.contMDiffAt (hΩ.mem_nhds hu))
      (hψb' z hz)
  set O := ψ '' Ω
  set y : S → ℝ := fun x => (invFunOn ψ Ω x).im
  have hinv : ∀ {u}, u ∈ Ω → invFunOn ψ Ω (ψ u) = u := fun {u} hu =>
    hψi.leftInvOn_invFunOn hu
  have hnhds : ∀ z (hz : z ∈ Ω), O ∈ 𝓝 (ψ z) ∧ ∀ᶠ x in 𝓝 (ψ z),
      invFunOn ψ Ω x = (hloc hz).localInverse x := fun z hz => by
    have h0 : (hloc hz).localInverse (ψ z) = z :=
      (hloc hz).localInverse_eventuallyEq_left.self_of_nhds
    have h1 : ∀ᶠ x in 𝓝 (ψ z), (hloc hz).localInverse x ∈ Ω :=
      ((hloc hz).localInverse_contMDiffOn.contMDiffAt ((hloc hz).localInverse_open_source.mem_nhds
        (hloc hz).localInverse_mem_source)).continuousAt.preimage_mem_nhds
          (hΩ.mem_nhds (by rwa [h0]))
    constructor <;>
      filter_upwards [h1, (hloc hz).localInverse_eventuallyEq_right] with x hx hx'
    · exact ⟨_, hx, hx'⟩
    · conv_lhs => rw [← show ψ ((hloc hz).localInverse x) = x from hx']
      exact hinv hx
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun x ⟨z, hz, e⟩ => e ▸ (hnhds z hz).1
  have hys : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ y O := by
    rintro _ ⟨z, hz, rfl⟩
    refine (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp (ψ z)
      (((hloc hz).localInverse_contMDiffOn.contMDiffAt ((hloc hz).localInverse_open_source.mem_nhds
        (hloc hz).localInverse_mem_source)).congr_of_eventuallyEq (hnhds z hz).2)).contMDiffWithinAt
  refine ⟨O, y, hO, fun x hx => ?_, hys, fun x hx => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hcov hx
    exact ⟨z, hHΩ hz, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hcov hx
  have hzi : 0 ≤ z.im := hz.2
  have hzs : z ∈ Ω := hHΩ hz
  set w : ℂ := Complex.I + z
  have hy : ∀ v : ℂ, rate y (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v) = v.im := fun v => by
    have hev : (y ∘ ψ) =ᶠ[𝓝 z] fun u => u.im := by
      filter_upwards [hΩ.mem_nhds hzs] with u hu
      simp only [comp_apply, y, hinv hu]
    rw [rate_mfderiv (hψd hzs) ((hys.contMDiffAt (hO.mem_nhds ⟨z, hzs, rfl⟩)).mdifferentiableAt
        (by simp)),
      hev.fderiv_eq, show (fun u : ℂ => u.im) = Complex.imCLM from rfl,
      ContinuousLinearMap.fderiv]
    rfl
  refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z w, ?_, ?_⟩
  · rw [hy]
    simp [w]
    exact add_pos_of_pos_of_nonneg zero_lt_one hzi
  have hψb : Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z) := (hψb' z hzs).2
  set diam : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (-1 : ℝ) 1
  set semi : Set ℂ := {u | ‖u‖ = 1 ∧ 0 ≤ u.im}
  have hdiam : ∀ {u}, u ∈ diam → u ∈ closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ z.im} ∧ u.im = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨by simpa using abs_le.2 hx, by simp⟩, by simp⟩
  have hψseg : ∀ u ∈ diam, ψ u ∈ range γ := fun u hu =>
    (hsides u (hdiam hu).1).1.1 (hdiam hu).2
  have hsemi : ∀ {u}, u ∈ semi → u ∈ closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ z.im} := fun {u} hu =>
    ⟨mem_closedBall_zero_iff.2 hu.1.le, hu.2⟩
  have hψsemi : ∀ u ∈ semi, ψ u ∈ range δ := fun u hu => (hsides u (hsemi hu)).2.1 hu.1
  obtain ⟨σ, hσ, hgσ⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ g = fun x => σ * g₀ x := by
    rcases hg with rfl | rfl
    exacts [⟨1, one_ne_zero, by simp⟩, ⟨-1, by norm_num, by ext; simp⟩]
  obtain ⟨τ, hτ, hhτ⟩ : ∃ τ : ℝ, τ ≠ 0 ∧ h = fun x => τ * h₀ x := by
    rcases hh with rfl | rfl
    exacts [⟨1, one_ne_zero, by simp⟩, ⟨-1, by norm_num, by ext; simp⟩]
  -- a multiple of a height read in the lens
  have hread : ∀ {K : ℝ × ℝ → S} {f₀ : S → ℝ} {a : ℝ}, IsBand K →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f₀ (K '' {p | |p.2| < 1}) →
      IsOpen (Ω ∩ ψ ⁻¹' (K '' {p | |p.2| < 1})) ∧
        ContDiffOn ℝ ∞ ((fun x => a * f₀ x) ∘ ψ) (Ω ∩ ψ ⁻¹' (K '' {p | |p.2| < 1})) :=
    fun {K f₀ a} hK hfs => ⟨hψ.continuousOn.isOpen_inter_preimage
      hΩ (isOpen_image_band hK isOpen_strip fun _ h => h),
      contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_const.mul hfs).comp
        (hψ.mono inter_subset_left) fun u hu => hu.2)⟩
  have hnear : ∀ {f : S → ℝ} {u v : ℂ}, u ∈ Ω →
      (∀ᶠ x in 𝓝 (ψ u), x ∈ R → 0 < f x) →
      (∀ᶠ t : ℝ in 𝓝[>] 0, ‖u + (t : ℂ) * v‖ < 1 ∧ 0 < (u + (t : ℂ) * v).im) →
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ f (ψ (u + (t : ℂ) * v)) := fun {f u v} hu hf hin => by
    have hcont : Tendsto (fun t : ℝ => ψ (u + (t : ℂ) * v)) (𝓝 0) (𝓝 (ψ u)) := by
      have h1 : Tendsto (fun t : ℝ => u + (t : ℂ) * v) (𝓝 0) (𝓝 u) :=
        (show Continuous fun t : ℝ => u + (t : ℂ) * v by fun_prop).tendsto' 0 u (by simp)
      exact (hψd hu).continuousAt.tendsto.comp h1
    filter_upwards [hin, (hcont.eventually hf).filter_mono nhdsWithin_le_nhds] with t h1 h2
    exact (h2 (hinner _ h1.1 h1.2)).le
  constructor
  · intro hxγ
    obtain ⟨hUo, hF⟩ := hread (a := σ) hG hg₀s
    rw [← hgσ] at hF
    set U := Ω ∩ ψ ⁻¹' OG
    have hz0 : z.im = 0 := (hsides z hz).1.2 hxγ
    have hzseg : z ∈ diam := ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans
      (mem_closedBall_zero_iff.1 hz.1)), Complex.ext (by simp) (by simp [hz0])⟩
    set T : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Ioo (-1 : ℝ) 1
    have hTc : closure T = diam := by
      rw [show diam = (fun x : ℝ => (x : ℂ)) '' Icc (-1 : ℝ) 1 from rfl,
        ← closure_Ioo (show (-1 : ℝ) ≠ 1 by norm_num)]
      exact (Complex.isometry_ofReal.isClosedEmbedding.closure_image_eq _)
    have hsegU : diam ⊆ U := fun u hu => ⟨hHΩ (hdiam hu).1, hγO (hψseg u hu)⟩
    have hzero : ∀ u ∈ diam, g (ψ u) = 0 := fun u hu => by
      obtain ⟨s, hs⟩ := hψseg u hu
      have e1 : g₀ (ψ u) = 0 := hs ▸ hg₀ (s, 0) (by simp)
      simp [hgσ, e1]
    have hT : ∀ x ∈ Ioo (-1 : ℝ) 1, (x : ℂ) ∈ diam := fun x hx =>
      hTc ▸ subset_closure ⟨x, hx, rfl⟩
    have hdiff : ∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (g ∘ ψ) (x : ℂ) := fun x hx =>
      (hF.contDiffAt (hUo.mem_nhds (hsegU (hT x hx)))).differentiableAt (by simp)
    have hI0 : ∀ u ∈ T, 0 ≤ fderiv ℝ (g ∘ ψ) u Complex.I := by
      rintro _ ⟨x, hx, rfl⟩
      refine nonneg_fderiv_of_eventually (hdiff x hx) (hzero _ (hT x hx))
        (hnear (hHΩ (hdiam (hT x hx)).1) (hR.eventually_pos_left _ (hψseg _ (hT x hx))) ?_)
      filter_upwards [((show Continuous fun t : ℝ => ‖(x : ℂ) + t * Complex.I‖ by fun_prop
        ).continuousAt.eventually_lt (x₀ := 0) continuousAt_const
        (show ‖(x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I‖ < 1 by simpa [abs_lt] using hx)).filter_mono
          nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 ht
      exact ⟨h1, by simpa using ht⟩
    have h10 : ∀ u ∈ T, fderiv ℝ (g ∘ ψ) u 1 = 0 := by
      rintro _ ⟨x, hx, rfl⟩
      have hd : HasDerivAt (fun t : ℝ => g (ψ ((x : ℂ) + t))) (fderiv ℝ (g ∘ ψ) (x : ℂ) 1) 0 := by
        refine HasFDerivAt.comp_hasDerivAt_of_eq (f := fun t : ℝ => (x : ℂ) + t) 0
          (hdiff x hx).hasFDerivAt ?_ (by simp)
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add (x : ℂ)
      refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [((show Continuous fun t : ℝ => x + t by fun_prop).tendsto' 0 x (by simp)
        ).eventually (isOpen_Ioo.mem_nhds hx)] with t ht
      rw [← Complex.ofReal_add]
      exact hzero _ (hT _ ht)
    have hcont : ∀ v : ℂ, ContinuousOn (fun u => fderiv ℝ (g ∘ ψ) u v) U := fun v =>
      (hF.continuousOn_fderiv_of_isOpen hUo (by simp)).clm_apply continuousOn_const
    have hsub : closure T ⊆ U := hTc ▸ hsegU
    have hzT : z ∈ closure T := hTc.symm ▸ hzseg
    have hI := nonneg_of_mem_closure (hcont _) hsub hI0 hzT
    have h1 : fderiv ℝ (g ∘ ψ) z 1 = 0 := le_antisymm
      (neg_nonneg.1 (nonneg_of_mem_closure (F := fun u => -fderiv ℝ (g ∘ ψ) u 1) (hcont 1).neg
        hsub (fun u hu => by simp [h10 u hu]) hzT))
      (nonneg_of_mem_closure (hcont 1) hsub (fun u hu => (h10 u hu).ge) hzT)
    have hne : fderiv ℝ (g ∘ ψ) z Complex.I ≠ 0 := fun h' => by
      obtain ⟨u, hu⟩ := surjective_fderiv_height hG hg₀ hg₀s (hψd hzs) hψb hxγ hσ 1
      rw [← hgσ, show u = u.re • (1 : ℂ) + u.im • Complex.I from Complex.ext (by simp) (by simp),
        map_add, map_smul, map_smul, h', h1] at hu
      simp at hu
    have hval : ∀ v : ℂ, rate g (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v) =
        v.im * fderiv ℝ (g ∘ ψ) z Complex.I := fun v => by
      rw [rate_mfderiv (hψd hzs) (by rw [hgσ]; exact mdifferentiableAt_const.mul (hgd (hγO hxγ)))]
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I from
        Complex.ext (by simp) (by simp), map_add, map_smul, map_smul, h1]
      simp
    have hpos := hI.lt_of_ne hne.symm
    refine ⟨?_, fun u hu => ?_⟩
    · refine lt_of_lt_of_eq ?_ (hval w).symm
      refine mul_pos ?_ hpos
      simp [w, hz0]
    · obtain ⟨v, rfl⟩ := hψb u
      exact lt_of_lt_of_eq (pos_of_mul_pos_left (lt_of_lt_of_eq hu (hval v)) hpos.le) (hy v).symm
  · intro hxδ
    obtain ⟨hUo, hF⟩ := hread (a := τ) hH hh₀s
    rw [← hhτ] at hF
    set U := Ω ∩ ψ ⁻¹' OH
    have hzs1 : z ∈ semi := ⟨(hsides z hz).2.2 hxδ, hzi⟩
    set arc : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I)
    set T : Set ℂ := arc '' Ioo 0 π
    have hnorm : ∀ θ : ℝ, ‖arc θ‖ = 1 := Complex.norm_exp_ofReal_mul_I
    have him : ∀ θ : ℝ, (arc θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im
    have hsemT : semi ⊆ closure T := fun u hu => by
      have hmem : Complex.arg u ∈ closure (Ioo (0 : ℝ) π) := by
        rw [closure_Ioo Real.pi_ne_zero.symm]
        exact ⟨Complex.arg_nonneg_iff.2 hu.2, Complex.arg_le_pi u⟩
      have := image_closure_subset_closure_image (show Continuous arc by fun_prop)
        ⟨_, hmem, rfl⟩
      rwa [show arc (Complex.arg u) = u by
        simpa [arc, hu.1] using Complex.norm_mul_exp_arg_mul_I u] at this
    have hTsem : closure T ⊆ semi := by
      refine closure_minimal ?_ ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im))
      rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨hnorm θ, (him θ).symm ▸ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le⟩
    have hsub : closure T ⊆ U := fun u hu =>
      ⟨hHΩ (hsemi (hTsem hu)), hδO (hψsemi u (hTsem hu))⟩
    have hzero : ∀ u ∈ semi, h (ψ u) = 0 := fun u hu => by
      obtain ⟨r, hr⟩ := hψsemi u hu
      have e1 : h₀ (ψ u) = 0 := hr ▸ hh₀ (r, 0) (by simp)
      simp [hhτ, e1]
    have hT : ∀ θ ∈ Ioo (0 : ℝ) π, arc θ ∈ semi := fun θ hθ =>
      hTsem (subset_closure ⟨θ, hθ, rfl⟩)
    have hdiff : ∀ θ ∈ Ioo (0 : ℝ) π, DifferentiableAt ℝ (h ∘ ψ) (arc θ) := fun θ hθ =>
      (hF.contDiffAt (hUo.mem_nhds (hsub (subset_closure ⟨θ, hθ, rfl⟩)))).differentiableAt (by simp)
    have hrad : ∀ u ∈ T, 0 ≤ fderiv ℝ (h ∘ ψ) u (-u) := by
      rintro _ ⟨θ, hθ, rfl⟩
      refine nonneg_fderiv_of_eventually (hdiff θ hθ) (hzero _ (hT θ hθ))
        (hnear (hHΩ (hsemi (hT θ hθ))) (hR.eventually_pos_right _ (hψsemi _ (hT θ hθ))) ?_)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      rw [show arc θ + (t : ℂ) * -arc θ = ((1 - t : ℝ) : ℂ) * arc θ by push_cast; ring]
      constructor
      · rw [norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (sub_pos.2 ht.2)]
        exact sub_lt_self _ ht.1
      · rw [Complex.im_ofReal_mul, him]
        exact mul_pos (sub_pos.2 ht.2) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    have htan : ∀ u ∈ T, fderiv ℝ (h ∘ ψ) u (Complex.I * u) = 0 := by
      rintro _ ⟨θ, hθ, rfl⟩
      have hd : HasDerivAt (fun r : ℝ => h (ψ (arc r)))
          (fderiv ℝ (h ∘ ψ) (arc θ) (Complex.I * arc θ)) θ := by
        refine HasFDerivAt.comp_hasDerivAt (f := arc) θ (hdiff θ hθ).hasFDerivAt ?_
        simpa [arc, mul_comm] using ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
      refine hd.unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with r hr
      exact hzero _ (hT r hr)
    have hc' : ∀ {v : ℂ → ℂ}, Continuous v →
        ContinuousOn (fun u => fderiv ℝ (h ∘ ψ) u (v u)) U := fun hv =>
      (hF.continuousOn_fderiv_of_isOpen hUo (by simp)).clm_apply hv.continuousOn
    have hzT := hsemT hzs1
    have h1 := nonneg_of_mem_closure (hc' (continuous_neg)) hsub hrad hzT
    have h2 : fderiv ℝ (h ∘ ψ) z (Complex.I * z) = 0 := le_antisymm
      (neg_nonneg.1 (nonneg_of_mem_closure
        (F := fun u => -fderiv ℝ (h ∘ ψ) u (Complex.I * u)) (hc' (by fun_prop)).neg hsub
        (fun u hu => by simp [htan u hu]) hzT))
      (nonneg_of_mem_closure (hc' (by fun_prop)) hsub (fun u hu => (htan u hu).ge) hzT)
    have hframe : ∀ v : ℂ, v = (v * (starRingEnd ℂ) z).re • z +
        (v * (starRingEnd ℂ) z).im • (Complex.I * z) := fun v => by
      calc v = v * ((starRingEnd ℂ) z * z) := by
            rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hzs1.1]; simp
        _ = _ := by
            rw [Complex.real_smul, Complex.real_smul]
            calc v * ((starRingEnd ℂ) z * z) = (v * (starRingEnd ℂ) z) * z := by ring
              _ = _ := by conv_lhs => rw [← Complex.re_add_im (v * (starRingEnd ℂ) z)]
                          ring
    rw [map_neg] at h1
    have hne : fderiv ℝ (h ∘ ψ) z z ≠ 0 := fun h' => by
      obtain ⟨u, hu⟩ := surjective_fderiv_height hH hh₀ hh₀s (hψd hzs) hψb hxδ hτ 1
      rw [← hhτ, hframe u, map_add, map_smul, map_smul, h', h2] at hu
      simp at hu
    have hneg : fderiv ℝ (h ∘ ψ) z z < 0 := (neg_nonneg.1 h1).lt_of_ne hne
    rw [rate_mfderiv (hψd hzs) (by rw [hhτ]; exact mdifferentiableAt_const.mul (hhd (hδO hxδ))),
      hframe w, map_add, map_smul, map_smul, h2, smul_zero, add_zero, smul_eq_mul]
    refine mul_neg_of_pos_of_neg ?_ hneg
    have hn : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hzs1.1, one_pow]
    simp [w]
    linarith [hzi]

end FloerTheory.AbsoluteGrading
