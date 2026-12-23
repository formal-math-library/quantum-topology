/-
Plane arcs and blends of germs along them.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.PlaneLinear
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Arcs and blends along them

Two points of the plane are the ends of a segment in suitable coordinates of the whole plane,
missing any finite set inside.  Two germs of diffeomorphisms of `ℂ × ℂ` at the ends of
`[-1, 1] × {0}` which fix the first plane and agree in the sign of the normal derivative extend
along the segment.

## Main results

* `HandleCalculus.Wall.exists_arc`: the coordinates.
* `HandleCalculus.Wall.exists_blend`: the extension.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- A map smooth near a point with injective derivative there is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_injective_fderiv {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : V → V} {x : V}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hinj : Injective (fderiv ℝ f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ f x := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hf.mono fun y hy => hy.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ f x : V →ₗ[ℝ] V))).1 hinj⟩

/-- The bent segment through two points. -/
private theorem exists_shear {d : ℂ} (hd : d ≠ 0) (m : ℂ) (c : ℝ) :
    ∃ ψ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      (∀ w, ψ w = m + d * (w + (c * (1 - w.re ^ 2) : ℝ) * Complex.I)) ∧
      ∀ w, (fderiv ℝ ψ w).det = Complex.normSq d := by
  refine ⟨{
    toFun := fun w => m + d * (w + (c * (1 - w.re ^ 2) : ℝ) * Complex.I)
    invFun := fun z => (z - m) / d - (c * (1 - ((z - m) / d).re ^ 2) : ℝ) * Complex.I
    left_inv := fun w => by
      simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hd]
      simp [-Complex.ofReal_pow]
    right_inv := fun z => by
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        zero_mul, sub_zero]
      field_simp
      ring
    contMDiff_toFun := ContDiff.contMDiff ?_
    contMDiff_invFun := ContDiff.contMDiff ?_ }, fun w => rfl, fun w => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (contDiff_id.add ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub (Complex.reCLM.contDiff.pow 2)))).mul
        contDiff_const)))
  · exact ((contDiff_id.sub contDiff_const).div_const d).sub ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub ((Complex.reCLM.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const d)).pow 2)))).mul contDiff_const)
  · let A : ℂ →L[ℝ] ℂ := d • (ContinuousLinearMap.id ℝ ℂ +
      ((-(2 * c * w.re) : ℝ) • Complex.reCLM).smulRight Complex.I)
    have hA : HasFDerivAt (fun w : ℂ => m + d * (w + (c * (1 - w.re ^ 2) : ℝ) * Complex.I))
        A w := by
      have h1 : HasFDerivAt (fun w : ℂ => c * (1 - w.re ^ 2))
          ((-(2 * c * w.re) : ℝ) • Complex.reCLM) w :=
        ((((Complex.reCLM.hasFDerivAt (x := w)).pow 2).const_sub 1).const_mul c).congr_fderiv
          (ContinuousLinearMap.ext fun h => by simp; ring)
      exact ((((hasFDerivAt_id w).add (h1.smul_const Complex.I)).const_mul d).const_add m
        ).congr_of_eventuallyEq (Eventually.of_forall fun h => by simp [Complex.real_smul])
    show (fderiv ℝ (fun w : ℂ => m + d * (w + (c * (1 - w.re ^ 2) : ℝ) * Complex.I)) w).det = _
    rw [hA.fderiv]
    show LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [A, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.normSq_apply]
    ring

/-- **Two points are the ends of an arc missing a finite set**, the arc being `[-1, 1]` in
coordinates of the plane with positive Jacobian. -/
theorem exists_arc {P : Set ℂ} (hP : P.Finite) {z₁ z₂ : ℂ} (hz : z₁ ≠ z₂) :
    ∃ ψ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, ψ (-1) = z₁ ∧ ψ 1 = z₂ ∧
      (∀ t : ℝ, t ∈ Icc (-1) 1 → ψ t ∈ P → t = -1 ∨ t = 1) ∧
      ∀ w, 0 < (fderiv ℝ ψ w).det := by
  let m := (z₁ + z₂) / 2
  let d := (z₂ - z₁) / 2
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.2 hz.symm) two_ne_zero
  obtain ⟨c, hc⟩ := (hP.image fun z => ((z - m) / d).im / (1 - ((z - m) / d).re ^ 2)
    ).infinite_compl.nonempty
  obtain ⟨ψ, hψ, hdet⟩ := exists_shear hd m c
  refine ⟨ψ, ?_, ?_, fun t ht htP => ?_, fun w => (hdet w).symm ▸ Complex.normSq_pos.2 hd⟩
  · rw [hψ]; simp [m, d]; ring
  · rw [hψ]; simp [m, d]; ring
  · by_contra hne
    obtain ⟨h1, h2⟩ := not_or.1 hne
    refine hc ⟨_, htP, ?_⟩
    have ht' : 1 - t ^ 2 ≠ 0 := by
      intro h0
      rcases sq_eq_one_iff.1 (sub_eq_zero.1 h0).symm with h | h
      · exact h2 h
      · exact h1 h
    simp only [hψ, add_sub_cancel_left, mul_div_cancel_left₀ _ hd]
    simp [-Complex.ofReal_pow, mul_div_cancel_right₀ c ht']

/-- The map `(σ, n) ↦ (σ, L n)` with the linear map depending on the height of `σ`. -/
private def stretch (L : ℝ → ℂ →L[ℝ] ℂ) (x : ℂ × ℂ) : ℂ × ℂ := (x.1, L x.1.re x.2)

/-- The stretch is smooth. -/
private theorem contDiff_stretch {L : ℝ → ℂ →L[ℝ] ℂ} (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (stretch L) :=
  contDiff_fst.prodMk ((hL.comp (Complex.reCLM.contDiff.comp contDiff_fst)).clm_apply contDiff_snd)

/-- The normal derivative of a map at a point of the first plane. -/
private def normalDeriv (G : ℂ × ℂ → ℂ × ℂ) (σ : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((fderiv ℝ G (σ, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))

/-- It is the derivative of the normal part on the normal plane. -/
private theorem hasFDerivAt_normalDeriv {G : ℂ × ℂ → ℂ × ℂ} {σ : ℂ}
    (hG : ContDiffAt ℝ ∞ G (σ, 0)) :
    HasFDerivAt (fun n => (G (σ, n)).2) (normalDeriv G σ) 0 :=
  ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _
    (hG.differentiableAt (by simp)).hasFDerivAt).comp (f := fun n : ℂ => (σ, n)) 0
      (((hasFDerivAt_const σ (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ))).congr_fderiv rfl)

/-- One step of the blend: between the stretch and a germ fixing the first plane. -/
private theorem blend_at {L : ℝ → ℂ →L[ℝ] ℂ} (hL : ContDiff ℝ ∞ L) {G K : ℂ × ℂ → ℂ × ℂ}
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {t : ℝ}
    (hG : ∀ᶠ x in 𝓝 ((t : ℂ), (0 : ℂ)), ContDiffAt ℝ ∞ G x ∧ (x.2 = 0 → G x = x))
    (hK : K =ᶠ[𝓝 ((t : ℂ), (0 : ℂ))]
      fun x => stretch L x + β x.1.re • (G x - stretch L x))
    (hdet : ((1 - β t) • L t + β t • normalDeriv G t).det ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ K ((t : ℂ), (0 : ℂ)) ∧
      ∀ᶠ x in 𝓝 ((t : ℂ), (0 : ℂ)), ((K x).2 = 0 ↔ x.2 = 0) ∧ (x.2 = 0 → K x = x) := by
  set p : ℂ × ℂ := ((t : ℂ), (0 : ℂ))
  set K' : ℂ × ℂ → ℂ × ℂ := fun x => stretch L x + β x.1.re • (G x - stretch L x)
  have hsm : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ K' x := hG.mono fun x hx =>
    (contDiff_stretch hL).contDiffAt.add ((hβ.comp (Complex.reCLM.contDiff.comp
      contDiff_fst)).contDiffAt.smul (hx.1.sub (contDiff_stretch hL).contDiffAt))
  have hfix : ∀ᶠ x in 𝓝 p, x.2 = 0 → K' x = x := hG.mono fun x hx h0 => by
    have h1 : stretch L x = x := Prod.ext rfl (by simp [stretch, h0])
    simp [K', h1, hx.2 h0]
  have hTd := (hsm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  set T := fderiv ℝ K' p
  have hTl : ∀ a, T (a, 0) = (a, 0) := fun a => by
    have hl : HasFDerivAt (fun σ : ℂ => (σ, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℂ ℂ) (t : ℂ) :=
      ((hasFDerivAt_id (t : ℂ)).prodMk (hasFDerivAt_const (0 : ℂ) (t : ℂ))).congr_fderiv rfl
    have h2 : (fun σ : ℂ => K' (σ, 0)) =ᶠ[𝓝 (t : ℂ)] fun σ => (σ, 0) :=
      ((continuous_id.prodMk continuous_const).continuousAt.eventually hfix).mono
        fun σ h => h rfl
    exact congrArg (fun A : ℂ →L[ℝ] ℂ × ℂ => A a)
      (((hTd.comp (f := fun σ : ℂ => (σ, (0 : ℂ))) _ hl).congr_of_eventuallyEq h2.symm).unique hl)
  have hTr : ∀ n, (T (0, n)).2 = ((1 - β t) • L t + β t • normalDeriv G t) n := fun n => by
    have hd : HasFDerivAt (fun n => (K' ((t : ℂ), n)).2)
        ((1 - β t) • L t + β t • normalDeriv G t) 0 := by
      refine (((L t).hasFDerivAt.const_smul (1 - β t)).add ((hasFDerivAt_normalDeriv
        hG.self_of_nhds.1).const_smul (β t))).congr_of_eventuallyEq
          (Eventually.of_forall fun n => ?_)
      simp [K', stretch]
      ring
    exact congrArg (fun A : ℂ →L[ℝ] ℂ => A n)
      ((hasFDerivAt_normalDeriv hsm.self_of_nhds).unique hd)
  have hinj : Injective T := (injective_iff_map_eq_zero T).2 fun x hx => by
    rw [show x = (x.1, 0) + (0, x.2) by simp, map_add, hTl] at hx
    have h2 : x.2 = 0 := by
      have h := congrArg Prod.snd hx
      simp only [Prod.snd_add, zero_add, Prod.snd_zero, hTr] at h
      exact (LinearMap.equivOfDetNeZero _ hdet).injective
        (h.trans (map_zero (LinearMap.equivOfDetNeZero _ hdet)).symm)
    have h1 := congrArg Prod.fst hx
    simp only [h2, Prod.mk_zero_zero, map_zero, Prod.fst_zero, add_zero] at h1
    exact Prod.ext h1 h2
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ K p :=
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isLocalDiffeomorphAt_of_injective_fderiv hsm hinj) hK.symm
  refine ⟨hloc, ?_⟩
  obtain ⟨Φ, hp, hΦ⟩ := hloc
  have hp0 : K p = p := (hK.self_of_nhds).trans (hfix.self_of_nhds rfl)
  have hcK : ContinuousAt K p :=
    (hsm.self_of_nhds.continuousAt).congr hK.symm
  have hfix' : ∀ᶠ x in 𝓝 p, x.2 = 0 → K x = x :=
    (hfix.and hK).mono fun x hx h0 => hx.2.trans (hx.1 h0)
  have hto : Tendsto (fun x => (((K x).1, (0 : ℂ)) : ℂ × ℂ)) (𝓝 p) (𝓝 p) := by
    have h : ContinuousAt (fun x => (((K x).1, (0 : ℂ)) : ℂ × ℂ)) p :=
      (continuousAt_fst.comp hcK).prodMk continuousAt_const
    have he : (((K p).1, (0 : ℂ)) : ℂ × ℂ) = p := by rw [hp0]
    rw [ContinuousAt, he] at h
    exact h
  filter_upwards [hfix', hto.eventually hfix', Φ.open_source.mem_nhds hp,
    hto.eventually (Φ.open_source.mem_nhds hp)] with x hx hx' hs hs'
  refine ⟨⟨fun h => ?_, fun h => by rw [hx h]; exact h⟩, hx⟩
  have he : K ((K x).1, 0) = K x := (hx' rfl).trans (Prod.ext rfl h.symm)
  rw [← (Φ.toPartialEquiv.injOn hs' hs) ((hΦ hs').symm.trans (he.trans (hΦ hs)))]

/-- A germ fixing the first plane, seen from nearby points of the axis. -/
private theorem exists_radius {G : ℂ × ℂ → ℂ × ℂ} {A : ℂ →L[ℝ] ℂ} {s : ℝ}
    (hG : ∀ᶠ x in 𝓝 ((s : ℂ), (0 : ℂ)), ContDiffAt ℝ ∞ G x ∧ (x.2 = 0 → G x = x))
    (hA : HasFDerivAt (fun n => (G ((s : ℂ), n)).2) A 0) (hdet : A.det ≠ 0) :
    ∃ r > 0, ∀ t, |t - s| < r →
      (∀ᶠ x in 𝓝 ((t : ℂ), (0 : ℂ)), ContDiffAt ℝ ∞ G x ∧ (x.2 = 0 → G x = x)) ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, ((1 - θ) • A + θ • normalDeriv G t).det ≠ 0 := by
  have hct : ContinuousAt (fun t : ℝ => ((t : ℂ), (0 : ℂ))) s :=
    (Complex.continuous_ofReal.prodMk continuous_const).continuousAt
  have hd : ContinuousAt (fun t : ℝ => fderiv ℝ G ((t : ℂ), (0 : ℂ))) s :=
    ContinuousAt.comp (g := fderiv ℝ G) (f := fun t : ℝ => ((t : ℂ), (0 : ℂ)))
      (hG.self_of_nhds.1.continuousAt_fderiv (by simp)) hct
  have hc : ContinuousAt (fun t : ℝ => normalDeriv G t) s :=
    continuousAt_const.clm_comp (hd.clm_comp continuousAt_const)
  have hs : normalDeriv G s = A := (hasFDerivAt_normalDeriv hG.self_of_nhds.1).unique hA
  have hopen : IsOpen {B : ℂ →L[ℝ] ℂ | B.det ≠ 0} :=
    isOpen_ne_fun ContinuousLinearMap.continuous_det continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen A hdet
  have hA' : ball A ε ∈ 𝓝 (normalDeriv G (s : ℂ)) := by
    rw [hs]
    exact ball_mem_nhds A hε
  have he : ∀ᶠ t : ℝ in 𝓝 s, normalDeriv G (t : ℂ) ∈ ball A ε := hc.eventually_mem hA'
  have hg : ∀ᶠ t : ℝ in 𝓝 s, ∀ᶠ x in 𝓝 ((t : ℂ), (0 : ℂ)),
      ContDiffAt ℝ ∞ G x ∧ (x.2 = 0 → G x = x) :=
    hct.eventually
      (eventually_eventually_nhds.2 hG)
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff.1 (he.and hg)
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hrs (y := t) (by rwa [Real.dist_eq])
  refine ⟨h2, fun θ hθ => ?_⟩
  have hm : (1 - θ) • A + θ • normalDeriv G (t : ℂ) ∈ ball A ε :=
    convex_ball A ε (mem_ball_self hε) h1 (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel _ _)
  exact hball hm

/-- **Germs at the ends extend along the segment** to local diffeomorphisms which fix the first
plane and only send that plane to it. -/
theorem exists_blend {G₁ G₂ : ℂ × ℂ → ℂ × ℂ} {A₁ A₂ : ℂ →L[ℝ] ℂ}
    (h₁ : ∀ᶠ x in 𝓝 ((-1 : ℂ), (0 : ℂ)), ContDiffAt ℝ ∞ G₁ x ∧ (x.2 = 0 → G₁ x = x))
    (h₂ : ∀ᶠ x in 𝓝 ((1 : ℂ), (0 : ℂ)), ContDiffAt ℝ ∞ G₂ x ∧ (x.2 = 0 → G₂ x = x))
    (hA₁ : HasFDerivAt (fun n => (G₁ (-1, n)).2) A₁ 0)
    (hA₂ : HasFDerivAt (fun n => (G₂ (1, n)).2) A₂ 0) (hA : 0 < A₁.det * A₂.det) :
    ∃ K : ℂ × ℂ → ℂ × ℂ, K =ᶠ[𝓝 ((-1 : ℂ), (0 : ℂ))] G₁ ∧ K =ᶠ[𝓝 ((1 : ℂ), (0 : ℂ))] G₂ ∧
      ∀ t : ℝ, t ∈ Icc (-1) 1 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ K ((t : ℂ), (0 : ℂ)) ∧
        ∀ᶠ x in 𝓝 ((t : ℂ), (0 : ℂ)), ((K x).2 = 0 ↔ x.2 = 0) ∧ (x.2 = 0 → K x = x) := by
  obtain ⟨P, hPc, hPd, hP0, hP1⟩ := exists_planePath hA
  let L : ℝ → ℂ →L[ℝ] ℂ := fun t => P (2 * t + 1 / 2)
  have hL : ContDiff ℝ ∞ L := hPc.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hL1 : ∀ t : ℝ, t ≤ -1 / 4 → L t = A₁ := fun t ht => hP0 _ (by linarith)
  have hL2 : ∀ t : ℝ, 1 / 4 ≤ t → L t = A₂ := fun t ht => hP1 _ (by linarith)
  obtain ⟨r₁, hr₁, hg₁⟩ := exists_radius (s := -1) (by simpa using h₁) (by simpa using hA₁)
    (left_ne_zero_of_mul hA.ne')
  obtain ⟨r₂, hr₂, hg₂⟩ := exists_radius (s := 1) (by simpa using h₂) (by simpa using hA₂)
    (right_ne_zero_of_mul hA.ne')
  let r := min (min r₁ r₂) (1 / 2)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (by norm_num)
  have hr' : r ≤ 1 / 2 := min_le_right _ _
  have hle₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  let b₁ : ContDiffBump (-1 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let b₂ : ContDiffBump (1 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let K : ℂ × ℂ → ℂ × ℂ := fun x => stretch L x + b₁ x.1.re • (G₁ x - stretch L x) +
    b₂ x.1.re • (G₂ x - stretch L x)
  have hre : ∀ {s : ℝ} {p : ℝ → Prop}, (∀ᶠ t in 𝓝 s, p t) →
      ∀ᶠ x in 𝓝 ((s : ℂ), (0 : ℂ)), p x.1.re := fun h =>
    (Complex.continuous_re.comp continuous_fst).continuousAt.eventually
      (by simpa only [comp_apply, Complex.ofReal_re] using h)
  have hz₁ : ∀ s : ℝ, r / 2 < |s + 1| → ∀ᶠ t in 𝓝 s, b₁ t = 0 := fun s hs =>
    (((continuous_id.add continuous_const).abs.continuousAt).eventually_const_lt hs).mono
      fun t ht => b₁.zero_of_le_dist (by
        rw [Real.dist_eq, sub_neg_eq_add]; exact le_of_lt ht)
  have hz₂ : ∀ s : ℝ, r / 2 < |s - 1| → ∀ᶠ t in 𝓝 s, b₂ t = 0 := fun s hs =>
    (((continuous_id.sub continuous_const).abs.continuousAt).eventually_const_lt hs).mono
      fun t ht => b₂.zero_of_le_dist (by rw [Real.dist_eq]; exact le_of_lt ht)
  refine ⟨K, ?_, ?_, fun t ht => ?_⟩
  · have h := (hre (b₁.eventuallyEq_one)).and (hre (hz₂ (-1) (by norm_num; linarith)))
    simp only [Complex.ofReal_neg, Complex.ofReal_one] at h
    filter_upwards [h] with x hx
    simp only [K, hx.1, hx.2, Pi.one_apply, one_smul, zero_smul, add_zero, add_sub_cancel]
  · have h := (hre (b₂.eventuallyEq_one)).and (hre (hz₁ 1 (by norm_num; linarith)))
    simp only [Complex.ofReal_one] at h
    filter_upwards [h] with x hx
    simp only [K, hx.1, hx.2, Pi.one_apply, one_smul, zero_smul, add_zero, add_sub_cancel]
  · rcases lt_or_ge |t + 1| r with h | h
    · obtain ⟨hg, hd⟩ := hg₁ t (by rw [sub_neg_eq_add]; linarith)
      have ht' : t < -1 / 4 := by linarith [(abs_lt.1 h).2]
      refine blend_at hL b₁.contDiff hg ?_ ?_
      · filter_upwards [hre (hz₂ t (by rw [abs_of_neg (by linarith)]; linarith))] with x hx
        simp [K, hx]
      · rw [hL1 t ht'.le]
        exact hd _ ⟨b₁.nonneg, b₁.le_one⟩
    rcases lt_or_ge |t - 1| r with h' | h'
    · obtain ⟨hg, hd⟩ := hg₂ t (h'.trans_le hle₂)
      have ht' : 1 / 4 < t := by linarith [(abs_lt.1 h').1]
      refine blend_at hL b₂.contDiff hg ?_ ?_
      · filter_upwards [hre (hz₁ t (by linarith))] with x hx
        simp [K, hx]
      · rw [hL2 t ht'.le]
        exact hd _ ⟨b₂.nonneg, b₂.le_one⟩
    refine blend_at hL (β := fun _ => 0) contDiff_const
      (G := stretch L) (Eventually.of_forall fun x => ⟨(contDiff_stretch hL).contDiffAt,
        fun h0 => Prod.ext rfl (by simp [stretch, h0])⟩) ?_ ?_
    · filter_upwards [hre (hz₁ t (by linarith)), hre (hz₂ t (by linarith))] with x hx hx'
      simp [K, hx, hx']
    · convert hPd (2 * t + 1 / 2) using 2
      ext n
      simp [L]

end HandleCalculus.Wall
