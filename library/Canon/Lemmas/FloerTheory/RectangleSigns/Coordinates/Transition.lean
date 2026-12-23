/-
A coordinate of a second chart family along a curve of readings.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Space

/-!
# Coordinates of other chart families along curves of readings

Along a differentiable curve of readings in one chart family, a coordinate at an interior point of
a second chart family, at another height, is a differentiable function.  The point of the first
strip over a point of the second one moves differentiably, as the translation in the band has
positive speed, and the sections are smooth inside the strip.

## Main results

* `FloerTheory.RectangleSigns.exists_hasDerivAt_bandInverse`: the moving point.
* `FloerTheory.RectangleSigns.hasDerivAt_rep_moving`: sections at a moving point.
* `FloerTheory.RectangleSigns.exists_hasDerivAt_coordinate`: the coordinate.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **The point over a moving point**: it moves differentiably with the translation. -/
theorem exists_hasDerivAt_bandInverse {h : ℝ} (hh : 0 < h) {δ P : ℝ → ℝ} {δ' P' s₀ t₀ : ℝ}
    (hδ : HasDerivAt δ δ' s₀) (hP : HasDerivAt P P' s₀) (hr : |δ s₀| < bandRadius h)
    (h₀ : t₀ + δ s₀ * rectangleBandWeight h t₀ = P s₀) :
    ∃ (T : ℝ → ℝ) (T' : ℝ), HasDerivAt T T' s₀ ∧ T s₀ = t₀ ∧
      ∀ᶠ s in 𝓝 s₀, T s + δ s * rectangleBandWeight h (T s) = P s := by
  set c := rectangleBandWeight h t₀ with hc
  set k := bandSpeed h (δ s₀) t₀ with hk
  have hk0 : k ≠ 0 := by
    have := half_le_bandSpeed hh hr t₀
    intro h0
    rw [← hk, h0] at this
    norm_num at this
  set Θ : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, z.2 + z.1 * rectangleBandWeight h z.2) with hΘ
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (k • ContinuousLinearMap.snd ℝ ℝ ℝ + c • ContinuousLinearMap.fst ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (k⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ)))
    (fun z => by simp [hk0]) (fun z => by simp [hk0])
  have hs : HasStrictFDerivAt Θ (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (δ s₀, t₀) := by
    have hw : HasStrictDerivAt (rectangleBandWeight h) (deriv (rectangleBandWeight h) t₀) t₀ :=
      contDiff_bandWeight.contDiffAt.hasStrictDerivAt (by simp)
    have h1 : HasStrictFDerivAt (fun z : ℝ × ℝ => rectangleBandWeight h z.2) _ (δ s₀, t₀) :=
      HasStrictDerivAt.comp_hasStrictFDerivAt (f := Prod.snd)
        (f' := ContinuousLinearMap.snd ℝ ℝ ℝ) (δ s₀, t₀) hw hasStrictFDerivAt_snd
    refine ((hasStrictFDerivAt_fst (p := (δ s₀, t₀))).prodMk
      ((hasStrictFDerivAt_snd (p := (δ s₀, t₀))).add
        ((hasStrictFDerivAt_fst (p := (δ s₀, t₀))).mul h1))).congr_fderiv ?_
    ext <;> simp [e, hc, hk, bandSpeed, mul_comm]
  have hb : Θ (δ s₀, t₀) = (δ s₀, P s₀) := Prod.ext rfl h₀
  set inv := hs.localInverse Θ e (δ s₀, t₀)
  have hinv : HasStrictFDerivAt inv (e.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (δ s₀, P s₀) :=
    hb ▸ hs.to_localInverse
  have hcurve := hinv.hasFDerivAt.comp_hasDerivAt s₀ (hδ.prodMk hP)
  refine ⟨fun s => (inv (δ s, P s)).2, _, hcurve.snd, ?_, ?_⟩
  · show (inv (δ s₀, P s₀)).2 = t₀
    rw [← hb]
    exact congrArg Prod.snd hs.localInverse_apply_image
  · filter_upwards [(hδ.continuousAt.prodMk hP.continuousAt).eventually
      (hb ▸ hs.eventually_right_inverse)] with s hs'
    have h1 : (inv (δ s, P s)).1 = δ s := congrArg Prod.fst hs'
    have h2 := congrArg Prod.snd hs'
    simp only [hΘ] at h2
    rw [h1] at h2
    exact h2

/-- A function times a continuous one that vanishes with it to first order. -/
theorem hasDerivAt_sub_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℝ → F}
    {s₀ : ℝ} (hk : ContinuousAt k s₀) : HasDerivAt (fun s => (s - s₀) • k s) (k s₀) s₀ := by
  refine hasDerivAt_iff_isLittleO.2 ?_
  have h0 : (fun s => k s - k s₀) =o[𝓝 s₀] fun _ => (1 : ℝ) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hk)
  refine ((Asymptotics.isBigO_refl (fun s => s - s₀) (𝓝 s₀)).smul_isLittleO h0).congr ?_ ?_
  · intro s; simp [smul_sub]
  · intro s; simp

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h}

/-- **Sections at a moving point.**  A differentiable curve of sections is differentiable at a
moving point where the first of them is. -/
theorem hasDerivAt_rep_moving {ξ : ℝ → RectangleW d hh} {η : RectangleW d hh} {p : ℝ → ℝ × ℝ}
    {p' : ℝ × ℝ} {s₀ : ℝ} (hξ : HasDerivAt ξ η s₀) (hp : HasDerivAt p p' s₀)
    (hd : DifferentiableAt ℝ (Punctured.rep (ξ s₀)) (p s₀)) (hin : p s₀ ∈ interior strip) :
    HasDerivAt (fun s => Punctured.rep (ξ s) (p s))
      (fderiv ℝ (Punctured.rep (ξ s₀)) (p s₀) p' + Punctured.rep η (p s₀)) s₀ := by
  have h1 : HasDerivAt (fun s => Punctured.rep (ξ s₀) (p s))
      (fderiv ℝ (Punctured.rep (ξ s₀)) (p s₀) p') s₀ := hd.hasFDerivAt.comp_hasDerivAt s₀ hp
  have h2 : HasDerivAt (fun s => (s - s₀) • Punctured.rep η (p s))
      (Punctured.rep η (p s₀)) s₀ :=
    hasDerivAt_sub_smul (ContinuousAt.comp (g := Punctured.rep η)
      (((Punctured.continuousOn_rep η).mono Punctured.interior_strip_subset).continuousAt
        (isOpen_interior.mem_nhds hin)) hp.continuousAt)
  obtain ⟨K, -, hle⟩ := Punctured.exists_norm_rep_le (d := d) (hC := isSpaced_pair hh) (p := 4)
    (by norm_num) (by norm_num)
  have h3 : HasDerivAt (fun s => Punctured.rep (ξ s - ξ s₀ - (s - s₀) • η) (p s)) 0 s₀ := by
    refine hasDerivAt_iff_isLittleO.2 (Asymptotics.IsBigO.trans_isLittleO ?_
      (hasDerivAt_iff_isLittleO.1 hξ))
    exact Asymptotics.IsBigO.of_bound K (Eventually.of_forall fun s => by
      simpa using hle (ξ s - ξ s₀ - (s - s₀) • η) (p s))
  refine (((h1.add h2).add h3).congr_of_eventuallyEq ?_).congr_deriv (add_zero _)
  · refine Eventually.of_forall fun s => ?_
    simp only [Pi.add_apply, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
    abel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))} {h' : ℝ} {hh' : 1 / 5 ≤ h'}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {δ δ' : ℝ} {ξ : RectangleW d hh}
  {ξ' : RectangleW d hh'}

/-- **The coordinate of a second chart family along a curve of readings.** -/
theorem exists_hasDerivAt_coordinate {u : M}
    (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ)
    (hr' : IsRectangleReading a b c e J u.1 hh' Φ' Ψ' δ' ξ') {γ : ℝ → ℝ × RectangleW d hh}
    {t : ℝ} {η : RectangleW d hh} {s₀ : ℝ} (hγ : HasDerivAt γ (t, η) s₀) (hγ₀ : γ s₀ = (δ, ξ))
    (α : ℝ) {p₁ : ℝ × ℝ} (hp₁ : p₁ ∈ interior strip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    ∃ (G : ℝ → ℝ) (m : ℝ), HasDerivAt G m s₀ ∧ ∀ᶠ s in 𝓝 s₀, ∀ w : M,
      IsRectangleReading a b c e J w.1 hh Φ Ψ (γ s).1 (γ s).2 →
        rectangleCoordinate h' Ψ' α p₁ ℓ w.1 = G s := by
  obtain ⟨x, y, z, v, V, W, ρ, R, hsm, hc, hq, hδ, hs, -⟩ := hr
  obtain ⟨x', y', z', v', V', W', ρ', R', -, hc', hq', -, hs', -⟩ := hr'
  rw [Punctured.interior_strip_eq_openStrip] at hp₁
  have hfst : HasDerivAt (fun s => (γ s).1) t s₀ := hγ.fst
  set P : ℝ → ℝ := fun s => p₁.2 + (h + (γ s).1 - h') * rectangleBandWeight h' p₁.2
  have hP : HasDerivAt P (t * rectangleBandWeight h' p₁.2) s₀ :=
    ((((hfst.const_add h).sub_const h').mul_const _).const_add _)
  obtain ⟨q₀, hq₀, hq₀e⟩ := exists_bandPoint_eq hc.height_pos δ
    (q := (p₁.1, P s₀)) ⟨hp₁.1, mem_univ _⟩
  have hδ₀ : (γ s₀).1 = δ := by rw [hγ₀]
  have hq₁ : q₀.1 = p₁.1 := (congrArg Prod.fst hq₀e :)
  have hq₂ : q₀.2 + (γ s₀).1 * rectangleBandWeight h q₀.2 = P s₀ := by
    rw [hδ₀]
    exact congrArg Prod.snd hq₀e
  obtain ⟨T, T', hT, hT₀, hTeq⟩ := exists_hasDerivAt_bandInverse hc.height_pos hfst hP
    (hδ₀.symm ▸ hδ) hq₂
  set p : ℝ → ℝ × ℝ := fun s => (p₁.1, T s)
  have hp : HasDerivAt p (0, T') s₀ := (hasDerivAt_const s₀ p₁.1).prodMk hT
  have hp₀ : p s₀ = q₀ := Prod.ext hq₁.symm hT₀
  have hstr : ∀ s, p s ∈ rectangleStrip h := fun s =>
    openStrip_subset_rectangleStrip h ⟨hp₁.1, mem_univ _⟩
  have hsmooth : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip :=
    hc.contDiffOn_rep_band hs (contMDiffOn_stripForm_openStrip (u := u.1.2)
      (hsm.2.2.smooth.mono fun w hw =>
        ⟨ball_subset_closedBall hw, disjoint_left.1 (disjoint_ball_rectangleCorners u.1.1) hw⟩))
  have hsnd : HasDerivAt (fun s => (γ s).2) η s₀ := hγ.snd
  have hf := hasDerivAt_rep_moving (ξ := fun s => (γ s).2) hsnd hp
    (by rw [hγ₀, hp₀]
        exact (hsmooth.contDiffAt (isOpen_openStrip.mem_nhds hq₀)).differentiableAt (by simp))
    (by rw [Punctured.interior_strip_eq_openStrip]; exact ⟨hp₁.1, mem_univ _⟩)
  obtain ⟨r, hr₀, hle⟩ := hs.1
  have hV : (q₀, Punctured.rep ξ q₀) ∈ V := hc.subset_source
    ⟨openStrip_subset_rectangleStrip h hq₀,
      mem_ball_zero_iff.2 ((hle q₀ (openStrip_subset_rectangleStrip h hq₀)).trans_lt hr₀)⟩
  have hW : (p₁, Φ (q₀, Punctured.rep ξ q₀)) ∈ W' := by
    rw [← hs.2 q₀ (openStrip_subset_rectangleStrip h hq₀), hq₀e]
    have h1 := (inverse_reading hc' hs' (openStrip_subset_rectangleStrip h' hp₁)).1
    rwa [show bandPoint h' δ' p₁ = (p₁.1, P s₀) from
      Prod.ext rfl (by simp [bandPoint, P, hδ₀, ← hq, hq'])] at h1
  have hτm : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (Ψ' ∘ fun z : (ℝ × ℝ) × (Fin d → ℂ) => (p₁, Φ z)) (q₀, Punctured.rep ξ q₀) :=
    (hc'.contMDiffOn_inverse.contMDiffAt (hc'.isOpen_target.mem_nhds hW)).comp
      (q₀, Punctured.rep ξ q₀) (contMDiffAt_const.prodMk
        (hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hV)))
  have hτ : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × (Fin d → ℂ) => Ψ' (p₁, Φ z))
      (q₀, Punctured.rep ξ q₀) :=
    (contMDiffAt_iff_contDiffAt.1 hτm).differentiableAt (by simp)
  have hcomp : HasDerivAt (fun s => Ψ' (p₁, Φ (p s, Punctured.rep (γ s).2 (p s)))) _ s₀ :=
    hτ.hasFDerivAt.comp_hasDerivAt_of_eq s₀ (hp.prodMk hf) (by rw [hγ₀, hp₀])
  refine ⟨fun s => α * (h + (γ s).1) + ℓ (Ψ' (p₁, Φ (p s, Punctured.rep (γ s).2 (p s)))), _,
    ((hfst.const_add h).const_mul α).add (ℓ.hasFDerivAt.comp_hasDerivAt s₀ hcomp), ?_⟩
  filter_upwards [hTeq] with s hs₁
  rintro w ⟨x₁, y₁, z₁, v₁, V₁, W₁, ρ₁, R₁, -, -, hw, -, hws, -⟩
  show α * w.1.1 + ℓ (Ψ' (p₁, stripForm w.1.2 (bandPoint h' (w.1.1 - h') p₁))) = _
  rw [hw, ← hws.2 (p s) (hstr s)]
  congr 5
  exact Prod.ext rfl (by simpa [bandPoint, p, P] using hs₁.symm)

end FloerTheory.RectangleSigns

end
