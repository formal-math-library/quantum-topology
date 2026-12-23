/-
Legs to the centre of a star.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.BridgedLoops
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.ConnectedStrip

/-!
# Legs to the centre of a star

A closed set of a surface is a star of rays about a point.  A component of its complement that comes
to this point holds a curve that begins in a given chart of its edge and ends at the point, along a
new ray: a strip leads to the edge of a small disc about the point, and a radius of the disc
continues its middle.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_sdiff_of_radial`: a connected set that is radial near
  a point stays connected without a small disc about it.
* `FurtherProofs.ContactClass.exists_starLeg`: the curve.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A connected set that is radial in a disc about a point outside it stays connected without a
smaller disc: it is pushed out of it. -/
theorem isPreconnected_sdiff_of_radial {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] {U : Set Y} (hU : IsPreconnected U) (φ : OpenPartialHomeomorph E Y) {ρ : ℝ}
    (hρ : 0 < ρ) (hφ : closedBall 0 (2 * ρ) ⊆ φ.source)
    (hcl : IsClosed (φ '' closedBall 0 (2 * ρ))) (h0 : φ 0 ∉ U)
    (hrad : ∀ z ∈ closedBall (0 : E) (2 * ρ), φ z ∈ U → ∀ c : ℝ, 0 < c →
      c • z ∈ closedBall (0 : E) (2 * ρ) → φ (c • z) ∈ U) :
    IsPreconnected (U \ φ '' closedBall 0 ρ) := by
  classical
  let p : E → E := fun z => (1 / 2 + ρ / ‖z‖) • z
  have hc : ∀ z : E, 0 < 1 / 2 + ρ / ‖z‖ := fun z => by positivity
  have hp : ∀ z : E, z ≠ 0 → ‖p z‖ = ‖z‖ / 2 + ρ := fun z hz => by
    have := norm_ne_zero_iff.2 hz
    rw [norm_smul, Real.norm_of_nonneg (hc z).le]
    field_simp
  have hpm : ∀ z ∈ closedBall (0 : E) (2 * ρ), z ≠ 0 → p z ∈ closedBall (0 : E) (2 * ρ) :=
    fun z hz h => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      linarith [hp z h]
  have hsub : closedBall (0 : E) ρ ⊆ closedBall 0 (2 * ρ) := closedBall_subset_closedBall (
    le_mul_of_one_le_left hρ.le one_le_two)
  have hne : ∀ z : E, φ z ∈ U → z ≠ 0 := fun z hz h => h0 (h ▸ hz)
  let f : Y → Y := fun y => if y ∈ φ '' closedBall 0 (2 * ρ) then φ (p (φ.symm y)) else y
  have hf1 : ∀ z ∈ closedBall (0 : E) (2 * ρ), f (φ z) = φ (p z) := fun z hz => by
    simp only [f, if_pos (mem_image_of_mem φ hz), φ.left_inv (hφ hz)]
  have hf : f '' U = U \ φ '' closedBall 0 ρ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases h : x ∈ φ '' closedBall 0 (2 * ρ)
      · obtain ⟨z, hz, rfl⟩ := h
        have hz0 := hne z hx
        rw [hf1 z hz]
        refine ⟨hrad z hz hx _ (hc z) (hpm z hz hz0), fun ⟨w, hw, he⟩ => ?_⟩
        have h1 := φ.injOn (hφ (hsub hw)) (hφ (hpm z hz hz0)) he
        rw [h1, mem_closedBall_zero_iff, hp z hz0] at hw
        exact hw.not_gt (lt_add_of_pos_left _ (div_pos (norm_pos_iff.2 hz0) zero_lt_two))
      · simp only [f, if_neg h]
        exact ⟨hx, fun h' => h (image_mono hsub h')⟩
    · rintro ⟨hy, hyK⟩
      by_cases h : y ∈ φ '' closedBall 0 (2 * ρ)
      · obtain ⟨z, hz, rfl⟩ := h
        have hz1 : ρ < ‖z‖ := by
          by_contra! hle
          exact hyK (mem_image_of_mem φ (mem_closedBall_zero_iff.2 hle))
        have hz2 := mem_closedBall_zero_iff.1 hz
        have hz0 : ‖z‖ ≠ 0 := (hρ.trans_le hz1.le).ne'
        have hc' : 0 < 2 * (‖z‖ - ρ) / ‖z‖ := div_pos (mul_pos zero_lt_two (sub_pos.2 hz1))
            (hρ.trans_le hz1.le)
        have hn : ‖(2 * (‖z‖ - ρ) / ‖z‖) • z‖ = 2 * (‖z‖ - ρ) := by
          rw [norm_smul, Real.norm_of_nonneg hc'.le, div_mul_cancel₀ _ hz0]
        have hm : (2 * (‖z‖ - ρ) / ‖z‖) • z ∈ closedBall (0 : E) (2 * ρ) := by
          rw [mem_closedBall_zero_iff, hn]
          linarith
        refine ⟨_, hrad z hz hy _ hc' hm, ?_⟩
        rw [hf1 _ hm]
        congr 1
        simp only [p, hn, smul_smul]
        rw [show (1 / 2 + ρ / (2 * (‖z‖ - ρ))) * (2 * (‖z‖ - ρ) / ‖z‖) = 1 by
          have : ‖z‖ - ρ ≠ 0 := (sub_pos.2 hz1).ne'
          field_simp
          exact sub_add_cancel _ _, one_smul]
      · exact ⟨y, hy, if_neg h⟩
  rw [← hf]
  refine hU.image f (ContinuousOn.if (p := (· ∈ φ '' closedBall 0 (2 * ρ))) ?_ ?_
    continuousOn_id)
  · rintro a ⟨haU, ha⟩
    obtain ⟨z, hz, rfl⟩ := hcl.frontier_subset ha
    have h1 : 2 * ρ ≤ ‖z‖ := by
      by_contra! hlt
      refine ha.2 (mem_interior.2 ⟨φ '' ball 0 (2 * ρ), image_mono ball_subset_closedBall,
        φ.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hφ),
        mem_image_of_mem φ (mem_ball_zero_iff.2 hlt)⟩)
    have h2 : ‖z‖ = 2 * ρ := (mem_closedBall_zero_iff.1 hz).antisymm h1
    rw [φ.left_inv (hφ hz)]
    simp only [p, h2]
    rw [show 1 / 2 + ρ / (2 * ρ) = 1 by field_simp; norm_num, one_smul]
  · rintro a ⟨haU, ha⟩
    rw [show closure {a | a ∈ φ '' closedBall 0 (2 * ρ)} = φ '' closedBall 0 (2 * ρ) from
      hcl.closure_eq] at ha
    obtain ⟨z, hz, rfl⟩ := ha
    have hz0 := hne z haU
    have h1 : ContinuousAt p z := by
      have := norm_ne_zero_iff.2 hz0
      exact ContinuousAt.smul (by fun_prop (disch := assumption)) continuousAt_id
    have h2 : φ.symm (φ z) = z := φ.left_inv (hφ hz)
    have h3 : ContinuousAt (fun y => φ (p (φ.symm y))) (φ z) := by
      refine ContinuousAt.comp (g := φ) (f := fun y => p (φ.symm y)) ?_ (ContinuousAt.comp (g := p)
        (f := φ.symm) (by rwa [h2]) (φ.continuousAt_symm (φ.map_source (hφ hz))))
      rw [h2]
      exact φ.continuousAt (hφ (hpm z hz hz0))
    exact h3.continuousWithinAt

/-- A component off a star is radial in a disc about the centre of the star. -/
theorem smul_mem_of_star {X : Type*} [TopologicalSpace X] {O Γ : Set X} {A : Set ℂ} {χ : ℂ → X}
    {r : ℝ} (hχ : ContinuousOn χ (ball 0 r)) (hO : ∀ z ∈ ball (0 : ℂ) r, χ z ∈ O)
    (hΓ : ∀ z ∈ ball (0 : ℂ) r, χ z ∈ Γ ↔ ∃ b ∈ A, ∃ t : ℝ, 0 ≤ t ∧ z = t * b) {x : X} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) (hzU : χ z ∈ connectedComponentIn (O \ Γ) x) {c : ℝ} (hc : 0 < c)
    (hcz : c • z ∈ ball (0 : ℂ) r) : χ (c • z) ∈ connectedComponentIn (O \ Γ) x := by
  have hsub : segment ℝ z (c • z) ⊆ ball 0 r := (convex_ball 0 r).segment_subset hz hcz
  rw [connectedComponentIn_eq hzU]
  refine ((convex_segment z (c • z)).isPreconnected.image χ (hχ.mono hsub)
    |>.subset_connectedComponentIn (mem_image_of_mem χ (left_mem_segment ℝ _ _)) ?_)
    (mem_image_of_mem χ (right_mem_segment ℝ _ _))
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨hO w (hsub hw), fun hwΓ => (connectedComponentIn_subset _ _ hzU).2 ((hΓ z hz).2 ?_)⟩
  obtain ⟨b, hb, t, ht, hwb⟩ := (hΓ w (hsub hw)).1 hwΓ
  obtain ⟨d, e, hd, he, hde, rfl⟩ := hw
  have hpos : 0 < d + e * c := by
    rcases hd.eq_or_lt with rfl | h
    · rw [zero_add] at hde
      simpa [hde] using hc
    · positivity
  refine ⟨b, hb, t / (d + e * c), by positivity, ?_⟩
  have h1 : ((d + e * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff h1, ← hwb]
  simp only [Complex.real_smul]
  push_cast
  ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [T2Space X]

omit [IsManifold (𝓡 2) ∞ X] [T2Space X] in
/-- A curve that follows a local diffeomorphism along an immersed curve is smooth and immersed. -/
theorem immersed_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : ℝ → X}
    {f : F → X} {γ : ℝ → F} {s : ℝ} {v : F} (he : l =ᶠ[𝓝 s] fun s => f (γ s))
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, F) (𝓡 2) ∞ f (γ s)) (hγ : ContDiffAt ℝ ∞ γ s)
    (hv : HasDerivAt γ v s) (h0 : v ≠ 0) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ l s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) l s (1 : ℝ) ≠ 0 := by
  have h1 := curve_comp_immersed hf.contMDiffAt
    (hf.mfderivToContinuousLinearEquiv (by simp)).injective hγ hv h0
  refine ⟨h1.1.congr_of_eventuallyEq he, ?_⟩
  rw [he.mfderiv_eq]
  exact h1.2

/-- **A leg to the centre of a star.**  The closed set `Γ` is a star of rays at the centre of the
chart `χ`.  If a component `U` of `O \ Γ` comes to the centre, a curve runs through it from a chart
`P` in which it is the right half plane to the centre, along a new ray in the end. -/
theorem exists_starLeg {O Γ : Set X} (hO : IsOpen O) (hΓ : IsClosed Γ) {A : Set ℂ} {χ : ℂ → X}
    (hχ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ 0) (hχO : χ 0 ∈ O) (hA0 : A.Nonempty)
    (hstar : ∀ᶠ z in 𝓝 (0 : ℂ), χ z ∈ Γ ↔ ∃ b ∈ A, ∃ t : ℝ, 0 ≤ t ∧ z = t * b)
    {x : X} {U : Set X} (hUdef : U = connectedComponentIn (O \ Γ) x) (hw : χ 0 ∈ closure U)
    {P : ℝ × ℝ → X} {η : ℝ} (hη : 0 < η)
    (hP : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ P p)
    (hPi : InjOn P (Ioo (-η) η ×ˢ Ioo (-η) η))
    (hPU : ∀ p ∈ Ioo (-η) η ×ˢ Ioo (-η) η, P p ∈ U ↔ 0 < p.1) (hPχ : P 0 ≠ χ 0) :
    ∃ (l : ℝ → X) (ℓ : ℝ) (b : ℂ), 0 < ℓ ∧ ‖b‖ = 1 ∧ b ∉ A ∧
      (∀ s ∈ Icc 0 ℓ, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ l s ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) l s (1 : ℝ) ≠ 0) ∧ InjOn l (Icc 0 ℓ) ∧ (∀ s ∈ Ioo 0 ℓ, l s ∈ U) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), l s = P (s, 0)) ∧ ∀ᶠ s in 𝓝 (0 : ℝ), l (ℓ - s) = χ ((s / 3 : ℝ) * b) := by
  classical
  have : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  obtain ⟨Φ, hΦ0, hΦ⟩ := hχ
  let φ := Φ.toOpenPartialHomeomorph
  have h00 : (0 : ℝ × ℝ) ∈ Ioo (-η) η ×ˢ Ioo (-η) η := by simp [hη]
  -- a disc about the centre in which the star is seen, off a part of the first chart
  obtain ⟨V, W, hVo, hWo, hPV, hχW, hVW⟩ := t2_separation hPχ
  have hχc : ContinuousAt χ 0 :=
    (φ.continuousAt hΦ0).congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ0)).symm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem
    (Φ.open_source.mem_nhds hΦ0) (hχc.preimage_mem_nhds (hO.mem_nhds hχO))) (inter_mem hstar
    (hχc.preimage_mem_nhds (hWo.mem_nhds hχW))))
  have hrs : ball 0 r ⊆ φ.source := fun z hz => (hball hz).1.1
  have hχφ : ∀ z ∈ ball (0 : ℂ) r, χ z = φ z := fun z hz => hΦ (hrs hz)
  have hloc : ∀ z ∈ ball (0 : ℂ) r, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ χ z := fun z hz =>
    ⟨Φ, hrs hz, hΦ⟩
  have hinj : InjOn χ (ball 0 r) := fun z hz w hw h =>
    φ.injOn (hrs hz) (hrs hw) (by rwa [← hχφ z hz, ← hχφ w hw])
  have hrad : ∀ z ∈ ball (0 : ℂ) r, χ z ∈ U → ∀ c : ℝ, 0 < c → c • z ∈ ball (0 : ℂ) r →
      χ (c • z) ∈ U := by
    subst hUdef
    exact fun z hz hzU c hc hcz => smul_mem_of_star
      (fun z hz => (hloc z hz).contMDiffAt.continuousAt.continuousWithinAt)
      (fun z hz => (hball hz).1.2) (fun z hz => (hball hz).2.1) hz hzU hc hcz
  have hUo : IsOpen U := hUdef ▸ (hO.sdiff hΓ).connectedComponentIn
  have hUc : IsPreconnected U := hUdef ▸ isPreconnected_connectedComponentIn
  have hUΓ : ∀ y ∈ U, y ∉ Γ := fun y hy => (connectedComponentIn_subset _ _ (hUdef ▸ hy)).2
  have h0r : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have h0U : χ 0 ∉ U := fun h => hUΓ _ h (((hball h0r).2.1).2
    ⟨hA0.some, hA0.some_mem, 0, le_rfl, by simp⟩)
  -- a direction in which the component comes to the centre
  have hnorm : ∀ {τ : ℝ} (θ : ℝ), 0 ≤ τ → ‖Manifold.polar 1 (τ, θ)‖ = τ := fun θ hτ =>
    Manifold.norm_polar 1 hτ
  have hray : ∀ θ : ℝ, ∀ σ ∈ Ioo 0 r, χ (Manifold.polar 1 (σ, θ)) ∈ U → ∀ τ ∈ Ioo 0 r,
      χ (Manifold.polar 1 (τ, θ)) ∈ U := fun θ σ hσ h τ hτ => by
    have h1 : (τ / σ) • Manifold.polar 1 (σ, θ) = Manifold.polar 1 (τ, θ) := by
      have : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.1.ne'
      simp only [Manifold.polar, Complex.real_smul, Complex.ofReal_div]
      field_simp
    exact h1 ▸ hrad _ (mem_ball_zero_iff.2 ((hnorm θ hσ.1.le).trans_lt hσ.2)) h _
      (div_pos hτ.1 hσ.1) (h1 ▸ mem_ball_zero_iff.2 ((hnorm θ hτ.1.le).trans_lt hτ.2))
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀U⟩ := mem_closure_iff.1 hw (φ '' ball 0 r)
    (φ.isOpen_image_of_subset_source isOpen_ball hrs) ⟨0, h0r, (hχφ 0 h0r).symm⟩
  rw [← hχφ z₀ hz₀] at hz₀U
  have hz₀0 : z₀ ≠ 0 := fun h => h0U (h ▸ hz₀U)
  let θ₀ : ℝ := z₀.arg
  have hθ₀ : Manifold.polar 1 (‖z₀‖, θ₀) = z₀ := by
    rw [Manifold.polar, one_mul]
    exact Complex.norm_mul_exp_arg_mul_I z₀
  have hray₀ := hray θ₀ ‖z₀‖ ⟨norm_pos_iff.2 hz₀0, mem_ball_zero_iff.1 hz₀⟩ (by rwa [hθ₀])
  let ρ : ℝ := r / 4
  have hρ : 0 < ρ := by positivity
  have hρr : 4 * ρ = r := by ring
  -- the component without a small disc
  have hK : IsClosed (χ '' closedBall 0 ρ) :=
    ((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn fun z hz =>
      (hloc z (closedBall_subset_ball (by linarith) hz)).contMDiffAt.continuousAt
        |>.continuousWithinAt).isClosed
  have hU'c : IsPreconnected (U \ χ '' closedBall 0 ρ) := by
    have h2 : closedBall (0 : ℂ) (2 * ρ) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
    rw [image_congr fun z hz => hχφ z (closedBall_subset_ball (by linarith) hz)]
    refine isPreconnected_sdiff_of_radial hUc φ hρ (h2.trans hrs)
      ((isCompact_closedBall (0 : ℂ) (2 * ρ)).image_of_continuousOn
        (φ.continuousOn.mono (h2.trans hrs))).isClosed (by rwa [← hχφ 0 h0r])
      fun z hz hzU c hc hcz => ?_
    rw [← hχφ _ (h2 hcz)]
    exact hrad z (h2 hz) (by rwa [hχφ z (h2 hz)]) c hc (h2 hcz)
  -- the chart at the edge of this disc
  let g : ℝ × ℝ → ℂ := fun p => Manifold.polar 1 (p + (ρ, θ₀))
  have hg : ∀ p : ℝ × ℝ, -ρ < p.1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ g p := fun p hp =>
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun q => ((Manifold.contDiff_polar 1).comp
        (contDiff_id.add contDiff_const)).contDiffAt)
      ((hasFDerivAt_comp_add_right _).2 (Manifold.hasFDerivAt_polar 1 _))
      (Manifold.bijective_polarFDeriv one_ne_zero (by simp only [Prod.fst_add]; linarith))
  have hgn : ∀ p : ℝ × ℝ, -ρ < p.1 → ‖g p‖ = p.1 + ρ := fun p hp =>
    Manifold.norm_polar 1 (by simp only [Prod.fst_add]; linarith)
  obtain ⟨η₁, hη₁, hη₁η, hη₁ρ, hη₁1, hsmall⟩ : ∃ η₁ > 0, η₁ ≤ η ∧ η₁ ≤ ρ ∧ η₁ ≤ 1 ∧
      ∀ p ∈ Ioo (-η₁) η₁ ×ˢ Ioo (-η₁) η₁, P p ∈ V ∧ χ (g p) ∈ U := by
    have hg0 : g 0 ∈ ball 0 r := by
      rw [mem_ball_zero_iff, hgn 0 (by simpa using hρ)]
      simp only [Prod.fst_zero]
      linarith
    obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.1 (inter_mem
      ((hP 0 h00).contMDiffAt.continuousAt.preimage_mem_nhds (hVo.mem_nhds hPV))
      (ContinuousAt.preimage_mem_nhds (f := χ ∘ g) (x := 0)
        ((hloc _ hg0).contMDiffAt.continuousAt.comp
          (hg 0 (by simpa using hρ)).contMDiffAt.continuousAt)
        (hUo.mem_nhds (by simpa [g] using hray₀ ρ ⟨hρ, by linarith⟩))))
    refine ⟨min d (min η (min ρ 1)), lt_min hd (lt_min hη (lt_min hρ one_pos)), ?_, ?_, ?_,
      fun p hp => hdb ?_⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    · rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨(abs_lt.2 hp.1).trans_le (min_le_left _ _), (abs_lt.2 hp.2).trans_le (min_le_left _ _)⟩
  have hsq : Ioo (-η₁) η₁ ×ˢ Ioo (-η₁) η₁ ⊆ Ioo (-η) η ×ˢ Ioo (-η) η :=
    prod_mono (Ioo_subset_Ioo (by linarith) hη₁η) (Ioo_subset_Ioo (by linarith) hη₁η)
  have hgr : ∀ p ∈ Ioo (-η₁) η₁ ×ˢ Ioo (-η₁) η₁, g p ∈ ball 0 r := fun p hp => by
    rw [mem_ball_zero_iff, hgn p (by linarith [hp.1.1])]
    linarith [hp.1.2]
  have hPK : ∀ p ∈ Ioo (-η₁) η₁ ×ˢ Ioo (-η₁) η₁, P p ∉ χ '' closedBall 0 ρ := by
    rintro p hp ⟨z, hz, he⟩
    exact disjoint_left.1 hVW (hsmall p hp).1 (he ▸
      (hball (closedBall_subset_ball (by linarith) hz)).2.2)
  obtain ⟨J, ε, δ, t, c, hε, hεη, hδ, hδη, hδ4, hc, hJi, hJ, hJ₀, hJ₁⟩ := exists_connectedStrip
    (hUo.sdiff hK) hU'c (P := P) (R := χ ∘ g) hη₁ (fun p hp => hP p (hsq hp)) (hPi.mono hsq)
    (fun p hp h => ⟨(hPU p (hsq hp)).2 h, hPK p hp⟩)
    (fun h => lt_irrefl (0 : ℝ) ((hPU 0 (by simp [hη])).1 h.1))
    (fun p hp => IsLocalDiffeomorphAt.comp (𝓡 2) X (hg p (by linarith [hp.1.1]))
      (hloc _ (hgr p hp)))
    (fun p hp q hq h => by
      obtain ⟨h1, n, h2⟩ := (Manifold.polar_eq_iff (p := p + (ρ, θ₀)) (q := q + (ρ, θ₀)) (by
        simp only [Prod.fst_add]; linarith [hp.1.1]) (by
        simp only [Prod.fst_add]; linarith [hq.1.1])).1 (hinj (hgr p hp) (hgr q hq) h)
      simp only [Prod.fst_add, Prod.snd_add] at h1 h2
      have h3 := Real.two_le_pi
      have h4 : n = 0 := by
        have h5 : (-1 : ℝ) < n := by nlinarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
        have h6 : (n : ℝ) < 1 := by nlinarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
        have h7 : -1 < n := by exact_mod_cast h5
        have h8 : n < 1 := by exact_mod_cast h6
        omega
      rw [h4] at h2
      exact Prod.ext (by linarith) (by push_cast at h2; linarith))
    (fun p hp => by
      have h1 := hgn p (by linarith [hp.1.1])
      refine ⟨fun h => ?_, fun h => ⟨(hsmall p hp).2, fun ⟨z, hz, he⟩ => ?_⟩⟩
      · by_contra! hle
        exact h.2 (mem_image_of_mem χ (mem_closedBall_zero_iff.2 (by linarith)))
      · rw [hinj (closedBall_subset_ball (by linarith) hz) (hgr p hp) he, mem_closedBall_zero_iff]
          at hz
        linarith)
    (fun h => hPK 0 (by simp [hη₁]) ⟨g 0, mem_closedBall_zero_iff.2 (by
      rw [hgn 0 (by simpa using hρ)]; simp), h.symm⟩)
  -- the last ray
  let b : ℂ := Manifold.polar 1 (1, θ₀ + t)
  have hb : ‖b‖ = 1 := hnorm _ zero_le_one
  have hgb : ∀ s : ℝ, g (s, t) = (s + ρ : ℝ) * b := fun s => by
    simp only [g, b, Manifold.polar, Prod.mk_add_mk, Complex.ofReal_one, one_mul, add_comm t]
  have hJ₁' : ∀ s ∈ Icc (1 - δ) 1, J (s, 0) = χ (((1 - s) / 3 + ρ : ℝ) * b) := fun s hs => by
    rw [hJ₁ s hs 0, mul_zero, add_zero]
    exact congrArg χ (hgb _)
  have hbn : ∀ {τ : ℝ}, 0 ≤ τ → ‖(τ : ℂ) * b‖ = τ := fun hτ => by
    rw [norm_mul, hb, mul_one, Complex.norm_of_nonneg hτ]
  have hbU : ∀ τ ∈ Ioo 0 r, χ (τ * b) ∈ U := by
    have h1 : ∀ τ : ℝ, Manifold.polar 1 (τ, θ₀ + t) = τ * b := fun τ => by
      simp [b, Manifold.polar]
    have h2 := ((hJ (1 - δ, 0) ⟨⟨by linarith, by linarith⟩, by simp⟩).1 ⟨by
      simp only; linarith, by simp only; linarith⟩).1
    rw [hJ₁' _ ⟨le_rfl, by linarith⟩, ← h1] at h2
    intro τ hτ
    rw [← h1]
    exact hray _ _ ⟨by linarith, by linarith⟩ h2 τ hτ
  have hbA : b ∉ A := fun h => hUΓ _ (hbU ρ ⟨hρ, by linarith⟩) ((hball (mem_ball_zero_iff.2
    ((hbn hρ.le).trans_lt (by linarith)))).2.1.2 ⟨b, h, ρ, hρ.le, rfl⟩)
  -- the leg
  let l : ℝ → X := fun s => if s ≤ δ / 2 then P (s, 0) else
    if s ≤ 1 - δ / 2 then J (s, 0) else χ (((1 - s) / 3 + ρ : ℝ) * b)
  have hJP : ∀ s ∈ Icc 0 δ, J (s, 0) = P (s, 0) := fun s hs => by
    rw [hJ₀ s hs 0 (by simp), mul_zero]
  have hl₀ : ∀ s < δ, l s = P (s, 0) := fun s hs => by
    by_cases h : s ≤ δ / 2
    · exact if_pos h
    · simp only [l, if_neg h, if_pos (by linarith : s ≤ 1 - δ / 2)]
      exact hJP s ⟨by linarith, hs.le⟩
  have hl₂ : ∀ s > 1 - δ, l s = χ (((1 - s) / 3 + ρ : ℝ) * b) := fun s hs => by
    simp only [l, if_neg (by linarith : ¬s ≤ δ / 2)]
    split_ifs with h
    · exact hJ₁' s ⟨hs.le, by linarith⟩
    · rfl
  have hl₁ : ∀ s ∈ Icc (0 : ℝ) 1, l s = J (s, 0) := fun s hs => by
    rcases lt_or_ge s δ with h | h
    · rw [hl₀ s h, hJP s ⟨hs.1, h.le⟩]
    rcases lt_or_ge (1 - δ) s with h' | h'
    · rw [hl₂ s h', hJ₁' s ⟨h'.le, hs.2⟩]
    · simp only [l, if_neg (by linarith : ¬s ≤ δ / 2), if_pos (by linarith : s ≤ 1 - δ / 2)]
  refine ⟨l, 1 + 3 * ρ, b, by positivity, hb, hbA, fun s hs => ?_, fun s hs s' hs' h => ?_,
    fun s hs => ?_, ?_, ?_⟩
  · rcases lt_or_ge s δ with h | h
    · refine immersed_of_eventuallyEq (γ := fun s => (s, (0 : ℝ))) (v := (1, 0)) ?_
        (hP _ (hsq ⟨⟨by linarith [hs.1], by linarith⟩, by simp [hη₁]⟩)) (by fun_prop)
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0)) (by simp)
      filter_upwards [gt_mem_nhds h] with s hs using hl₀ s hs
    rcases lt_or_ge s 1 with h' | h'
    · refine immersed_of_eventuallyEq (γ := fun s => (s, (0 : ℝ))) (v := (1, 0)) ?_
        (hJ (s, 0) ⟨⟨hs.1, h'.le⟩, by simp⟩).2 (by fun_prop)
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0)) (by simp)
      filter_upwards [Ioo_mem_nhds (hδ.trans_le h) h'] with s hs using hl₁ s ⟨hs.1.le, hs.2.le⟩
    · refine immersed_of_eventuallyEq (γ := fun s => ((1 - s) / 3 + ρ : ℝ) * b)
        (v := ((-1 / 3 : ℝ) : ℂ) * b) ?_ (hloc _ (mem_ball_zero_iff.2 ((hbn (by
          linarith [hs.2])).trans_lt (by linarith)))) ?_ ?_ ?_
      · filter_upwards [lt_mem_nhds (by linarith : 1 - δ < s)] with s hs using hl₂ s hs
      · exact (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ =>
          (1 - s) / 3 + ρ)).contDiffAt.mul contDiffAt_const
      · exact ((((hasDerivAt_id s).const_sub 1).div_const 3).add_const ρ).ofReal_comp.mul_const b
      · exact mul_ne_zero (by norm_num) fun h0 => by simp [h0] at hb
  · have hK₁ : ∀ s ∈ Ico (0 : ℝ) 1, l s ∉ χ '' closedBall 0 ρ := fun s hs => by
      rcases hs.1.eq_or_lt with rfl | h0
      · exact hl₀ 0 hδ ▸ hPK (0, 0) (by simp [hη₁])
      · exact hl₁ s ⟨hs.1, hs.2.le⟩ ▸ ((hJ (s, 0) ⟨⟨hs.1, hs.2.le⟩, by simp⟩).1 ⟨h0, hs.2⟩).2
    have hK₂ : ∀ s ∈ Icc 1 (1 + 3 * ρ), ((1 - s) / 3 + ρ : ℝ) * b ∈ closedBall (0 : ℂ) ρ :=
      fun s hs => by
        rw [mem_closedBall_zero_iff, hbn (by linarith [hs.2])]
        linarith [hs.1]
    have hK₃ : ∀ s ∈ Icc 1 (1 + 3 * ρ), l s ∈ χ '' closedBall 0 ρ := fun s hs =>
      hl₂ s (by linarith [hs.1]) ▸ mem_image_of_mem χ (hK₂ s hs)
    rcases lt_or_ge s 1 with h1 | h1 <;> rcases lt_or_ge s' 1 with h2 | h2
    · rw [hl₁ s ⟨hs.1, h1.le⟩, hl₁ s' ⟨hs'.1, h2.le⟩] at h
      exact (Prod.ext_iff.1 (hJi ⟨⟨hs.1, h1.le⟩, by simp⟩ ⟨⟨hs'.1, h2.le⟩, by simp⟩ h)).1
    · exact absurd (h ▸ hK₃ s' ⟨h2, hs'.2⟩) (hK₁ s ⟨hs.1, h1⟩)
    · exact absurd (h ▸ hK₃ s ⟨h1, hs.2⟩) (hK₁ s' ⟨hs'.1, h2⟩)
    · rw [hl₂ s (by linarith), hl₂ s' (by linarith)] at h
      have h3 := congrArg norm (hinj (closedBall_subset_ball (by linarith) (hK₂ s ⟨h1, hs.2⟩))
        (closedBall_subset_ball (by linarith) (hK₂ s' ⟨h2, hs'.2⟩)) h)
      rw [hbn (by linarith [hs.2]), hbn (by linarith [hs'.2])] at h3
      linarith
  · rcases lt_or_ge s 1 with h | h
    · rw [hl₁ s ⟨hs.1.le, h.le⟩]
      exact ((hJ (s, 0) ⟨⟨hs.1.le, h.le⟩, by simp⟩).1 ⟨hs.1, h⟩).1
    · rw [hl₂ s (by linarith)]
      exact hbU _ ⟨by linarith [hs.2], by linarith⟩
  · filter_upwards [gt_mem_nhds hδ] with s hs using hl₀ s hs
  · filter_upwards [gt_mem_nhds (by positivity : 0 < δ + 3 * ρ)] with s hs
    rw [hl₂ _ (by linarith)]
    congr 3
    ring

end FurtherProofs.ContactClass

end
