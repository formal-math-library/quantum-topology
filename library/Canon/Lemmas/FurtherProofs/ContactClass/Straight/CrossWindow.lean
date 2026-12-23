/-
Windows at the crossings of a line with a family of circles.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.Contact.LocalDegree
import Canon.Lemmas.FloerAnalysis.HS.StraighteningCoordinates
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Passage

/-!
# Windows at a crossing of two families

Let `s + i v` be positive smooth coordinates on a surface in which the line `v = 0` runs along a
circle that crosses a family of circles.  There the family is a graph over the second coordinate,
and thin boxes along it are windows.

## Main results

* `FurtherProofs.ContactClass.det_pos_of_hasLocalDegree`: the sign of a map of local degree one.
* `FurtherProofs.ContactClass.exists_isWindow`: the window of a parametrisation.
* `FurtherProofs.ContactClass.exists_crossWindow`: the windows.
-/

open Set Function Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Contact
open Complex (I)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **A map of local degree one keeps the orientation** where its derivative is invertible. -/
theorem det_pos_of_hasLocalDegree [RiemannSurface S] {G : ℂ → S} {a : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hG : ∀ᶠ z in 𝓝 a, ContinuousAt G z) (hd : HasFDerivAt (chartAt ℂ (G a) ∘ G) L a)
    (h0 : L.det ≠ 0) (hdeg : HasLocalDegree G a 1) : 0 < L.det := by
  by_contra hle
  have hL := lt_of_le_of_ne (not_lt.1 hle) h0
  have hconj : HasFDerivAt (fun w : ℂ => a + conj w) (Complex.conjCLE : ℂ →L[ℝ] ℂ) 0 :=
    Complex.conjCLE.hasFDerivAt.const_add a
  have h1 : HasFDerivAt (fun w => chartAt ℂ (G a) (G (a + conj w)))
      (L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 0 :=
    HasFDerivAt.comp (g := chartAt ℂ (G a) ∘ G) (0 : ℂ) (by simpa using hd) hconj
  have h2 : 0 < (L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)).det := by
    have h3 : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
    rw [det_comp_clm, h3]
    linarith
  have h3 := hasLocalDegree_of_eq_comp (G := G) (γ := fun w => G (a + conj w))
    (h := fun z => conj (z - a)) h1 h2 (by simp) (by
      filter_upwards [hG] with z hz
      exact ⟨hz, by fun_prop, by simp⟩) (n := -1) (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h4 := (ModelDisk.hasWinding_const (c := (r : ℂ))
        (by exact_mod_cast (mem_Ioi.1 hr).ne')).mul (ModelDisk.hasWinding_sub_const (a := 0)
          (by simp))
      simpa using h4.conj)
  exact absurd (hdeg.unique h3) (by decide)

/-- A smooth plane curve whose velocity at a point of the real line is not real is near this point a
graph over the imaginary axis. -/
theorem exists_graph_im {α : ℝ → ℂ} {τ : ℝ} {N : Set ℝ} (hN : N ∈ 𝓝 τ)
    (hα : ∀ φ ∈ N, ContDiffAt ℝ ∞ α φ) (h0 : (α τ).im = 0)
    (hd : deriv (fun φ => (α φ).im) τ ≠ 0) :
    ∃ σ : ℝ → ℝ, ∃ r > 0, ∃ T ∈ 𝓝 τ, T ⊆ N ∧ σ 0 = (α τ).re ∧ ContDiffOn ℝ ∞ σ (ball 0 r) ∧
      (∀ φ ∈ T, (α φ).re = σ (α φ).im) ∧ ∀ x ∈ ball (0 : ℝ) r, ∃ φ ∈ T, α φ = σ x + x * I := by
  set q : ℝ → ℝ := fun φ => (α φ).im
  have hqc : ∀ {φ}, ContDiffAt ℝ ∞ α φ → ContDiffAt ℝ ∞ q φ := fun h =>
    Complex.imCLM.contDiff.contDiffAt.comp _ h
  have hqd : ∀ {φ}, ContDiffAt ℝ ∞ α φ → HasDerivAt q (deriv q φ) φ := fun h =>
    ((hqc h).differentiableAt (by simp)).hasDerivAt
  have hτ := hα τ (mem_of_mem_nhds hN)
  -- the angle as a function of the height
  obtain ⟨Q, hQ, hτQ⟩ : ∃ Q : OpenPartialHomeomorph ℝ ℝ, ⇑Q = q ∧ τ ∈ Q.source :=
    ⟨(hqc hτ).toOpenPartialHomeomorph q ((hqd hτ).hasFDerivAt_equiv hd) (by simp), rfl,
      (hqc hτ).mem_toOpenPartialHomeomorph_source _ _⟩
  have hQτ : Q τ = 0 := by rw [hQ]; exact h0
  have hτ0 : Q.symm 0 = τ := by rw [← hQτ, Q.left_inv hτQ]
  have h0t : (0 : ℝ) ∈ Q.target := hQτ ▸ Q.map_source hτQ
  obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff_ball.1 ((Q.open_target.eventually_mem h0t).and
    ((Q.continuousAt_symm h0t).eventually (by
      rw [hτ0]
      exact (eventually_mem_set.2 hN).and
        (((hqc hτ).derivWithin (m := 0) (by simp)).continuousAt.eventually_ne hd))))
  refine ⟨fun x => (α (Q.symm x)).re, r, hr, Q.source ∩ Q ⁻¹' ball 0 r, ?_,
    fun φ hφ => Q.left_inv hφ.1 ▸ (hgood _ hφ.2).2.1, congrArg (fun φ => (α φ).re) hτ0,
    fun x hx => ?_, fun φ hφ => ?_, fun x hx => ?_⟩
  · exact inter_mem (Q.open_source.mem_nhds hτQ) ((Q.continuousAt hτQ).preimage_mem_nhds
      (by rw [hQτ]; exact ball_mem_nhds 0 hr))
  · obtain ⟨hxt, hxN, hne⟩ := hgood x hx
    have hs := hα _ hxN
    exact (Complex.reCLM.contDiff.contDiffAt.comp x (hs.comp x (Q.contDiffAt_symm_deriv hne hxt
      (hQ ▸ hqd hs) (hQ ▸ hqc hs)))).contDiffWithinAt
  · have h1 : (α φ).im = Q φ := by rw [hQ]
    simp only [h1, Q.left_inv hφ.1]
  · have h1 := Q.right_inv (hgood x hx).1
    refine ⟨Q.symm x, ⟨Q.map_target (hgood x hx).1, by rwa [mem_preimage, h1]⟩, ?_⟩
    have h2 : (α (Q.symm x)).im = x := by simpa only [hQ] using h1
    apply Complex.ext <;> simp [h2]

/-- A positive smooth parametrisation by the unit disc is the inverse of a window. -/
theorem exists_isWindow [RiemannSurface S] {P : ℂ → S}
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P (ball 0 1)) (hinj : InjOn P (ball 0 1))
    (hd : ∀ z ∈ ball (0 : ℂ) 1, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z : ℂ →L[ℝ] ℂ).det)
    (hs : MapsTo P (ball 0 1) (chartAt ℂ (P 0)).source) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 (P 0) Ψ ∧ IsWindow Ψ ∧ ⇑Ψ.symm = P := by
  obtain ⟨e, hes, rfl, hesm, -⟩ := exists_openPartialHomeomorph_of_det_pos isOpen_ball hP hinj hd
  have h0 : (0 : ℂ) ∈ e.source := hes ▸ mem_ball_self one_pos
  have hsub : e.target ⊆ (chartAt ℂ (e 0)).source := fun x hx => by
    rw [← e.right_inv hx]
    exact hs (hes ▸ e.map_target hx)
  refine ⟨e.symm, ⟨hes, e.map_source h0, e.left_inv h0, hsub, ?_, ?_, fun w hw => ?_⟩,
    ⟨hes, hesm.of_le (by simp), hP.of_le (by simp), hd⟩, rfl⟩
  · exact contMDiffOn_iff_contDiffOn.1 (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp hP
      hs).of_le (by simp))
  · refine contMDiffOn_iff_contDiffOn.1 ((hesm.comp ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))
      (n := ∞) (x := e 0)).mono ?_) ?_).of_le (by simp))
    · rintro _ ⟨x, hx, rfl⟩
      exact (chartAt ℂ (e 0)).map_source (hsub hx)
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_preimage, (chartAt ℂ (e 0)).left_inv (hsub hx)]
      exact hx
  · obtain ⟨m, hm, h1⟩ := HS.exists_pos_det_chartAt_comp
      ((hP.mdifferentiableOn (by simp)).mdifferentiableAt (isOpen_ball.mem_nhds hw)) (hs hw)
    rw [e.symm_symm, h1]
    exact mul_pos hm (hd w hw)

/-- The thin boxes along a graph, and their area. -/
theorem exists_hasFDerivAt_box {σ : ℝ → ℝ} {κ : ℝ} {z : ℂ} (h : DifferentiableAt ℝ σ (κ * z.re))
    (s₀ K : ℝ) : ∃ L : ℂ →L[ℝ] ℂ, L.det = κ * K ∧
      HasFDerivAt (fun z : ℂ => (s₀ : ℂ) + σ (κ * z.re) - K * z.im + κ * z.re * I) L z := by
  have h1 : HasDerivAt (fun x : ℝ => (s₀ : ℂ) + σ (κ * x) + κ * x * I)
      ((deriv σ (κ * z.re) * κ : ℝ) + κ * I) z.re := by
    have h2 := (h.hasDerivAt.comp z.re ((hasDerivAt_id z.re).const_mul κ)).ofReal_comp
    have h3 := (((hasDerivAt_id z.re).ofReal_comp).const_mul (κ : ℂ)).mul_const I
    exact ((h2.const_add (s₀ : ℂ)).add h3).congr_deriv (by simp)
  refine ⟨Complex.reCLM.smulRight ((deriv σ (κ * z.re) * κ : ℝ) + κ * I : ℂ) +
    Complex.imCLM.smulRight (-K : ℂ), by rw [det_reCLM_smulRight_add]; simp, ?_⟩
  refine ((h1.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).add
    (Complex.imCLM.smulRight (-K : ℂ)).hasFDerivAt).congr_of_eventuallyEq ?_ |>.congr_fderiv ?_
  · exact Eventually.of_forall fun w => by
      simp
      ring
  · ext
    simp

variable {d : ℕ} {a : Fin d → Circle → S}

/-- **Windows at a crossing.**  Let `s + i v` be positive smooth coordinates in which the line
`v = 0` runs along a circle that crosses a family of circles.  There the family is a graph
`s = s₀ + σ v`, and the thin boxes along it are windows with the family as real and the line as
imaginary axis. -/
theorem exists_crossWindow [RiemannSurface S] (ha : IsCurveFamily a)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ)) {i : Fin d}
    {t : Circle} {G : ℂ → S} {s₀ : ℝ} (hG : ∀ᶠ z in 𝓝 (s₀ : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G z)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G s₀)) (hdeg : HasLocalDegree G s₀ 1)
    (h0 : a i t = G s₀) {b : Circle → S}
    (hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b (Circle.exp θ)) {θ : ℝ → ℝ}
    (hθ : DifferentiableAt ℝ θ s₀) (hbG : ∀ᶠ s : ℝ in 𝓝 s₀, G s = b (Circle.exp (θ s)))
    (hne : (conj (velocity (a i) t) * velocity b (Circle.exp (θ s₀))).im ≠ 0) :
    ∃ (σ : ℝ → ℝ) (r : ℝ), 0 < r ∧ σ 0 = 0 ∧ ContDiffOn ℝ ∞ σ (Icc (-r) r) ∧
      (∀ x y : ℝ, |x| ≤ r → |y| ≤ r → (G (s₀ + y + x * I) ∈ ⋃ k, range (a k) ↔ y = σ x)) ∧
      ∀ κ ∈ Ioc 0 r, ∀ K ∈ Ioc 0 r, ∃ Ψ : OpenPartialHomeomorph S ℂ,
        IsStraightening 1 (G s₀) Ψ ∧ IsWindow Ψ ∧ BP.IsDisc Ψ.symm (ball 0 1) ∧
          ∀ z ∈ ball (0 : ℂ) 1, Ψ.symm z = G (s₀ + σ (κ * z.re) - K * z.im + κ * z.re * I) := by
  obtain ⟨τ, rfl⟩ := Circle.exp_surjective t
  set p := G s₀ with hp
  -- the orientation
  have hGd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G s₀ := hG.self_of_nhds.mdifferentiableAt (by simp)
  have hd₀ : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G s₀ : ℂ →L[ℝ] ℂ).det := by
    obtain ⟨m, hm, h1⟩ := HS.exists_pos_det_chartAt_comp hGd (mem_chart_source ℂ p)
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G s₀ : ℂ →L[ℝ] ℂ).det ≠ 0 := fun h0 =>
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2 hinj)
    have h3 : DifferentiableAt ℝ (chartAt ℂ p ∘ G) s₀ := mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p) (mem_chart_source ℂ p)).comp (s₀ : ℂ) hGd)
    have h4 := det_pos_of_hasLocalDegree (hG.mono fun z hz => hz.continuousAt) h3.hasFDerivAt
      (by rw [h1]; exact mul_ne_zero hm.ne' h2) hdeg
    exact pos_of_mul_pos_right (h1 ▸ h4) hm.le
  -- the coordinates
  obtain ⟨Φ, hΦs, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hG (BP.bijective_of_det_ne_zero hd₀.ne')
  obtain ⟨ρ, hρ, hgood⟩ := Metric.eventually_nhds_iff_ball.1 ((hG.and
    (eventually_det_mfderiv_pos hG hd₀)).and ((Φ.open_source.eventually_mem hΦs).and
      (hGd.continuousAt.eventually_mem ((chartAt ℂ p).open_source.mem_nhds
        (mem_chart_source ℂ p)))))
  have hGinj : InjOn G (ball (s₀ : ℂ) ρ) := fun z hz w hw h => Φ.injOn (hgood z hz).2.1
    (hgood w hw).2.1 (by rwa [← hΦ (hgood z hz).2.1, ← hΦ (hgood w hw).2.1])
  obtain ⟨e, hes, heG, hesm, hepos⟩ := exists_openPartialHomeomorph_of_det_pos isOpen_ball
    (fun z hz => (hgood z hz).1.1.contMDiffWithinAt) hGinj fun z hz => (hgood z hz).1.2
  have hs₀ : (s₀ : ℂ) ∈ e.source := hes ▸ mem_ball_self hρ
  have hes₀ : e s₀ = p := by rw [heG]
  have hpt : p ∈ e.target := hes₀ ▸ e.map_source hs₀
  have heS : ∀ x ∈ e.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm x := fun x hx =>
    hesm.contMDiffAt (e.open_target.mem_nhds hx)
  -- the circle in these coordinates
  set α : ℝ → ℂ := fun φ => e.symm (a i (Circle.exp φ)) with hα
  have hατ : α τ = s₀ := by
    change e.symm (a i (Circle.exp τ)) = s₀
    rw [h0, ← hes₀, e.left_inv hs₀]
  have hαc : ∀ φ, a i (Circle.exp φ) ∈ e.target → ContDiffAt ℝ ∞ α φ := fun φ hφ =>
    contMDiffAt_iff_contDiffAt.1 ((heS _ hφ).comp φ (has i φ))
  have hτt : a i (Circle.exp τ) ∈ e.target := h0 ▸ hpt
  have hqd : deriv (fun φ => (α φ).im) τ ≠ 0 := fun hz => hne <| by
    have hK : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm p := (heS p hpt).mdifferentiableAt (by simp)
    have hb0 : b (Circle.exp (θ s₀)) = p := hbG.self_of_nhds.symm
    have h1 := ((hαc τ hτt).differentiableAt (by simp)).hasDerivAt
    have h2 := Stab.mfderiv_apply_velocity ((has i).of_le (by simp)) (h0 ▸ hK) h1
    obtain ⟨β, h3⟩ : ∃ β, HasDerivAt (fun φ : ℝ => e.symm (b (Circle.exp φ))) β (θ s₀) :=
      ⟨_, (mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (θ s₀) (hb0 ▸ hK)
        (hb.mdifferentiable (by simp) _))).hasDerivAt⟩
    have h4 := Stab.mfderiv_apply_velocity (hb.of_le (by simp)) (hb0 ▸ hK) h3
    have h5 := (h3.scomp s₀ hθ.hasDerivAt).unique
      (Complex.ofRealCLM.hasDerivAt.congr_of_eventuallyEq (by
        filter_upwards [hbG, Complex.continuous_ofReal.continuousAt.eventually
          (e.open_source.mem_nhds hs₀)] with s hs hs'
        change e.symm (b (Circle.exp (θ s))) = s
        rw [← hs, ← heG]
        exact e.left_inv hs'))
    obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] ℂ, D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm p := ⟨_, rfl⟩
    have h6 : D (velocity (a i) (Circle.exp τ)) = deriv α τ := by rw [hD, ← h0]; exact h2
    have h7 : D (velocity b (Circle.exp (θ s₀))) = β := by rw [hD, ← hb0]; exact h4
    have h8 : 0 < D.det := hD ▸ hepos p hpt
    have h9 := im_conj_map_mul_map D (velocity (a i) (Circle.exp τ))
      (velocity b (Circle.exp (θ s₀)))
    have h10 : (deriv α τ).im = 0 := by
      rw [← hz]
      exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ h1).deriv).symm
    have h11 : β.im = 0 := by
      have h12 := congrArg Complex.re h5
      have h13 := congrArg Complex.im h5
      simp at h12 h13
      exact h13.resolve_left fun h => by simp [h] at h12
    rw [h6, h7, Complex.mul_im, Complex.conj_re, Complex.conj_im, h10, h11] at h9
    simpa [h8.ne'] using h9.symm
  -- the family as a graph
  obtain ⟨σ, r₀, hr₀, T, hT, hTt, hσ0, hσ, hTσ, hσT⟩ := exists_graph_im
    ((has i).continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hτt)) hαc
    (by rw [hατ]; simp) hqd
  replace hσ0 : σ 0 = s₀ := by rw [hσ0, hατ, Complex.ofReal_re]
  have hσat : ∀ x ∈ ball (0 : ℝ) r₀, ContDiffAt ℝ ∞ σ x := fun x hx =>
    hσ.contDiffAt (isOpen_ball.mem_nhds hx)
  obtain ⟨V, hV, hpV, harc⟩ := exists_isOpen_arc ha i τ hT
  obtain ⟨ρ₁, hρ₁, hρ₁V⟩ := Metric.eventually_nhds_iff_ball.1
    ((isOpen_ball.eventually_mem (mem_ball_self hρ)).and
      (hGd.continuousAt.eventually_mem (hV.mem_nhds (by rw [← hp, ← h0]; exact hpV))))
  obtain ⟨r₁, hr₁, hσr₁⟩ := Metric.eventually_nhds_iff_ball.1
    ((hσat 0 (mem_ball_self hr₀)).continuousAt.eventually (ball_mem_nhds (σ 0)
      (show 0 < ρ₁ / 4 by positivity)))
  obtain ⟨r, hr, hrr₀, hrr₁, hrρ⟩ : ∃ r > 0, r < r₀ ∧ r < r₁ ∧ r < ρ₁ / 4 := by
    obtain ⟨r, hr, h⟩ := exists_between (lt_min hr₀ (lt_min hr₁ (show 0 < ρ₁ / 4 by positivity)))
    exact ⟨r, hr, by simpa using h⟩
  have hball : ∀ {x R : ℝ}, |x| ≤ r → r < R → x ∈ ball (0 : ℝ) R := fun hx hR => by
    rw [mem_ball_zero_iff]
    exact hx.trans_lt hR
  have hnear : ∀ x y : ℝ, |x| ≤ r → |y| < ρ₁ / 2 → (s₀ + y + x * I : ℂ) ∈ ball (s₀ : ℂ) ρ₁ :=
    fun x y hx hy => by
      rw [mem_ball_iff_norm, show (s₀ + y + x * I : ℂ) - s₀ = y + x * I by ring]
      refine (norm_add_le _ _).trans_lt ?_
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      linarith
  refine ⟨fun x => σ x - s₀, r, hr, sub_eq_zero.2 hσ0, fun x hx =>
    ((hσat x (hball (abs_le.2 hx) hrr₀)).sub contDiffAt_const).contDiffWithinAt,
    fun x y hx hy => ?_, fun κ hκ K hK => ?_⟩
  · have hz := hnear x y hx (by linarith)
    have hze : (s₀ + y + x * I : ℂ) ∈ e.source := hes ▸ (hρ₁V _ hz).1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨k, s, hs⟩ := mem_iUnion.1 h
      obtain ⟨rfl, φ, hφ, rfl⟩ := harc k s (hs ▸ (hρ₁V _ hz).2)
      have h1 : α φ = s₀ + y + x * I := by
        change e.symm (a k (Circle.exp φ)) = _
        rw [hs, ← heG, e.left_inv hze]
      have h2 := hTσ φ hφ
      rw [h1] at h2
      simp at h2
      linarith
    · obtain ⟨φ, hφ, h1⟩ := hσT x (hball hx hrr₀)
      refine mem_iUnion.2 ⟨i, Circle.exp φ, ?_⟩
      have h2 : (s₀ + y + x * I : ℂ) = α φ := by rw [h1, h]; push_cast; ring
      rw [h2, ← heG]
      exact (e.right_inv (hTt hφ)).symm
  · set M : ℂ → ℂ := fun z => s₀ + ((σ (κ * z.re) - s₀ : ℝ) : ℂ) - K * z.im + κ * z.re * I with hM
    have habs : ∀ {k t : ℝ}, k ∈ Ioc 0 r → |t| < 1 → |k * t| ≤ r := fun hk ht => by
      rw [abs_mul, abs_of_pos hk.1]
      exact (mul_le_of_le_one_right hk.1.le ht.le).trans hk.2
    have hre : ∀ z ∈ ball (0 : ℂ) 1, |κ * z.re| ≤ r := fun z hz =>
      habs hκ ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))
    have hMρ : ∀ z ∈ ball (0 : ℂ) 1, M z ∈ ball (s₀ : ℂ) ρ := fun z hz => by
      have h1 := habs hK ((Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))
      have h2 := hσr₁ _ (hball (hre z hz) hrr₁)
      rw [hσ0, Real.dist_eq] at h2
      have h3 := hnear (κ * z.re) (σ (κ * z.re) - s₀ - K * z.im) (hre z hz)
        ((abs_sub _ _).trans_lt (by linarith))
      refine (hρ₁V _ ?_).1
      convert h3 using 1
      simp only [hM]
      push_cast
      ring
    have hσz : ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ σ (κ * z.re) := fun z hz =>
      hσat _ (hball (hre z hz) hrr₀)
    have hMs : ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ M z := fun z hz => by
      have h1 : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
      have h2 : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
      have h3 : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
      have h4 : ContDiffAt ℝ ∞ (fun z : ℂ => σ (κ * z.re)) z :=
        (hσz z hz).comp z (contDiff_const.mul h1).contDiffAt
      exact ((contDiffAt_const.add (h3.contDiffAt.comp z (h4.sub contDiffAt_const))).sub
        (contDiffAt_const.mul (h3.comp h2).contDiffAt)).add
          ((contDiffAt_const.mul (h3.comp h1).contDiffAt).mul contDiffAt_const)
    have hMd : ∀ z ∈ ball (0 : ℂ) 1, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (G ∘ M) z : ℂ →L[ℝ] ℂ).det :=
      fun z hz => by
        obtain ⟨L, hL, h1⟩ := exists_hasFDerivAt_box (σ := fun x => σ x - s₀)
          (((hσz z hz).sub contDiffAt_const).differentiableAt (by simp)) s₀ K
        have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M z : ℂ →L[ℝ] ℂ).det = κ * K := by
          rw [mfderiv_eq_fderiv, ← hL]
          exact congrArg ContinuousLinearMap.det h1.fderiv
        have hGM := hgood _ (hMρ z hz)
        rw [det_mfderiv_comp (hGM.1.1.mdifferentiableAt (by simp))
          ((hMs z hz).contMDiffAt.mdifferentiableAt (by simp)), h2]
        exact mul_pos hGM.1.2 (mul_pos hκ.1 hK.1)
    have hMinj : InjOn M (ball 0 1) := fun z hz w hw h => by
      have h1 := congrArg Complex.im h
      have h2 := congrArg Complex.re h
      simp [hM, hκ.1.ne'] at h1
      simp [hM, h1, hK.1.ne'] at h2
      exact Complex.ext h1 h2
    have hM0 : (G ∘ M) 0 = p := by simp [hM, hσ0, hp]
    have hdisc : BP.IsDisc (G ∘ M) (ball 0 1) := ⟨isOpen_ball, fun z hz =>
      ((hgood _ (hMρ z hz)).1.1.comp z (hMs z hz).contMDiffAt).contMDiffWithinAt,
      hGinj.comp hMinj hMρ, hMd⟩
    obtain ⟨Ψ, h1, h2, h3⟩ := exists_isWindow hdisc.contMDiffOn hdisc.injOn hMd fun z hz => by
      rw [hM0]
      exact (hgood _ (hMρ z hz)).2.2
    exact ⟨Ψ, hM0 ▸ h1, h2, h3 ▸ hdisc, fun z _ => congrFun h3 z⟩

end FurtherProofs.ContactClass
