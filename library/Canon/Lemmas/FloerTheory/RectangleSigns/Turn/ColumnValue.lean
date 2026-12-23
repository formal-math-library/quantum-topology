/-
The height column of the turned rectangle at a point of the strip.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.BandPath

/-!
# The height column under the turn at a point

Along two readings of a rectangle and of the turned one, at each point inside the strip the height
column of the turned reading plus its linearisation at the velocity of the displacement is the
change of the height column of the first reading times minus the rate of the dual height.

## Main results

* `FloerTheory.RectangleSigns.bandExpr_eq_zero_of_ae`: the equation holds at every point inside.
* `FloerTheory.RectangleSigns.fderiv_bandExpr_path`: the column along points of moving bands.
* `FloerTheory.RectangleSigns.fderiv_bandExpr_turned`: **the column at a point**, classical.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open Punctured (IsPuncturedCoeff)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {C : Finset ℝ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {U : Set (P × ℝ)} {ρ R : ℝ} {a : TR.LeadCoeff d (P × ℝ)} {b : TR.ZeroCoeff d (P × ℝ)} {h : ℝ}
  {p : P} {ξ : ℝ × ℝ → Fin d → ℂ}

/-- An equation that holds almost everywhere holds at every point of the open strip. -/
theorem bandExpr_eq_zero_of_ae (hab : IsPuncturedCoeff C U ρ R a b) (hp : (p, (0 : ℝ)) ∈ U)
    (hξ : ContDiffOn ℝ ∞ ξ openStrip) (hb : ∀ y ∈ openStrip, ξ y ∈ ball (0 : Fin d → ℂ) ρ)
    (h0 : ∀ᵐ y ∂puncturedMeasure C,
      bandExpr (deriv (rectangleBandWeight h)) a b y ((p, 0), classicalJet ξ y) = 0)
    {y : ℝ × ℝ} (hy : y ∈ openStrip) :
    bandExpr (deriv (rectangleBandWeight h)) a b y ((p, 0), classicalJet ξ y) = 0 := by
  have hj : ContinuousOn (classicalJet ξ) openStrip := by
    have hd := hξ.continuousOn_fderiv_of_isOpen isOpen_openStrip (by simp)
    exact hξ.continuousOn.prodMk
      ((hd.clm_apply continuousOn_const).prodMk (hd.clm_apply continuousOn_const))
  have hc : ContinuousOn
      (fun y => bandExpr (deriv (rectangleBandWeight h)) a b y ((p, 0), classicalJet ξ y))
      openStrip :=
    ContinuousOn.comp (g := fun q : (ℝ × ℝ) × ((P × ℝ) × TR.Jet d) =>
        bandExpr (deriv (rectangleBandWeight h)) a b q.1 q.2)
      (f := fun z : ℝ × ℝ => (z, ((p, (0 : ℝ)), classicalJet ξ z)))
      (contDiffOn_bandExpr (h := h) hab).continuousOn
      (continuousOn_id.prodMk (continuousOn_const.prodMk hj))
      (fun z hz => by
        exact Set.mk_mem_prod hz (Set.mk_mem_prod hp (Set.mk_mem_prod (hb z hz) (mem_univ _))))
  have hae : ∀ᵐ z ∂volume.restrict (openStrip : Set (ℝ × ℝ)),
      bandExpr (deriv (rectangleBandWeight h)) a b z ((p, 0), classicalJet ξ z) = 0 :=
    ae_mono (Measure.restrict_mono
      (fun z hz => (⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩ : z ∈ strip)) le_rfl)
      ((Punctured.absolutelyContinuous_puncturedMeasure (C := C)).ae_le h0)
  exact Measure.eqOn_open_of_ae_eq hae isOpen_openStrip hc continuousOn_const hy

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {k : ℝ}
  {J : P → ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {C' : Finset ℝ} {U' : Set (P × ℝ)} {ρ' R' : ℝ} {ξ' : ℝ × ℝ → Fin d → ℂ} {x : ℝ × ℝ}

/-- **The column along a path of points at a point.**  The second reading is the first one at the
points `T`, and `θ` follows `T` in the bands with velocity the derivative of `T` at `μ`. -/
theorem fderiv_bandExpr_path {h' e : ℝ} {J' : P → ℝ × ℂ → ∀ q : X,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead h Φ J) (rectangleZero h Φ J))
    (hab' : IsPuncturedCoeff C' U' ρ' R' (rectangleLead h' Φ' J') (rectangleZero h' Φ' J'))
    (hU : (p, (0 : ℝ)) ∈ U) (hU' : (p, e) ∈ U')
    (hξ : ContDiffOn ℝ ∞ ξ openStrip)
    (hb : ∀ y ∈ openStrip, ξ y ∈ ball (0 : Fin d → ℂ) ρ)
    (hb' : ∀ y ∈ openStrip, ξ' y ∈ ball (0 : Fin d → ℂ) ρ')
    (hV : ∀ y ∈ openStrip, (y, ξ y) ∈ V) (hV' : ∀ y ∈ openStrip, (y, ξ' y) ∈ V')
    {T : ℝ × ℝ → ℝ × ℝ} (hT : MapsTo T openStrip openStrip)
    (hTd : ∀ y ∈ openStrip, DifferentiableAt ℝ T y)
    (heq : ∀ y ∈ openStrip, Φ' (y, ξ' y) = Φ (T y, ξ (T y)))
    (h0 : ∀ y ∈ openStrip, bandExpr (deriv (rectangleBandWeight h))
      (rectangleLead h Φ J) (rectangleZero h Φ J) y ((p, 0), classicalJet ξ y) = 0)
    (hx : x ∈ openStrip) {μ : ℝ × ℝ → ℝ × ℝ} {θ : ℝ × (ℝ × ℝ) → ℝ × ℝ} {δ : ℝ → ℝ} {δ₁ : ℝ}
    {c : ℝ → ℂ} (hθ : ContDiffAt ℝ ∞ θ (0, x))
    (hz : ∀ᶠ z in 𝓝 x, θ (0, z) = T z ∧
      HasDerivAt (fun τ => θ (τ, z)) (fderiv ℝ T z (μ z)) 0)
    (hδ : HasDerivAt δ δ₁ 0) (hδ0 : δ 0 = 0) (hc : ContinuousAt c 0)
    (hM : ∀ᶠ τ in 𝓝 0, IsBandMove (bandSpeed h' (e + τ) x.2) (bandSpeed h (δ τ) (θ (τ, x)).2) (c τ)
      (fderiv ℝ (fun z => θ (τ, z)) x))
    (hJ : ∀ᶠ τ in 𝓝 0,
      J' p (rectanglePoint h' (e + τ) x) = J p (rectanglePoint h (δ τ) (θ (τ, x)))) :
    fderiv ℝ (bandExpr (deriv (rectangleBandWeight h')) (rectangleLead h' Φ' J')
        (rectangleZero h' Φ' J') x)
        ((p, e), classicalJet ξ' x)
        ((0, 1), classicalJet (fun z => fderiv ℝ
          (fun z' => turnTransition Φ' Ψ' ((z, z'), ξ' z')) z (μ z)) x) =
      bandSpeed h' e x.2 • turnField Φ Ψ' ((x, T x), ξ (T x))
        (conjAction (rectangleLead h Φ J (T x) ((p, 0), ξ (T x))) (c 0)
          (fderiv ℝ (bandExpr (deriv (rectangleBandWeight h))
              (rectangleLead h Φ J) (rectangleZero h Φ J) (T x))
            ((p, 0), classicalJet ξ (T x)) ((0, δ₁), 0))) := by
  have h₀ : θ (0, x) = T x := hz.self_of_nhds.1
  have hdom : ∀ z ∈ openStrip, ((z, T z), ξ (T z)) ∈ turnDomain Φ V W' ∧
      turnTransition Φ Ψ' ((z, T z), ξ (T z)) = ξ' z := fun z hz' => by
    have hl := hf'.left_inv _ (hV' z hz')
    rw [heq z hz'] at hl
    exact ⟨⟨hV _ (hT hz'), hl.1⟩, hl.2⟩
  have hnear : (fun z => turnTransition Φ Ψ' ((z, θ (0, z)), ξ (θ (0, z)))) =ᶠ[𝓝 x] ξ' := by
    filter_upwards [hz, isOpen_openStrip.eventually_mem hx] with z h₁ h₂
    rw [h₁.1, (hdom z h₂).2]
  have key := fderiv_bandExpr_moving (h := h) (h' := h') (J := J) (J' := J') hf hf' hab hab' hU hU'
    hx hθ (h₀ ▸ hT hx) hδ hδ0 hc hM hJ hξ (hb _ (h₀ ▸ hT hx)) h0 (h₀ ▸ (hdom x hx).1)
    (by rw [h₀, (hdom x hx).2]; exact hb' x hx)
  rw [h₀] at key
  have hvel : (fun z => deriv (fun τ => turnTransition Φ Ψ' ((z, θ (τ, z)), ξ (θ (τ, z)))) 0)
      =ᶠ[𝓝 x] fun z => fderiv ℝ (fun z' => turnTransition Φ' Ψ' ((z, z'), ξ' z')) z (μ z) := by
    filter_upwards [hz, isOpen_openStrip.eventually_mem hx] with z ⟨hθ0, hθd⟩ hzs
    have hg : DifferentiableAt ℝ (fun y => turnTransition Φ Ψ' ((z, y), ξ y)) (T z) :=
      DifferentiableAt.comp (g := turnTransition Φ Ψ') (f := fun y : ℝ × ℝ => ((z, y), ξ y)) (T z)
        (((contDiffOn_pairChange hf hf').2.1.contDiffAt
          ((contDiffOn_pairChange hf hf').1.mem_nhds (hdom z hzs).1)).differentiableAt (by simp))
        (((differentiableAt_const z).prodMk differentiableAt_id).prodMk
          ((hξ.contDiffAt (isOpen_openStrip.mem_nhds (hT hzs))).differentiableAt (by simp)))
    have hev : (fun z' => turnTransition Φ' Ψ' ((z, z'), ξ' z')) =ᶠ[𝓝 z]
        fun z' => turnTransition Φ Ψ' ((z, T z'), ξ (T z')) := by
      filter_upwards [isOpen_openStrip.eventually_mem hzs] with z' hz'
      show Ψ' (z, Φ' (z', ξ' z')) = Ψ' (z, Φ (T z', ξ (T z')))
      rw [heq z' hz']
    have hcomp : HasFDerivAt (fun z' => turnTransition Φ Ψ' ((z, T z'), ξ (T z'))) _ z :=
      hg.hasFDerivAt.comp (g := fun y => turnTransition Φ Ψ' ((z, y), ξ y)) z
        (hTd z hzs).hasFDerivAt
    have hcompd : HasDerivAt (fun τ => turnTransition Φ Ψ' ((z, θ (τ, z)), ξ (θ (τ, z)))) _ 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (l := fun y => turnTransition Φ Ψ' ((z, y), ξ y))
        (f := fun τ => θ (τ, z)) 0 hg.hasFDerivAt hθd hθ0.symm
    rw [hcompd.deriv, hev.fderiv_eq, hcomp.fderiv]
    rfl
  have hj : ∀ {f g : ℝ × ℝ → Fin d → ℂ}, f =ᶠ[𝓝 x] g → classicalJet f x = classicalJet g x :=
    fun {f g} e => by rw [classicalJet, classicalJet, e.eq_of_nhds, e.fderiv_eq]
  rw [hj hnear, hj hvel] at key
  exact key

/-- The derivative of the turn is continuous along a curve of points of the strip. -/
theorem continuousAt_turnDeriv_comp {f : ℝ → ℝ × ℝ} (hf : ContinuousAt f 0) (hx : f 0 ∈ openStrip) :
    ContinuousAt (fun τ => turnDeriv k (Complex.equivRealProdCLM.symm (f τ))) 0 := by
  have hs : Complex.equivRealProdCLM.symm (f 0) ∈ complexStrip := by
    simpa [complexStrip, Complex.equivRealProdCLM_symm_apply, openStrip] using hx.1
  have hd : ContinuousAt (turnDeriv k) (Complex.equivRealProdCLM.symm (f 0)) :=
    ((DifferentiableOn.contDiffOn (n := 1) (fun w hw =>
        (hasDerivAt_turnStrip hw).differentiableAt.differentiableWithinAt)
        isOpen_complexStrip).continuousOn_deriv_of_isOpen isOpen_complexStrip le_rfl
      |>.congr fun w hw => (hasDerivAt_turnStrip hw).deriv.symm).continuousAt
        (isOpen_complexStrip.mem_nhds hs)
  exact hd.comp' (f := fun τ => Complex.equivRealProdCLM.symm (f τ))
    (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp hf)

/-- The derivative of the turn in the coordinates of the plane. -/
theorem hasFDerivAt_turnStrip (hx : x ∈ openStrip) :
    HasFDerivAt (holoMap (turnStrip k))
      (planeMul (turnDeriv k (Complex.equivRealProdCLM.symm x))) x :=
  hasFDerivAt_holoMap (hasDerivAt_turnStrip (by
    simpa [complexStrip, Complex.equivRealProdCLM_symm_apply, openStrip] using hx.1))

/-- **The column of the turned reading at a point.** -/
theorem fderiv_bandExpr_turned (hk : 0 < k) (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead (dualHeight k) Φ J)
      (rectangleZero (dualHeight k) Φ J))
    (hab' : IsPuncturedCoeff C' U' ρ' R' (rectangleLead k Φ' fun c => turnedFamily (J c))
      (rectangleZero k Φ' fun c => turnedFamily (J c)))
    (hU : (p, (0 : ℝ)) ∈ U) (hU' : (p, (0 : ℝ)) ∈ U')
    (hξ : ContDiffOn ℝ ∞ ξ openStrip)
    (hb : ∀ y ∈ openStrip, ξ y ∈ ball (0 : Fin d → ℂ) ρ)
    (hb' : ∀ y ∈ openStrip, ξ' y ∈ ball (0 : Fin d → ℂ) ρ')
    (hV : ∀ y ∈ openStrip, (y, ξ y) ∈ V) (hV' : ∀ y ∈ openStrip, (y, ξ' y) ∈ V')
    (heq : ∀ y ∈ openStrip,
      Φ' (y, ξ' y) = Φ (holoMap (turnStrip k) y, ξ (holoMap (turnStrip k) y)))
    (h0 : ∀ y ∈ openStrip, bandExpr (deriv (rectangleBandWeight (dualHeight k)))
      (rectangleLead (dualHeight k) Φ J) (rectangleZero (dualHeight k) Φ J) y
      ((p, 0), classicalJet ξ y) = 0)
    (hx : x ∈ openStrip) :
    fderiv ℝ (bandExpr (deriv (rectangleBandWeight k))
        (rectangleLead k Φ' fun c => turnedFamily (J c))
        (rectangleZero k Φ' fun c => turnedFamily (J c)) x)
        ((p, 0), classicalJet ξ' x)
        ((0, 1), classicalJet (fun z => fderiv ℝ
          (fun z' => turnTransition Φ' Ψ' ((z, z'), ξ' z')) z (turnShift k z)) x) =
      turnField Φ Ψ' ((x, holoMap (turnStrip k) x), ξ (holoMap (turnStrip k) x))
        (conjAction
          (rectangleLead (dualHeight k) Φ J (holoMap (turnStrip k) x)
            ((p, 0), ξ (holoMap (turnStrip k) x)))
          (turnDeriv k (Complex.equivRealProdCLM.symm x))
          (fderiv ℝ (bandExpr (deriv (rectangleBandWeight (dualHeight k)))
              (rectangleLead (dualHeight k) Φ J) (rectangleZero (dualHeight k) Φ J)
              (holoMap (turnStrip k) x))
            ((p, 0), classicalJet ξ (holoMap (turnStrip k) x)) ((0, -turnRate k), 0))) := by
  obtain ⟨θ, hθ, hz, hM, hJ⟩ := exists_turnBandPath hk hx
  have htoτ : Tendsto (fun τ : ℝ => (τ, x)) (𝓝 0) (𝓝 (0, x)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have h0x : bandPoint k 0 x + (0, -(0 : ℝ)) = x := by simp [bandPoint]
  have hc := continuousAt_turnDeriv_comp (k := k) (f := fun τ => bandPoint k τ x + (0, -τ))
    (((contDiff_bandPoint k).continuous.comp (continuous_id.prodMk continuous_const)).add
      (continuous_const.prodMk continuous_id.neg)).continuousAt (h0x.symm ▸ hx)
  have key := fderiv_bandExpr_path (e := 0) (h := dualHeight k) (h' := k) (J := J)
    (J' := fun c => turnedFamily (J c)) hf hf' hab hab' hU hU' hξ hb hb' hV hV'
    (T := holoMap (turnStrip k)) (fun y hy => holoMap_turnStrip_mem hy)
    (fun y hy => (hasFDerivAt_turnStrip hy).differentiableAt) heq h0 hx (μ := turnShift k) hθ
    (by
      filter_upwards [hz, isOpen_openStrip.eventually_mem hx] with z hzθ hzs
      rw [(hasFDerivAt_turnStrip hzs).fderiv]
      exact hzθ)
    (hasDerivAt_turnedTranslation hk) turnedTranslation_zero hc
    (by simpa only [zero_add] using htoτ.eventually hM)
    ((htoτ.eventually hJ).mono fun τ hτ => by simpa only [zero_add] using hτ (J p))
  beta_reduce at key
  rwa [h0x, show bandSpeed k 0 x.2 = 1 by simp [bandSpeed], one_smul] at key

end FloerTheory.RectangleSigns

end
