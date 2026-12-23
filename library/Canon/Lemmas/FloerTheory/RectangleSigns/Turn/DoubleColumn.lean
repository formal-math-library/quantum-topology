/-
The height column between the readings of a rectangle and of the rectangle turned twice.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ColumnReading
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleShift
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleTurn

/-!
# The height column under two turns

The points of the bands that follow two turns are the composites of those that follow each turn,
and the translation comes back to itself.  So the height column of a rectangle, carried by the
double turn, is the column of the rectangle turned twice up to a value of the linearisation at the
fixed height: the derivatives in the height and the section correspond with the factor one.

## Main results

* `FloerTheory.RectangleSigns.exists_doubleBandPath`: the points of the bands under two turns.
* `FloerTheory.RectangleSigns.fderiv_bandExpr_doubleTurned`: the column at a point.
* `FloerTheory.RectangleSigns.exists_heightLinearization_doubleTurn`: **the correspondence**.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open Punctured (IsPuncturedCoeff)
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- Moves between bands compose. -/
theorem IsBandMove.comp {s' s s'' : ℝ} {c c' : ℂ} {M M' : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hs : s ≠ 0)
    (h' : IsBandMove s s'' c' M') (h : IsBandMove s' s c M) :
    IsBandMove s' s'' (c' * c) (M'.comp M) := by
  have hd : ∀ a b : ℝ,
      M' (a, b) = (a * c'.re + b * (s * -c'.im),
        a * (s''⁻¹ * c'.im) + b * (s * (s''⁻¹ * c'.re))) := fun a b => by
    rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
      map_smul, h'.1, h'.2]
    simp
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, h.1, hd, Complex.mul_re, Complex.mul_im, Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  · rw [ContinuousLinearMap.comp_apply, h.2, hd, Complex.mul_re, Complex.mul_im, Prod.mk.injEq]
    constructor <;> field_simp <;> ring

/-- Multiplications of the plane compose. -/
theorem planeMul_planeMul (a b : ℂ) (u : ℝ × ℝ) :
    planeMul a (planeMul b u) = planeMul (a * b) u := by
  rw [← Complex.equivRealProdCLM.apply_symm_apply u, planeMul_equivRealProd, planeMul_equivRealProd,
    planeMul_equivRealProd, mul_assoc]

variable {k : ℝ} {x : ℝ × ℝ}

/-- **The points of the band at the height that follow two turns.** -/
theorem exists_doubleBandPath (hk : 0 < k) (hx : x ∈ openStrip) :
    ∃ θ : ℝ × (ℝ × ℝ) → ℝ × ℝ, ∃ c : ℝ → ℂ, ContDiffAt ℝ ∞ θ (0, x) ∧ ContinuousAt c 0 ∧
      c 0 = doubleDeriv k (Complex.equivRealProdCLM.symm x) ∧
      (∀ᶠ z in 𝓝 x, θ (0, z) = holoMap (doubleTurn k) z ∧
        HasDerivAt (fun τ => θ (τ, z))
          (planeMul (doubleDeriv k (Complex.equivRealProdCLM.symm z)) (doubleShift k z)) 0) ∧
      (∀ᶠ τ in 𝓝 0, IsBandMove (bandSpeed k τ x.2) (bandSpeed k τ (θ (τ, x)).2) (c τ)
        (fderiv ℝ (fun z => θ (τ, z)) x)) ∧
      ∀ᶠ τ in 𝓝 0, ∀ {α : Type*} (J : ℝ × ℂ → α),
        turnedFamily (turnedFamily J) (rectanglePoint k τ x) =
          J (rectanglePoint k τ (θ (τ, x))) := by
  set h := dualHeight k with hh
  have hh0 : 0 < h := dualHeight_pos hk
  have hhk : dualHeight h = k := dualHeight_dualHeight hk
  set y := holoMap (turnStrip k) x
  have hy : y ∈ openStrip := holoMap_turnStrip_mem hx
  obtain ⟨θ₁, hθ₁, hz₁, hM₁, hJ₁⟩ := exists_turnBandPath hk hx
  obtain ⟨θ₂, hθ₂, hz₂, hM₂, hJ₂⟩ := exists_turnBandPath hh0 hy
  have h₁0 : θ₁ (0, x) = y := hz₁.self_of_nhds.1
  set δ := turnedTranslation k
  set ψ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q => (δ q.1, θ₁ q) with hψdef
  have hψ0 : ψ (0, x) = ((0 : ℝ), y) := by simp [hψdef, δ, h₁0]
  have hψ : ContDiffAt ℝ ∞ ψ (0, x) :=
    ((contDiffAt_turnedTranslation hk).comp (f := Prod.fst) ((0 : ℝ), x) contDiffAt_fst).prodMk hθ₁
  have hψt : Tendsto ψ (𝓝 (0, x)) (𝓝 ((0 : ℝ), y)) := hψ0 ▸ hψ.continuousAt.tendsto
  have htoτ : Tendsto (fun τ : ℝ => (τ, x)) (𝓝 0) (𝓝 (0, x)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have hδ : ∀ᶠ τ in 𝓝 0, turnedTranslation h (δ τ) = τ := by
    filter_upwards [eventually_gt_nhds (show -k < (0 : ℝ) by linarith)] with τ hτ
    simp only [turnedTranslation, δ, hh]
    rw [add_sub_cancel, dualHeight_dualHeight (by linarith : 0 < k + τ), dualHeight_dualHeight hk]
    ring
  have hevd : ∀ {φ : ℝ × (ℝ × ℝ) → ℝ × ℝ} {a : ℝ × (ℝ × ℝ)}, ContDiffAt ℝ ∞ φ a →
      ∀ᶠ q in 𝓝 a, DifferentiableAt ℝ φ q := fun hφ =>
    ((hφ.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).eventually (by decide)).mono fun q hq =>
      hq.differentiableAt one_ne_zero
  have hc₁ := continuousAt_turnDeriv_comp (k := k) (f := fun τ => bandPoint k τ x + (0, -τ))
    (((contDiff_bandPoint k).continuous.comp (continuous_id.prodMk continuous_const)).add
      (continuous_const.prodMk continuous_id.neg)).continuousAt
    (by simpa [bandPoint, Prod.mk_zero_zero] using hx)
  have hψτ : ContinuousAt (fun τ => ψ (τ, x)) 0 :=
    ContinuousAt.comp (g := ψ) (f := fun τ : ℝ => (τ, x)) hψ.continuousAt
      (continuous_id.prodMk continuous_const).continuousAt
  have hc₂ := continuousAt_turnDeriv_comp (k := h)
    (f := fun τ => bandPoint h (ψ (τ, x)).1 (ψ (τ, x)).2 + (0, -(ψ (τ, x)).1))
    ((ContinuousAt.comp (g := fun q : ℝ × (ℝ × ℝ) => bandPoint h q.1 q.2)
      (f := fun τ => ψ (τ, x)) (contDiff_bandPoint h).continuous.continuousAt hψτ).add
        (continuousAt_const.prodMk hψτ.fst.neg))
    (by simpa [hψ0, bandPoint, Prod.mk_zero_zero] using hy)
  have hs : ∀ᶠ τ in 𝓝 0, bandSpeed h (δ τ) (θ₁ (τ, x)).2 ≠ 0 :=
    ((continuousAt_const.add (hψτ.fst.mul (ContinuousAt.comp'
      (contDiff_bandWeight.continuous_deriv (by simp)).continuousAt hψτ.snd.snd))) :
        ContinuousAt (fun τ => bandSpeed h (δ τ) (θ₁ (τ, x)).2) 0).eventually_ne
      (by simp [δ])
  refine ⟨θ₂ ∘ ψ, _, (hψ0 ▸ hθ₂).comp ((0 : ℝ), x) hψ, hc₂.mul hc₁, ?_, ?_, ?_, ?_⟩
  · show turnDeriv h _ * turnDeriv k _ = _
    rw [hψ0]
    simp only [bandPoint_zero, neg_zero, Prod.mk_zero_zero, add_zero, doubleDeriv, y, h, holoMap,
      ContinuousLinearEquiv.symm_apply_apply]
  · filter_upwards [hz₁, isOpen_openStrip.eventually_mem hx,
      ((contDiffAt_holoMap_turnStrip hx).continuousAt.tendsto.eventually
        (hz₂.and hz₂.eventually_nhds)),
      (((continuous_const.prodMk continuous_id).tendsto y).comp
        (contDiffAt_holoMap_turnStrip hx).continuousAt.tendsto).eventually (hevd hθ₂)]
      with z ⟨h₀, hd₁⟩ hzs ⟨⟨h₀', hd₂⟩, hev⟩ hdiff
    have hψz : ψ (0, z) = ((0 : ℝ), holoMap (turnStrip k) z) := by simp [hψdef, δ, h₀]
    refine ⟨by rw [Function.comp_apply, hψz, h₀', holoMap_doubleTurn], ?_⟩
    set u := holoMap (turnStrip k) z with hu
    have hus : u ∈ openStrip := holoMap_turnStrip_mem hzs
    set L := fderiv ℝ θ₂ (0, u)
    have hdθ : HasFDerivAt θ₂ L (0, u) := hdiff.hasFDerivAt
    have e₁ : L (1, 0) = planeMul (turnDeriv h (Complex.equivRealProdCLM.symm u)) (turnShift h u) :=
      (hdθ.comp_hasDerivAt (f := fun τ : ℝ => (τ, u)) 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 u))).unique hd₂
    have e₂ : ∀ v, L (0, v) = planeMul (turnDeriv h (Complex.equivRealProdCLM.symm u)) v := fun v =>
      congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ => M v)
        ((hdθ.comp (g := θ₂) (f := fun w : ℝ × ℝ => ((0 : ℝ), w)) u
          ((hasFDerivAt_const 0 u).prodMk (hasFDerivAt_id u))).unique
          ((hasFDerivAt_turnStrip hus).congr_of_eventuallyEq (hev.mono fun w hw => hw.1)))
    refine (hdθ.comp_hasDerivAt_of_eq 0 (f := fun τ => ψ (τ, z))
      ((hasDerivAt_turnedTranslation hk).prodMk hd₁) hψz.symm).congr_deriv ?_
    set v := planeMul (turnDeriv k (Complex.equivRealProdCLM.symm z)) (turnShift k z) with hv
    rw [show ((-turnRate k, v) : ℝ × (ℝ × ℝ)) =
        (-turnRate k) • ((1 : ℝ), (0 : ℝ × ℝ)) + ((0 : ℝ), v) by simp,
      map_add, map_smul, e₁, e₂, hv, doubleShift_eq hk hzs, ← hu, doubleDeriv, map_sub, map_smul,
      ← planeMul_planeMul, ← planeMul_planeMul]
    have hne : turnDeriv k (Complex.equivRealProdCLM.symm z) ≠ 0 := by
      have hs : Complex.equivRealProdCLM.symm z ∈ complexStrip := by
        simpa [complexStrip, Complex.equivRealProdCLM_symm_apply, openStrip] using hzs.1
      have hE := cornerExp_sub_one_ne_zero (c := k) hs
      rw [turnDeriv_eq_inv (sub_ne_zero.1 hE)]
      exact inv_ne_zero hE
    rw [planeMul_planeMul (turnDeriv k _), mul_inv_cancel₀ hne]
    have hone : ∀ v : ℝ × ℝ, planeMul 1 v = v := fun v => by
      rw [← Complex.equivRealProdCLM.apply_symm_apply v, planeMul_equivRealProd, one_mul]
    rw [hone, show turnStrip k (Complex.equivRealProdCLM.symm z) =
      Complex.equivRealProdCLM.symm u by
        rw [hu, holoMap, ContinuousLinearEquiv.symm_apply_apply]]
    module
  · filter_upwards [htoτ.eventually hM₁, htoτ.eventually (hψt.eventually hM₂), hδ, hs,
      htoτ.eventually (hevd hθ₁), htoτ.eventually (hψt.eventually (hevd hθ₂))]
      with τ m₁ m₂ hδτ hsτ hd₁ hd₂
    have hd₁' : HasFDerivAt (fun z => θ₁ (τ, z)) (fderiv ℝ (fun z => θ₁ (τ, z)) x) x :=
      (DifferentiableAt.comp (g := θ₁) (f := fun z : ℝ × ℝ => (τ, z)) x hd₁
        ((differentiableAt_const τ).prodMk differentiableAt_id)).hasFDerivAt
    have hd₂' : HasFDerivAt (fun w => θ₂ (δ τ, w))
        (fderiv ℝ (fun w => θ₂ (δ τ, w)) (θ₁ (τ, x))) (θ₁ (τ, x)) :=
      (DifferentiableAt.comp (g := θ₂) (f := fun w : ℝ × ℝ => (δ τ, w)) (θ₁ (τ, x)) hd₂
        ((differentiableAt_const (δ τ)).prodMk differentiableAt_id)).hasFDerivAt
    have hfd : fderiv ℝ (fun z => (θ₂ ∘ ψ) (τ, z)) x = _ := (hd₂'.comp x hd₁').fderiv
    rw [hfd]
    simp only [hψdef, hhk, hδτ] at m₂
    exact IsBandMove.comp hsτ m₂ m₁
  · filter_upwards [htoτ.eventually hJ₁, htoτ.eventually (hψt.eventually hJ₂), hδ]
      with τ j₁ j₂ hδτ α J
    have j := j₂ J
    simp only [hψdef, hhk, hδτ] at j
    rw [j₁ (turnedFamily J)]
    exact j

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {C C' : Finset ℝ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
  {U U' : Set (P × ℝ)} {ρ ρ' R R' : ℝ}
  {J : P → ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}
  {ξ ξ' : ℝ × ℝ → Fin d → ℂ}

/-- **The column of the reading turned twice at a point.** -/
theorem fderiv_bandExpr_doubleTurned (hk : 0 < k) (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead k Φ J) (rectangleZero k Φ J))
    (hab' : IsPuncturedCoeff C' U' ρ' R'
      (rectangleLead k Φ' fun c => turnedFamily (turnedFamily (J c)))
      (rectangleZero k Φ' fun c => turnedFamily (turnedFamily (J c))))
    (hU : (p, (0 : ℝ)) ∈ U) (hU' : (p, (0 : ℝ)) ∈ U')
    (hξ : ContDiffOn ℝ ∞ ξ openStrip) (hb : ∀ y ∈ openStrip, ξ y ∈ ball (0 : Fin d → ℂ) ρ)
    (hb' : ∀ y ∈ openStrip, ξ' y ∈ ball (0 : Fin d → ℂ) ρ')
    (hV : ∀ y ∈ openStrip, (y, ξ y) ∈ V) (hV' : ∀ y ∈ openStrip, (y, ξ' y) ∈ V')
    (heq : ∀ y ∈ openStrip,
      Φ' (y, ξ' y) = Φ (holoMap (doubleTurn k) y, ξ (holoMap (doubleTurn k) y)))
    (h0 : ∀ y ∈ openStrip, bandExpr (deriv (rectangleBandWeight k))
      (rectangleLead k Φ J) (rectangleZero k Φ J) y ((p, 0), classicalJet ξ y) = 0)
    (hx : x ∈ openStrip) :
    fderiv ℝ (bandExpr (deriv (rectangleBandWeight k))
        (rectangleLead k Φ' fun c => turnedFamily (turnedFamily (J c)))
        (rectangleZero k Φ' fun c => turnedFamily (turnedFamily (J c))) x)
        ((p, 0), classicalJet ξ' x)
        ((0, 1), classicalJet (fun z => fderiv ℝ
          (fun z' => turnTransition Φ' Ψ' ((z, z'), ξ' z')) z (doubleShift k z)) x) =
      turnField Φ Ψ' ((x, holoMap (doubleTurn k) x), ξ (holoMap (doubleTurn k) x))
        (conjAction
          (rectangleLead k Φ J (holoMap (doubleTurn k) x)
            ((p, 0), ξ (holoMap (doubleTurn k) x)))
          (doubleDeriv k (Complex.equivRealProdCLM.symm x))
          (fderiv ℝ (bandExpr (deriv (rectangleBandWeight k))
              (rectangleLead k Φ J) (rectangleZero k Φ J) (holoMap (doubleTurn k) x))
            ((p, 0), classicalJet ξ (holoMap (doubleTurn k) x)) ((0, 1), 0))) := by
  obtain ⟨θ, c, hθ, hc, hc0, hz, hM, hJ⟩ := exists_doubleBandPath hk hx
  have hd : ∀ z ∈ openStrip, HasFDerivAt (holoMap (doubleTurn k))
      (planeMul (doubleDeriv k (Complex.equivRealProdCLM.symm z))) z := fun z hzs =>
    hasFDerivAt_holoMap (hasDerivAt_doubleTurn (by
      simpa [complexStrip, Complex.equivRealProdCLM_symm_apply, openStrip] using hzs.1))
  have key := fderiv_bandExpr_path (e := 0) (h := k) (h' := k) (J := J)
    (J' := fun c => turnedFamily (turnedFamily (J c))) hf hf' hab hab' hU hU' hξ hb hb' hV hV'
    (T := holoMap (doubleTurn k))
    (fun y hy => by
      rw [holoMap_doubleTurn]
      exact holoMap_turnStrip_mem (holoMap_turnStrip_mem hy))
    (fun y hy => (hd y hy).differentiableAt) heq h0 hx (μ := doubleShift k) hθ
    (by
      filter_upwards [hz, isOpen_openStrip.eventually_mem hx] with z hzθ hzs
      rw [(hd z hzs).fderiv]
      exact hzθ)
    (hasDerivAt_id 0) rfl hc (by simpa only [zero_add, id_eq] using hM)
    (hJ.mono fun τ hτ => by simpa only [zero_add, id_eq] using hτ (J p))
  rwa [hc0, show bandSpeed k 0 x.2 = 1 by simp [bandSpeed], one_smul] at key

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c e : Fin d → Circle → S} {K : RectangleFields S d}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {Φ₀ Φ₁ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ₀ Ψ₁ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
  {x₁ y₁ z₁ v₁ x₂ y₂ z₂ v₂ : SymmetricProductSpace S d}
  {M M' : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}

/-- **The correspondence.**  The derivatives in the height and the section at the readings of a
rectangle and of the rectangle turned twice correspond with factor one. -/
theorem exists_heightLinearization_doubleTurn (hk : 1 / 5 ≤ k)
    (hS : IsRectangleSpace a b c e K x₁ y₁ z₁ v₁ M)
    (hS' : IsRectangleSpace c e a b (turnedFamily (turnedFamily K)) x₂ y₂ z₂ v₂ M')
    {η η' : RectangleW d hk}
    (hr : IsRectangleReading a b c e K q hk Φ₀ Ψ₀ 0 η)
    (hr' : IsRectangleReading c e a b (turnedFamily (turnedFamily K)) (turnPair (turnPair q)) hk
      Φ₁ Ψ₁ 0 η')
    (hclosed : IsClosed (range (sliceLinearization (turnedFamily (turnedFamily K)) hk Φ₁ 0 η')))
    (P : RectangleW d hk →L[ℝ] RectangleW d hk) (Q : RectangleE d k →L[ℝ] RectangleE d k)
    (hPQ : ∀ ζ, Q (sliceLinearization K hk Φ₀ 0 η ζ) =
      sliceLinearization (turnedFamily (turnedFamily K)) hk Φ₁ 0 η' (P ζ))
    (hQ : ∀ f : RectangleE d k, ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)]
      fun p => turnField Φ₀ Ψ₁
        ((p, holoMap (doubleTurn k) p), Punctured.rep η (holoMap (doubleTurn k) p))
        (conjAction (rectangleLead k Φ₀ (fun _ : EuclideanSpace ℝ (Fin 0) => K)
            (holoMap (doubleTurn k) p) ((0, 0), Punctured.rep η (holoMap (doubleTurn k) p)))
          (changeFactor ({0, k} : Finset ℝ) ({0, k} : Finset ℝ) (doubleTurn k) (doubleDeriv k) p)
          (f (holoMap (doubleTurn k) p)))) :
    ∃ w : RectangleW d hk, ∀ t ζ, Q (heightLinearization K hk Φ₀ 0 η (t, ζ)) =
      heightLinearization (turnedFamily (turnedFamily K)) hk Φ₁ 0 η' (t, P ζ + t • w) := by
  have hk0 := pos_of_fifth_le hk
  obtain ⟨x₀, y₀, z₀, v₀, V, W, ρ, R, hsm, hc, hq, -, hs, h0⟩ := hr
  obtain ⟨x₃, y₃, z₃, v₃, V', W', ρ', R', hsm', hc', hq', -, hs', -⟩ := hr'
  obtain ⟨_, hab⟩ := hS.coeff _ _ _ _ _ hk Φ₀ Ψ₀ V W ρ R hc
  obtain ⟨_, hab'⟩ := hS'.coeff _ _ _ _ _ hk Φ₁ Ψ₁ V' W' ρ' R' hc'
  rw [add_zero] at hq hq'
  rw [hq] at hsm
  rw [hq'] at hsm'
  have hU : ((0, 0) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius k) (bandRadius k) :=
    have h := bandRadius_pos hk0
    ⟨mem_univ _, neg_neg_iff_pos.2 h, h⟩
  have hξ := contDiffOn_section hc hs hsm
  have hξ' := contDiffOn_section hc' hs' hsm'
  have hsub : openStrip ⊆ rectangleStrip k := fun p hp => by
    rw [rectangleStrip_eq]
    exact Punctured.openStrip_subset_puncturedStrip hp
  have hmaps : MapsTo (holoMap (doubleTurn k)) openStrip openStrip := fun p hp => by
    rw [holoMap_doubleTurn]
    exact holoMap_turnStrip_mem (holoMap_turnStrip_mem hp)
  have heq : ∀ p ∈ openStrip, Φ₁ (p, Punctured.rep η' p) =
      Φ₀ (holoMap (doubleTurn k) p, Punctured.rep η (holoMap (doubleTurn k) p)) := fun p hp => by
    rw [← (isBandSection_zero.1 hs').2 p (hsub hp),
      stripForm_turnPair_twice hk0 hq (Punctured.openStrip_subset_puncturedStrip hp)]
    exact (isBandSection_zero.1 hs).2 _ (hsub (hmaps hp))
  have hμ : ContDiffOn ℝ ∞ (doubleShift k) (Punctured.puncturedStrip ({0, k} : Finset ℝ)) :=
    fun p hp => (contDiffAt_doubleShift hk0 (cornerExp_ne_one_of_mem hp (by simp))
      (cornerExp_ne_one_of_mem hp (by simp))).contDiffWithinAt
  obtain ⟨g, hg, N₀, htail⟩ := exists_tail_readVelocity_of_decay (μ := doubleShift k) hc' hs' hξ'
    (exists_doubleShift_far hk0) fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp'
      · obtain ⟨ε, hε, h⟩ := exists_doubleShift_zero hk0
        refine ⟨ε, hε, |turnRate k * Real.exp (π * k)|, fun x hx hs => ?_⟩
        rw [h x hs]
        exact norm_le_of_eq_mul_sub_one (cornerExp_sub_one_ne_zero (mem_interior_strip_iff.1 hx))
      · obtain rfl := Finset.mem_singleton.1 hp'
        obtain ⟨ε, hε, h⟩ := exists_doubleShift_height hk0
        refine ⟨ε, hε, |turnRate p|, fun x hx hs => ?_⟩
        rw [h x hs]
        exact norm_le_of_eq_mul_sub_one (cornerExp_sub_one_ne_zero (mem_interior_strip_iff.1 hx))
  have hball : ∀ p, Punctured.rep η p ∈ ball (0 : Fin d → ℂ) ρ := fun p =>
    let ⟨_, hr, hle⟩ := hs.exists_norm_le
    mem_ball_zero_iff.2 ((hle p).trans_lt hr)
  have hball' : ∀ p, Punctured.rep η' p ∈ ball (0 : Fin d → ℂ) ρ' := fun p =>
    let ⟨_, hr, hle⟩ := hs'.exists_norm_le
    mem_ball_zero_iff.2 ((hle p).trans_lt hr)
  have hV : ∀ p ∈ openStrip, (p, Punctured.rep η p) ∈ V :=
    fun p hp => (sectionPoint_mem hc hs (hsub hp)).1
  have hV' : ∀ p ∈ openStrip, (p, Punctured.rep η' p) ∈ V' :=
    fun p hp => (sectionPoint_mem hc' hs' (hsub hp)).1
  have hso := hξ.mono (Punctured.openStrip_subset_puncturedStrip (C := ({0, k} : Finset ℝ)))
  obtain ⟨w, hw⟩ := exists_column (κ := 1) hk hk (isWeightChange_doubleTurn hk0) hab hab' hU hU
    hs.exists_norm_le hs'.exists_norm_le hso
    (hξ'.mono Punctured.openStrip_subset_puncturedStrip) hclosed Q hQ
    (Δ := readVelocity Φ₁ Ψ₁ (Punctured.rep η') (doubleShift k))
    (contDiffOn_readVelocity hc'.isChartFamily hξ' hμ
      fun p hp => (sectionPoint_mem hc' hs' (rectangleStrip_eq k ▸ hp)).1)
    (fun p hp he => readVelocity_mem_realSubspace hc' hs' hξ'
      (fun r hr => Punctured.rep_mem_edge η' hr) hp he (doubleShift_fst_eq_zero he))
    one_ne_zero (fun x hx => by
      have key := fderiv_bandExpr_doubleTurned hk0 hc.isChartFamily hc'.isChartFamily
        (J := fun _ : EuclideanSpace ℝ (Fin 0) => K) hab hab' hU hU hso (fun p _ => hball p)
        (fun p _ => hball' p) hV hV' heq
        (fun y hy => bandExpr_eq_zero_of_ae hab hU hso (fun p _ => hball p)
          (ae_bandExpr_classical hab hU hs.exists_norm_le hso h0) hy) hx
      have e : EqOn (readVelocity Φ₁ Ψ₁ (Punctured.rep η') (doubleShift k)) (fun p => fderiv ℝ
          (fun p' => turnTransition Φ₁ Ψ₁ ((p, p'), Punctured.rep η' p')) p (doubleShift k p))
          openStrip := fun p hp => by
        rw [readVelocity, fderivWithin_of_mem_nhds
          (mem_of_superset (isOpen_openStrip.mem_nhds hp) fun r hr =>
            Punctured.puncturedStrip_subset
              (Punctured.openStrip_subset_puncturedStrip (C := ({0, k} : Finset ℝ)) hr))]
        rfl
      have e' := e.eventuallyEq_of_mem (isOpen_openStrip.mem_nhds hx)
      rw [classicalJet, classicalJet, ← e'.eq_of_nhds, ← e'.fderiv_eq] at key
      exact key)
    hg htail
  rw [inv_one] at hw
  refine ⟨w, fun t ζ => ?_⟩
  simpa using correspondence_of_column hw hPQ t ζ

end FloerTheory.RectangleSigns

end
