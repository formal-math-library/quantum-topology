/-
The height columns of a rectangle read in two chart families at moving points.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.BandComposite
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartDerivative

/-!
# The height columns at moving points

Let a zero of the expression of rectangles be read in a second chart family at points `θ τ` that
follow the heights, conformal up to the speeds of the two bands.  Differentiating the relation of
the two expressions at `τ = 0` gives inside the strip: the second height column plus the second
linearisation at the velocity of the read value is the change of the first height column times the
rate of the first height and the speed of the second band.

## Main results

* `FloerTheory.RectangleSigns.fderiv_bandExpr_moving`: **the identity of the columns**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open Punctured (IsPuncturedCoeff)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- An operator that is continuous at a zero of a differentiable curve passes to the derivative. -/
theorem hasDerivAt_apply_of_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → E →L[ℝ] F} {g : ℝ → E} {g' : E}
    (hG : ContinuousAt G 0) (hg : HasDerivAt g g' 0) (h0 : g 0 = 0) :
    HasDerivAt (fun τ => G τ (g τ)) (G 0 g') 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  refine (((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto
    (G 0, g')).comp ((hG.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hg)).congr fun τ => ?_
  simp [slope_def_module, h0]

variable {C : Finset ℝ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set (P × ℝ)}
  {ρ R : ℝ} {a : TR.LeadCoeff d (P × ℝ)} {b : TR.ZeroCoeff d (P × ℝ)} {h : ℝ}

/-- On the open strip the expression of rectangles is smooth jointly. -/
theorem contDiffOn_bandExpr (hab : IsPuncturedCoeff C U ρ R a b) :
    ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ) × ((P × ℝ) × TR.Jet d) =>
        bandExpr (deriv (rectangleBandWeight h)) a b q.1 q.2)
      (openStrip ×ˢ (U ×ˢ (ball (0 : Fin d → ℂ) ρ ×ˢ
        (univ : Set ((Fin d → ℂ) × (Fin d → ℂ)))))) := by
  have hw : ContDiff ℝ ∞ (deriv (rectangleBandWeight h)) :=
    (contDiff_infty_iff_deriv.1 contDiff_bandWeight).2
  have hπ : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ((P × ℝ) × TR.Jet d) =>
      (q.2.1.2 * deriv (rectangleBandWeight h) q.1.2) • q.2.2.2.1 := by
    refine ((contDiff_snd.fst.snd).mul (hw.comp contDiff_fst.snd)).smul ?_
    exact contDiff_snd.snd.snd.fst
  exact (hab.contDiffOn_jetExpr.add hπ.contDiffOn).congr fun q _ => rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {h' : ℝ}
  {J J' : P → ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) q}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The structure squares to minus one when the coefficient does. -/
theorem flatPath_sq_of_lead (hf : GLUA.IsChartFamily Φ Ψ V W) {p : P} {δ : ℝ} {y : ℝ × ℝ}
    {v : Fin d → ℂ} (hV : (y, v) ∈ V)
    (hsq : ∀ w, rectangleLead h Φ J y ((p, δ), v) (rectangleLead h Φ J y ((p, δ), v) w) = -w)
    (w : Fin d → ℂ) :
    GLUB.flatPath (fun _ => J p (rectanglePoint h δ y)) y.1 (Φ (y, v))
      (GLUB.flatPath (fun _ => J p (rectanglePoint h δ y)) y.1 (Φ (y, v)) w) = -w := by
  have hi := hf.isInvertible _ hV
  obtain ⟨e, rfl⟩ := hi.bijective.2 w
  have hA : ∀ u, GLUB.fibreDeriv Φ (y, v) (rectangleLead h Φ J y ((p, δ), v) u) =
      GLUB.flatPath (fun _ => J p (rectanglePoint h δ y)) y.1 (Φ (y, v))
        (GLUB.fibreDeriv Φ (y, v) u) := fun u => by
    simp only [rectangleLead, GLUB.chartA, ContinuousLinearMap.comp_apply, hi.self_apply_inverse]
  rw [← hA, ← hA, hsq, map_neg]


variable {C' : Finset ℝ} {U' : Set (P × ℝ)} {ρ' R' : ℝ} {θ : ℝ × (ℝ × ℝ) → ℝ × ℝ}
  {δ : ℝ → ℝ} {δ₁ e : ℝ} {c : ℝ → ℂ} {p : P} {ξ : ℝ × ℝ → Fin d → ℂ} {x : ℝ × ℝ}

/-- The jet of a `C²` family has the jet of the velocity as derivative. -/
theorem hasDerivAt_classicalJet {G : ℝ × (ℝ × ℝ) → Fin d → ℂ} {x : ℝ × ℝ}
    (hG : ContDiffAt ℝ 2 G (0, x)) :
    HasDerivAt (fun τ => classicalJet (fun z => G (τ, z)) x)
      (classicalJet (fun z => deriv (fun τ => G (τ, z)) 0) x) 0 := by
  have hGev : ∀ᶠ q in 𝓝 ((0 : ℝ), x), ContDiffAt ℝ 2 G q := hG.eventually (by decide)
  have hvel : (fun z => deriv (fun τ => G (τ, z)) 0) =ᶠ[𝓝 x]
      fun z => fderiv ℝ G (0, z) (1, 0) := by
    filter_upwards [((Continuous.prodMk_right (0 : ℝ)).tendsto x).eventually hGev] with z hz
    exact (HasFDerivAt.comp_hasDerivAt (l := G) (f := fun τ : ℝ => (τ, z)) 0
      (hz.differentiableAt (by decide)).hasFDerivAt
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))).deriv
  have hτd : HasDerivAt (fun τ : ℝ => (τ, x)) ((1 : ℝ), (0 : ℝ × ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  have hval : HasDerivAt (fun τ => G (τ, x)) (deriv (fun τ => G (τ, x)) 0) 0 :=
    (HasFDerivAt.comp_hasDerivAt (l := G) (f := fun τ : ℝ => (τ, x)) 0
      (hG.differentiableAt (by decide)).hasFDerivAt hτd).differentiableAt.hasDerivAt
  have hD2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (0, x)) (0, x) :=
    ((hG.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm := hG.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hpart : ∀ e : ℝ × ℝ, HasDerivAt (fun τ => fderiv ℝ (fun z => G (τ, z)) x e)
      (fderiv ℝ (fun z => deriv (fun τ => G (τ, z)) 0) x e) 0 := fun e => by
    have h₁ : HasDerivAt (fun τ => fderiv ℝ G (τ, x) ((0 : ℝ), e))
        (fderiv ℝ (fderiv ℝ G) (0, x) ((1 : ℝ), (0 : ℝ × ℝ)) ((0 : ℝ), e)) 0 :=
      (ContinuousLinearMap.apply ℝ (Fin d → ℂ) ((0 : ℝ), e)).hasFDerivAt.comp_hasDerivAt 0
        (hD2.comp_hasDerivAt 0 hτd)
    have h₂ : HasFDerivAt (fun z => fderiv ℝ G ((0 : ℝ), z) ((1 : ℝ), (0 : ℝ × ℝ)))
        ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) ((1 : ℝ), (0 : ℝ × ℝ))).comp
          ((fderiv ℝ (fderiv ℝ G) (0, x)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))) x :=
      HasFDerivAt.comp
        (g := fun T : ℝ × (ℝ × ℝ) →L[ℝ] (Fin d → ℂ) => T ((1 : ℝ), (0 : ℝ × ℝ)))
        (f := fun z => fderiv ℝ G ((0 : ℝ), z)) x
        (ContinuousLinearMap.apply ℝ (Fin d → ℂ) ((1 : ℝ), (0 : ℝ × ℝ))).hasFDerivAt
        (hD2.comp x (hasFDerivAt_prodMk_right (0 : ℝ) x))
    rw [hvel.fderiv_eq, h₂.fderiv]
    refine (h₁.congr_deriv
      (hsymm ((0 : ℝ), e) ((1 : ℝ), (0 : ℝ × ℝ))).symm).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).eventually hGev]
      with τ hτ
    exact congrArg (fun T : ℝ × ℝ →L[ℝ] (Fin d → ℂ) => T e) (HasFDerivAt.comp (g := G)
      (f := fun z : ℝ × ℝ => (τ, z)) x (hτ.differentiableAt (by decide)).hasFDerivAt
      (hasFDerivAt_prodMk_right τ x)).fderiv
  exact hval.prodMk ((hpart (1, 0)).prodMk (hpart (0, 1)))

/-- A function of a height and a point that vanishes at the height zero, at moving points. -/
theorem hasDerivAt_of_zero_slice {F : ℝ × (ℝ × ℝ) → Fin d → ℂ} {y₀ : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (0, y₀)) (hz : ∀ᶠ z in 𝓝 y₀, F (0, z) = 0) {f₁ : Fin d → ℂ}
    (h₁ : HasDerivAt (fun t => F (t, y₀)) f₁ 0) {w : ℝ → ℝ × ℝ} {w' : ℝ × ℝ}
    (hw : HasDerivAt w w' 0) (hw0 : w 0 = y₀) (hδ : HasDerivAt δ δ₁ 0) (hδ0 : δ 0 = 0) :
    HasDerivAt (fun τ => F (δ τ, w τ)) (δ₁ • f₁) 0 := by
  have e₁ : fderiv ℝ F (0, y₀) ((0 : ℝ), w') = 0 :=
    congrArg (fun T : ℝ × ℝ →L[ℝ] (Fin d → ℂ) => T w')
      ((HasFDerivAt.comp (g := F) (f := fun z : ℝ × ℝ => ((0 : ℝ), z)) y₀ hF.hasFDerivAt
          (hasFDerivAt_prodMk_right (0 : ℝ) y₀)).unique
        ((hasFDerivAt_const (0 : Fin d → ℂ) y₀).congr_of_eventuallyEq hz))
  have e₂ : fderiv ℝ F (0, y₀) ((1 : ℝ), (0 : ℝ × ℝ)) = f₁ :=
    (HasFDerivAt.comp_hasDerivAt (l := F) (f := fun t : ℝ => (t, y₀)) 0 hF.hasFDerivAt
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y₀))).unique h₁
  refine (HasFDerivAt.comp_hasDerivAt_of_eq (l := F) (f := fun τ => (δ τ, w τ)) 0 hF.hasFDerivAt
    (hδ.prodMk hw) (by rw [hδ0, hw0])).congr_deriv ?_
  have he : (δ₁, w') = δ₁ • ((1 : ℝ), (0 : ℝ × ℝ)) + ((0 : ℝ), w') := by simp
  rw [he, map_add, map_smul, e₁, e₂, add_zero]

/-- The expression at the points that follow the heights. -/
theorem hasDerivAt_bandExpr_moving (hab : IsPuncturedCoeff C U ρ R a b) {w : ℝ → ℝ × ℝ}
    {w' : ℝ × ℝ} (hU : (p, (0 : ℝ)) ∈ U) (hy : w 0 ∈ openStrip) (hw : HasDerivAt w w' 0)
    (hδ : HasDerivAt δ δ₁ 0) (hδ0 : δ 0 = 0) (hξ : ContDiffOn ℝ ∞ ξ openStrip)
    (hb : ξ (w 0) ∈ ball (0 : Fin d → ℂ) ρ)
    (h0 : ∀ y ∈ openStrip,
      bandExpr (deriv (rectangleBandWeight h)) a b y ((p, 0), classicalJet ξ y) = 0) :
    HasDerivAt
      (fun τ => bandExpr (deriv (rectangleBandWeight h)) a b (w τ) ((p, δ τ), classicalJet ξ (w τ)))
      (fderiv ℝ (bandExpr (deriv (rectangleBandWeight h)) a b (w 0))
        ((p, 0), classicalJet ξ (w 0)) ((0, δ₁), 0)) 0 := by
  have hB := ((contDiffOn_bandExpr (h := h) hab).contDiffAt ((isOpen_openStrip.prod
    (hab.isOpen.prod (isOpen_ball.prod isOpen_univ))).mem_nhds
      (x := (w 0, ((p, (0 : ℝ)), classicalJet ξ (w 0)))) ⟨hy, hU, hb, mem_univ _⟩)
      ).differentiableAt (by simp)
  have hjξ : DifferentiableAt ℝ (classicalJet ξ) (w 0) := by
    have h := hξ.contDiffAt (isOpen_openStrip.mem_nhds hy)
    have hd := h.fderiv_right (m := ∞) le_rfl
    exact (h.prodMk ((hd.clm_apply contDiffAt_const).prodMk
      (hd.clm_apply contDiffAt_const))).differentiableAt (by simp)
  obtain ⟨Bd, hBd⟩ : ∃ Bd : (ℝ × ℝ) × ((P × ℝ) × TR.Jet d) → Fin d → ℂ,
      ∀ y z, Bd (y, z) = bandExpr (deriv (rectangleBandWeight h)) a b y z :=
    ⟨fun q => bandExpr (deriv (rectangleBandWeight h)) a b q.1 q.2, fun _ _ => rfl⟩
  simp only [← hBd] at hB h0 ⊢
  rw [show bandExpr (deriv (rectangleBandWeight h)) a b (w 0) = fun z => Bd (w 0, z) from
    funext fun z => (hBd _ z).symm]
  replace hB : DifferentiableAt ℝ Bd (w 0, ((p, (0 : ℝ)), classicalJet ξ (w 0))) := hB
  set z₀ : (P × ℝ) × TR.Jet d := ((p, (0 : ℝ)), classicalJet ξ (w 0)) with hz₀
  have hBy : DifferentiableAt ℝ (fun z => Bd (w 0, z)) z₀ :=
    DifferentiableAt.comp (g := Bd) (f := fun z => (w 0, z)) z₀ hB
      ((differentiableAt_const (w 0)).prodMk differentiableAt_id)
  have hF : DifferentiableAt ℝ
      (fun q : ℝ × (ℝ × ℝ) => Bd (q.2, ((p, q.1), classicalJet ξ q.2))) (0, w 0) :=
    DifferentiableAt.comp (g := Bd)
      (f := fun q : ℝ × (ℝ × ℝ) => (q.2, ((p, q.1), classicalJet ξ q.2))) ((0 : ℝ), w 0) hB
      (differentiableAt_snd.prodMk (((differentiableAt_const p).prodMk differentiableAt_fst).prodMk
        (DifferentiableAt.comp (g := classicalJet ξ) (f := Prod.snd) ((0 : ℝ), w 0) hjξ
          differentiableAt_snd)))
  have hin : HasDerivAt (fun t : ℝ => ((p, t), classicalJet ξ (w 0)))
      (((0 : P), (1 : ℝ)), (0 : TR.Jet d)) 0 :=
    ((hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_id (0 : ℝ))).prodMk
      (hasDerivAt_const (0 : ℝ) (classicalJet ξ (w 0)))
  refine (hasDerivAt_of_zero_slice hF ((isOpen_openStrip.eventually_mem hy).mono h0)
    (HasFDerivAt.comp_hasDerivAt (l := fun z => Bd (w 0, z))
      (f := fun t : ℝ => ((p, t), classicalJet ξ (w 0))) 0 hBy.hasFDerivAt hin)
    hw rfl hδ hδ0).congr_deriv ?_
  rw [← map_smul]
  exact congrArg _ (by simp)

include d in
/-- The factor between the expressions is continuous. -/
theorem continuousAt_moveFactor (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead h Φ J) (rectangleZero h Φ J))
    {w : ℝ → ℝ × ℝ} (hU : (p, δ 0) ∈ U) (hw : ContinuousAt w 0) (hy : w 0 ∈ openStrip)
    (hδ : ContinuousAt δ 0) (hc : ContinuousAt c 0) (hξ : ContinuousAt ξ (w 0))
    (hb : ξ (w 0) ∈ ball (0 : Fin d → ℂ) ρ) (hs : bandSpeed h (δ 0) (w 0).2 ≠ 0)
    (hm : ((x, w 0), ξ (w 0)) ∈ turnDomain Φ V W') :
    ContinuousAt (fun τ => (bandSpeed h' (e + τ) x.2 / bandSpeed h (δ τ) (w τ).2) •
      (turnField Φ Ψ' ((x, w τ), ξ (w τ))).comp
        (conjAction (rectangleLead h Φ J (w τ) ((p, δ τ), ξ (w τ))) (c τ))) 0 := by
  obtain ⟨hD, -, hTF⟩ := contDiffOn_pairChange hf hf'
  have hξc : ContinuousAt (fun τ => ξ (w τ)) 0 := ContinuousAt.comp' (g := ξ) hξ hw
  have hq : ContinuousAt
      (fun τ => bandSpeed h' (e + τ) x.2 / bandSpeed h (δ τ) (w τ).2) 0 := by
    refine ((continuous_const.add
      ((continuous_const.add continuous_id).mul continuous_const)).continuousAt).div
      (continuousAt_const.add (hδ.mul
        (ContinuousAt.comp' (contDiff_bandWeight.continuous_deriv (by simp)).continuousAt
          hw.snd))) hs
  have hT : ContinuousAt (fun τ => turnField Φ Ψ' ((x, w τ), ξ (w τ))) 0 :=
    ContinuousAt.comp_of_eq (g := turnField Φ Ψ') (f := fun τ => ((x, w τ), ξ (w τ)))
      (hTF.contDiffAt (hD.mem_nhds hm)).continuousAt
      ((continuousAt_const.prodMk hw).prodMk hξc) rfl
  have hA : ContinuousAt (fun τ => rectangleLead h Φ J (w τ) ((p, δ τ), ξ (w τ))) 0 := by
    have hL := ((hab.contDiffOn_lead.mono
      (prod_mono Punctured.openStrip_subset_puncturedStrip Subset.rfl)).contDiffAt
      ((isOpen_openStrip.prod (hab.isOpen.prod isOpen_ball)).mem_nhds
        (x := (w 0, ((p, δ 0), ξ (w 0)))) ⟨hy, hU, hb⟩)).continuousAt
    exact ContinuousAt.comp_of_eq (f := fun τ => (w τ, ((p, δ τ), ξ (w τ)))) hL
      (hw.prodMk ((continuousAt_const.prodMk hδ).prodMk hξc)) rfl
  exact hq.smul (hT.clm_comp (((Complex.continuous_re.continuousAt.comp hc).smul
    continuousAt_const).sub ((Complex.continuous_im.continuousAt.comp hc).smul hA)))

/-- **The identity of the columns.** -/
theorem fderiv_bandExpr_moving (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead h Φ J) (rectangleZero h Φ J))
    (hab' : IsPuncturedCoeff C' U' ρ' R' (rectangleLead h' Φ' J') (rectangleZero h' Φ' J'))
    (hU : (p, (0 : ℝ)) ∈ U) (hU' : (p, e) ∈ U') (hx : x ∈ openStrip)
    (hθ : ContDiffAt ℝ ∞ θ (0, x)) (hy : θ (0, x) ∈ openStrip)
    (hδ : HasDerivAt δ δ₁ 0) (hδ0 : δ 0 = 0) (hc : ContinuousAt c 0)
    (hM : ∀ᶠ τ in 𝓝 0, IsBandMove (bandSpeed h' (e + τ) x.2) (bandSpeed h (δ τ) (θ (τ, x)).2) (c τ)
      (fderiv ℝ (fun z => θ (τ, z)) x))
    (hJ : ∀ᶠ τ in 𝓝 0,
      J' p (rectanglePoint h' (e + τ) x) = J p (rectanglePoint h (δ τ) (θ (τ, x))))
    (hξ : ContDiffOn ℝ ∞ ξ openStrip) (hb : ξ (θ (0, x)) ∈ ball (0 : Fin d → ℂ) ρ)
    (h0 : ∀ y ∈ openStrip, bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J)
      (rectangleZero h Φ J) y ((p, 0), classicalJet ξ y) = 0)
    (hm : ((x, θ (0, x)), ξ (θ (0, x))) ∈ turnDomain Φ V W')
    (hb' : turnTransition Φ Ψ' ((x, θ (0, x)), ξ (θ (0, x))) ∈ ball (0 : Fin d → ℂ) ρ') :
    fderiv ℝ (bandExpr (deriv (rectangleBandWeight h')) (rectangleLead h' Φ' J')
        (rectangleZero h' Φ' J') x)
        ((p, e), classicalJet (fun z =>
          turnTransition Φ Ψ' ((z, θ (0, z)), ξ (θ (0, z)))) x)
        ((0, 1), classicalJet (fun z => deriv (fun τ =>
          turnTransition Φ Ψ' ((z, θ (τ, z)), ξ (θ (τ, z)))) 0) x) =
      bandSpeed h' e x.2 • turnField Φ Ψ' ((x, θ (0, x)), ξ (θ (0, x)))
        (conjAction (rectangleLead h Φ J (θ (0, x)) ((p, 0), ξ (θ (0, x)))) (c 0)
          (fderiv ℝ (bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J)
              (rectangleZero h Φ J) (θ (0, x)))
            ((p, 0), classicalJet ξ (θ (0, x))) ((0, δ₁), 0))) := by
  set y₀ := θ (0, x)
  obtain ⟨hD, hTT, -⟩ := contDiffOn_pairChange hf hf'
  set G : ℝ × (ℝ × ℝ) → Fin d → ℂ :=
    fun q => turnTransition Φ Ψ' ((q.2, θ q), ξ (θ q))
  have hξat : ∀ {y : ℝ × ℝ}, y ∈ openStrip → ContDiffAt ℝ ∞ ξ y := fun hy =>
    hξ.contDiffAt (isOpen_openStrip.mem_nhds hy)
  have hι : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => ((q.2, θ q), ξ (θ q))) (0, x) :=
    (contDiffAt_snd.prodMk hθ).prodMk ((hξat hy).comp (0, x) hθ)
  have hG2 : ContDiffAt ℝ 2 G (0, x) :=
    (ContDiffAt.comp (g := turnTransition Φ Ψ')
      (f := fun q : ℝ × (ℝ × ℝ) => ((q.2, θ q), ξ (θ q))) (0, x)
      (hTT.contDiffAt (hD.mem_nhds hm)) hι).of_le (WithTop.coe_le_coe.2 le_top)
  have htoτ : Tendsto (fun τ : ℝ => (τ, x)) (𝓝 0) (𝓝 (0, x)) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  have hθτ : HasDerivAt (fun τ => θ (τ, x)) (fderiv ℝ θ (0, x) ((1 : ℝ), (0 : ℝ × ℝ))) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := θ) (f := fun τ : ℝ => (τ, x)) 0
      (hθ.differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
  have hs0 : bandSpeed h (δ 0) (θ (0, x)).2 = 1 := by simp [hδ0, bandSpeed]
  have hg := hasDerivAt_bandExpr_moving (w := fun τ => θ (τ, x)) hab hU hy hθτ hδ hδ0 hξ hb h0
  have hrhs := hasDerivAt_apply_of_zero
    (continuousAt_moveFactor (e := e) (h' := h') (w := fun τ => θ (τ, x)) (x := x) hf hf' hab
      (by rw [hδ0]; exact hU) hθτ.continuousAt hy hδ.continuousAt hc (hξat hy).continuousAt hb
      (hs0 ▸ one_ne_zero) hm) hg (by rw [hδ0]; exact h0 y₀ hy)
  have hBx : DifferentiableAt ℝ (bandExpr (deriv (rectangleBandWeight h')) (rectangleLead h' Φ' J')
      (rectangleZero h' Φ' J') x) ((p, e), classicalJet (fun z => G (0, z)) x) :=
    DifferentiableAt.comp
      (g := fun q : (ℝ × ℝ) × ((P × ℝ) × TR.Jet d) => bandExpr (deriv (rectangleBandWeight h'))
        (rectangleLead h' Φ' J') (rectangleZero h' Φ' J') q.1 q.2)
      (f := fun z => (x, z)) ((p, e), classicalJet (fun z => G (0, z)) x)
      (((contDiffOn_bandExpr (h := h') hab').contDiffAt ((isOpen_openStrip.prod
        (hab'.isOpen.prod (isOpen_ball.prod isOpen_univ))).mem_nhds
        (x := (x, ((p, e), classicalJet (fun z => G (0, z)) x)))
        ⟨hx, hU', hb', mem_univ _⟩)).differentiableAt (by simp))
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hlhs := HasFDerivAt.comp_hasDerivAt_of_eq (l := bandExpr (deriv (rectangleBandWeight h'))
      (rectangleLead h' Φ' J') (rectangleZero h' Φ' J') x)
    (f := fun τ : ℝ => ((p, e + τ), classicalJet (fun z => G (τ, z)) x)) 0 hBx.hasFDerivAt
    (((hasDerivAt_const (0 : ℝ) p).prodMk ((hasDerivAt_id (0 : ℝ)).const_add e)).prodMk
      (hasDerivAt_classicalJet hG2)) (by simp)
  have hev : (bandExpr (deriv (rectangleBandWeight h')) (rectangleLead h' Φ' J')
        (rectangleZero h' Φ' J') x ∘ fun τ : ℝ => ((p, e + τ), classicalJet (fun z => G (τ, z)) x))
      =ᶠ[𝓝 0] fun τ => ((bandSpeed h' (e + τ) x.2 / bandSpeed h (δ τ) (θ (τ, x)).2) •
        (turnField Φ Ψ' ((x, θ (τ, x)), ξ (θ (τ, x)))).comp
          (conjAction (rectangleLead h Φ J (θ (τ, x)) ((p, δ τ), ξ (θ (τ, x)))) (c τ)))
        (bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J) (rectangleZero h Φ J)
          (θ (τ, x)) ((p, δ τ), classicalJet ξ (θ (τ, x)))) := by
    have hθev : ∀ᶠ q in 𝓝 ((0 : ℝ), x), DifferentiableAt ℝ θ q :=
      ((hθ.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).eventually (by decide)).mono fun q hq =>
        hq.differentiableAt one_ne_zero
    have hsev : ∀ᶠ τ in 𝓝 0, bandSpeed h (δ τ) (θ (τ, x)).2 ≠ 0 :=
      (continuousAt_const.add (hδ.continuousAt.mul
        (ContinuousAt.comp' (contDiff_bandWeight.continuous_deriv (by simp)).continuousAt
          hθτ.continuousAt.snd))).eventually_ne (hs0.trans_ne one_ne_zero)
    have hUev : ∀ᶠ τ in 𝓝 0, (θ (τ, x), ((p, δ τ), ξ (θ (τ, x)))) ∈
        openStrip ×ˢ (U ×ˢ ball (0 : Fin d → ℂ) ρ) :=
      (hθτ.continuousAt.prodMk ((continuousAt_const.prodMk hδ.continuousAt).prodMk
        (ContinuousAt.comp' (g := ξ) (hξat hy).continuousAt hθτ.continuousAt))).eventually_mem
          ((isOpen_openStrip.prod (hab.isOpen.prod isOpen_ball)).mem_nhds
            (by rw [hδ0]; exact ⟨hy, hU, hb⟩))
    filter_upwards [hM, hJ, htoτ.eventually hθev, htoτ.eventually (hG2.eventually (by decide)),
      hsev, hUev, htoτ.eventually (hι.continuousAt.eventually_mem (hD.mem_nhds hm))]
      with τ hMτ hJτ hθd hGd hs hu hdom
    obtain ⟨hyτ, hUτ, hbτ⟩ := hu
    exact bandExpr_composite hf hf' (p := p) (p' := p) (δ := δ τ) (δ' := e + τ)
      (θ := fun z => θ (τ, z)) (ζ := ξ) (ζ' := fun z => G (τ, z))
      (DifferentiableAt.comp (g := θ) (f := fun z : ℝ × ℝ => (τ, z)) x hθd
        ((differentiableAt_const τ).prodMk differentiableAt_id)).hasFDerivAt hs hMτ hJτ
      (flatPath_sq_of_lead hf hdom.1 (hab.sq_lead _ (Punctured.openStrip_subset_puncturedStrip hyτ)
        ((p, δ τ), ξ (θ (τ, x))) ⟨hUτ, hbτ⟩))
      ((hξat hyτ).differentiableAt (by simp))
      (DifferentiableAt.comp (g := G) (f := fun z : ℝ × ℝ => (τ, z)) x
        (hGd.differentiableAt (by decide))
        ((differentiableAt_const τ).prodMk differentiableAt_id)) hdom EventuallyEq.rfl
  refine (hlhs.unique (hrhs.congr_of_eventuallyEq hev)).trans ?_
  simp [y₀, bandSpeed, hδ0]

end FloerTheory.RectangleSigns

end
