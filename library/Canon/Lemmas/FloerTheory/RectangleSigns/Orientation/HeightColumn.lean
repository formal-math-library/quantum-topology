/-
The height column between a reading and the reading moved to the height of its rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.BandShift
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ColumnReading

/-!
# The height column of a moved reading

The reading of a rectangle of height `h + δ` in a chart family at `h` and its move to the height
`h + δ` have height columns that agree up to a value of the linearisation at a fixed height: the
velocity of the displacement between the two bands, which vanishes in all ends and so is a
section.  So the derivatives in the height and the section correspond with the factor one.

## Main results

* `FloerTheory.RectangleSigns.exists_section_bandShift`: the velocity is a section.
* `FloerTheory.RectangleSigns.fderiv_bandExpr_moved`: the columns at a point.
* `FloerTheory.RectangleSigns.heightLinearization_bandShift`: the columns of stored jets.
* `FloerTheory.RectangleSigns.exists_heightColumn`: **the correspondence**.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open Punctured (IsPuncturedCoeff scaledZero scaleJet scale)
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- Deep in the coordinate at a puncture its inverse has the modulus of the height. -/
theorem cornerSize_holoMap_cornerInv (c : ℝ) {y : ℝ × ℝ} (hy : y.2 < 0) :
    cornerSize c (Complex.equivRealProdCLM.symm (holoMap (cornerInv c) y)) =
      Real.exp (2 * π * y.2) := by
  set w := Complex.equivRealProdCLM.symm y with hw
  have him : w.im = y.2 := by simp [hw, Complex.equivRealProdCLM_symm_apply]
  have hn : ‖Complex.exp (-(π * Complex.I * w))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp [him]
    nlinarith [Real.pi_pos]
  rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, ← hw, cornerSize,
    cornerExp_cornerInv fun e => by simp [e] at hn,
    sub_sub_cancel_left, Complex.normSq_neg, Complex.normSq_eq_norm_sq, Complex.norm_exp, sq,
    ← Real.exp_add]
  simp [him]
  ring

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td : Set X} {h δ : ℝ} {x₁ x₂ x₃ x₄ : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}

/-- **The velocity is a section.** -/
theorem exists_section_bandShift (hc : IsRectangleChart Ta Tb Tc Td h x₁ x₂ x₃ x₄ Φ Ψ V W ρ R)
    {hh : 1 / 5 ≤ h} (hδ : |δ| < bandRadius h) (hH : 1 / 5 ≤ h + δ) {ξ : RectangleW d hh}
    (hbs : IsBandSection h Φ ρ δ (Punctured.rep ξ) u)
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep ξ) (rectangleStrip h)) :
    ∃ ζ₀ : RectangleW d hh,
      EqOn (Punctured.rep ζ₀) (readVelocity Φ Ψ (Punctured.rep ξ) (bandShift h δ))
          (Punctured.puncturedStrip ({0, h} : Finset ℝ)) ∧
        ContDiffOn ℝ 1 (Punctured.rep ζ₀) (Punctured.puncturedStrip ({0, h} : Finset ℝ)) := by
  have h0 : 0 < h := hc.height_pos
  set C := ({0, h} : Finset ℝ)
  set f := readVelocity Φ Ψ (Punctured.rep ξ) (bandShift h δ) with hf
  have hsm' : ContDiffOn ℝ ∞ (Punctured.rep ξ) (Punctured.puncturedStrip C) :=
    rectangleStrip_eq h ▸ hsm
  have hzero : ∀ x, bandShift h δ x = 0 → f x = 0 := fun x hx => by
    rw [hf, readVelocity, hx, map_zero]
  have hfc : ContDiffOn ℝ 1 f (Punctured.puncturedStrip C) :=
    contDiffOn_readVelocity hc.isChartFamily hsm' (contDiff_bandShift h0 hδ).contDiffOn
      fun p hp => (sectionPoint_mem hc hbs (rectangleStrip_eq h ▸ hp)).1
  set ε : ℝ := (1 / 20) ^ 2 with hε
  have hcorner : ∀ c ∈ C, ∀ y : ℝ × ℝ, Real.exp (2 * π * y.2) < ε →
      f (holoMap (cornerInv c) y) = 0 := fun c hc' y hy => hzero _ (by
    have hy0 : y.2 < 0 := by
      have h1 : Real.exp (2 * π * y.2) < 1 := hy.trans (by norm_num [hε])
      nlinarith [Real.exp_lt_one_iff.1 h1, Real.pi_pos]
    have hs := abs_sub_le_of_cornerSize (c := c) (x := holoMap (cornerInv c) y)
      ((cornerSize_holoMap_cornerInv c hy0).trans_lt hy)
    refine bandShift_eq_zero hh hH ?_
    rcases Finset.mem_insert.1 hc' with rfl | hc'
    · exact Or.inl (by linarith [(abs_le.1 hs).2])
    · obtain rfl := Finset.mem_singleton.1 hc'
      exact Or.inr (Or.inl hs))
  set N : ℝ := 3 * h + 3 * (h + δ) + 1 with hN
  have hfar : ∀ x : ℝ × ℝ, N - 1 < |x.2| → f x = 0 := fun x hx => hzero x (by
    refine bandShift_eq_zero hh hH ?_
    rcases lt_abs.1 hx with h' | h'
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl (by linarith))
  set R₀ : ℝ := max N (-Real.log ε / (2 * π) + 1) with hR₀
  obtain ⟨K, hK, hdec⟩ := Punctured.exists_hasPuncturedDecay_of_ends (isSpaced_pair hh)
    (δ := 1) (R₀ := R₀) (K₀ := 0) (f := f) hfc
    (fun x hx he => readVelocity_mem_realSubspace hc hbs hsm'
      (fun r hr => Punctured.rep_mem_edge ξ hr) hx he (bandShift_fst h δ x)) one_pos
    (fun x _ hx => by
      have hxN : N - 1 < |x.2| := by linarith [le_max_left N (-Real.log ε / (2 * π) + 1)]
      have he : f =ᶠ[𝓝[strip] x] fun _ => 0 := eventually_nhdsWithin_of_eventually_nhds
        (((continuous_abs.comp continuous_snd).continuousAt.eventually_mem
          (isOpen_Ioi.mem_nhds (show (abs ∘ Prod.snd) x ∈ Ioi (N - 1) from hxN))).mono fun z hz =>
            hfar z hz)
      simp [hfar x hxN, he.fderivWithin_eq (hfar x hxN)])
    (fun c hc' y _ hy => by
      have hlt : Real.exp (2 * π * y.2) < ε := by
        rw [← Real.exp_log (show 0 < ε by norm_num [hε]), Real.exp_lt_exp]
        have h2 := le_max_right N (-Real.log ε / (2 * π) + 1)
        have h3 : y.2 * (2 * π) < Real.log ε := by
          rw [← lt_div_iff₀ (by positivity), ← neg_lt_neg_iff, ← neg_div]
          linarith
        linarith
      have he : (fun w => f (holoMap (cornerInv c) w)) =ᶠ[𝓝[strip] y] fun _ => 0 :=
        eventually_nhdsWithin_of_eventually_nhds ((((continuous_const.mul continuous_snd).rexp :
          Continuous fun w : ℝ × ℝ => Real.exp (2 * π * w.2)).continuousAt.eventually_mem
            (isOpen_Iio.mem_nhds hlt)).mono fun z hz => hcorner c hc' z hz)
      simp [hcorner c hc' y hlt, he.fderivWithin_eq (hcorner c hc' y hlt)])
  obtain ⟨ζ₀, hζ₀⟩ := Punctured.exists_section_of_decay (hC := isSpaced_pair hh) (p := 4)
    (by norm_num) hK one_pos hdec
  exact ⟨ζ₀, hζ₀, hfc.congr fun x hx => hζ₀ hx⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {U U' : Set (P × ℝ)}
  {C C' : Finset ℝ} {R' : ℝ}
  {J : P → ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W' : Set ((ℝ × ℝ) × X)}
  {ξ ξ' : ℝ × ℝ → Fin d → ℂ} {x : ℝ × ℝ}

/-- **The columns of a section and of the moved one at a point.** -/
theorem fderiv_bandExpr_moved (hh : 1 / 5 ≤ h) (hδ : |δ| < bandRadius h)
    (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily (moveChart (bandBack h δ) Φ) (moveChart (bandBack h δ) Ψ) V' W')
    (hab : IsPuncturedCoeff C U ρ R (rectangleLead h Φ J) (rectangleZero h Φ J))
    (hab' : IsPuncturedCoeff C' U' ρ R' (rectangleLead (h + δ) (moveChart (bandBack h δ) Φ) J)
      (rectangleZero (h + δ) (moveChart (bandBack h δ) Φ) J))
    (hU : (p, δ) ∈ U) (hU' : (p, (0 : ℝ)) ∈ U')
    (hξ' : ContDiffOn ℝ ∞ ξ' openStrip) (hb : ∀ y ∈ openStrip, ξ y ∈ ball (0 : Fin d → ℂ) ρ)
    (hb' : ∀ y ∈ openStrip, ξ' y ∈ ball (0 : Fin d → ℂ) ρ)
    (hV : ∀ y ∈ openStrip, (y, ξ y) ∈ V) (hV' : ∀ y ∈ openStrip, (y, ξ' y) ∈ V')
    (hrep : ∀ y, ξ' (bandPoint h δ y) = ξ y)
    (h0 : ∀ y ∈ openStrip, bandExpr (deriv (rectangleBandWeight (h + δ)))
      (rectangleLead (h + δ) (moveChart (bandBack h δ) Φ) J)
      (rectangleZero (h + δ) (moveChart (bandBack h δ) Φ) J) y ((p, 0), classicalJet ξ' y) = 0)
    (hx : x ∈ openStrip) :
    fderiv ℝ (bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ J)
        (rectangleZero h Φ J) x) ((p, δ), classicalJet ξ x)
        ((0, 1), classicalJet (readVelocity Φ Ψ ξ (bandShift h δ)) x) =
      bandSpeed h δ x.2 • fderiv ℝ (bandExpr (deriv (rectangleBandWeight (h + δ)))
        (rectangleLead (h + δ) (moveChart (bandBack h δ) Φ) J)
        (rectangleZero (h + δ) (moveChart (bandBack h δ) Φ) J) (bandPoint h δ x))
        ((p, 0), classicalJet ξ' (bandPoint h δ x)) ((0, 1), 0) := by
  obtain ⟨θ, hθ, hz, hM, hJ⟩ := exists_bandShiftPath hh hδ x
  have hback := bandBack_bandPoint hh hδ
  have key := fderiv_bandExpr_path (e := δ) (h := h + δ) (h' := h) (J := J) (J' := J) hf' hf
    hab' hab hU' hU hξ' hb' hb hV' hV (T := bandPoint h δ)
    (fun y hy => ⟨hy.1, mem_univ _⟩) (fun y _ => (hasFDerivAt_bandPoint h δ y).differentiableAt)
    (fun y _ => by rw [moveChart, hback, hrep]) h0 hx (μ := bandShift h δ) (c := fun _ => 1)
    hθ hz (hasDerivAt_id 0) rfl continuousAt_const (by simpa only [id_eq] using hM)
    (hJ.mono fun τ hτ => congrArg (J p) hτ.symm)
  have hm : ((x, bandPoint h δ x), ξ' (bandPoint h δ x)) ∈
      turnDomain (moveChart (bandBack h δ) Φ) V' W := by
    refine ⟨hV' _ ⟨hx.1, mem_univ _⟩, ?_⟩
    show (x, moveChart (bandBack h δ) Φ (bandPoint h δ x, ξ' (bandPoint h δ x))) ∈ W
    rw [moveChart, hback, hrep]
    exact (hf.left_inv _ (hV x hx)).1
  have hid : turnField (moveChart (bandBack h δ) Φ) Ψ
      ((x, bandPoint h δ x), ξ' (bandPoint h δ x)) = ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
    refine (hasFDerivAt_pairChange hf' hf hm).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)
    filter_upwards [(hf.isOpen_source.preimage
      (Continuous.prodMk continuous_const continuous_id)).mem_nhds (x := ξ' (bandPoint h δ x))
        (by simpa [hrep] using hV x hx)] with w hw
    show Ψ (x, Φ (movePoint (bandBack h δ) (bandPoint h δ x), w)) = w
    rw [hback]
    exact (hf.left_inv _ hw).2
  have hΔ : (fun z => fderiv ℝ (fun z' => turnTransition Φ Ψ ((z, z'), ξ z')) z
      (bandShift h δ z)) =ᶠ[𝓝 x] readVelocity Φ Ψ ξ (bandShift h δ) := by
    filter_upwards [isOpen_openStrip.eventually_mem hx] with z hzs
    rw [readVelocity, fderivWithin_of_mem_nhds (show strip ∈ 𝓝 z from
      mem_of_superset (isOpen_openStrip.mem_nhds hzs)
      fun r hr => (⟨Ioo_subset_Icc_self hr.1, mem_univ _⟩ : r ∈ strip))]
    rfl
  rw [classicalJet, classicalJet, hΔ.eq_of_nhds, hΔ.fderiv_eq] at key
  refine key.trans ?_
  rw [hid]
  simp [conjAction_apply]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c e : Fin d → Circle → S} {K : RectangleFields S d}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {Φ₀ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ₀ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
  {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)}
  {ρ₀ R₀ : ℝ} {x y z v x' y' z' v' : SymmetricProductSpace S d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- The derivative at the velocity in the height is the moved column. -/
theorem heightLinearization_bandShift {hh : 1 / 5 ≤ h} (hδ : |δ| < bandRadius h)
    (hH : 1 / 5 ≤ h + δ) {U₀ U₁ : Set (EuclideanSpace ℝ (Fin 0) × ℝ)} {R₁ R₂ : ℝ}
    {V₁ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)}
    (hf : GLUA.IsChartFamily Φ₀ Ψ₀ V₀ W₀)
    (hf' : GLUA.IsChartFamily (moveChart (bandBack h δ) Φ₀) (moveChart (bandBack h δ) Ψ₀) V₁ W₁)
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ) U₀ ρ₀ R₁
      (rectangleLead h Φ₀ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (rectangleZero h Φ₀ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hab' : IsPuncturedCoeff ({0, h + δ} : Finset ℝ) U₁ ρ₀ R₂
      (rectangleLead (h + δ) (moveChart (bandBack h δ) Φ₀) fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (rectangleZero (h + δ) (moveChart (bandBack h δ) Φ₀) fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hU : (0, δ) ∈ U₀) (hU' : (0, 0) ∈ U₁) {η ζ₀ : RectangleW d hh} {η' : RectangleW d hH}
    {r : ℝ} (hr : r < ρ₀) (hle : ∀ p, ‖Punctured.rep η p‖ ≤ r)
    (hle' : ∀ p, ‖Punctured.rep η' p‖ ≤ r)
    (hsmo : ContDiffOn ℝ ∞ (Punctured.rep η) openStrip)
    (hsmo' : ContDiffOn ℝ ∞ (Punctured.rep η') openStrip)
    (hV : ∀ p ∈ openStrip, (p, Punctured.rep η p) ∈ V₀)
    (hV' : ∀ p ∈ openStrip, (p, Punctured.rep η' p) ∈ V₁)
    (hrep : ∀ p, Punctured.rep η' (bandPoint h δ p) = Punctured.rep η p)
    (heq0 : rectangleEquation (h + δ) (moveChart (bandBack h δ) Φ₀)
      (fun _ : EuclideanSpace ℝ (Fin 0) => K) ((0, 0), η') = 0)
    (hζ₀ : EqOn (Punctured.rep ζ₀) (readVelocity Φ₀ Ψ₀ (Punctured.rep η) (bandShift h δ))
      (Punctured.puncturedStrip ({0, h} : Finset ℝ)))
    (hζ₀c : ContDiffOn ℝ 1 (Punctured.rep ζ₀) (Punctured.puncturedStrip ({0, h} : Finset ℝ))) :
    heightLinearization K hh Φ₀ δ η (1, ζ₀) = moveFields (isHeightMove_band hh hδ) hh hH
      (heightLinearization K hH (moveChart (bandBack h δ) Φ₀) 0 η' (1, 0)) := by
  have h0h : 0 < h := by linarith
  set hg := isHeightMove_band hh hδ
  have hball : ∀ p, Punctured.rep η p ∈ ball (0 : Fin d → ℂ) ρ₀ := fun p =>
    mem_ball_zero_iff.2 ((hle p).trans_lt hr)
  have hball' : ∀ p, Punctured.rep η' p ∈ ball (0 : Fin d → ℂ) ρ₀ := fun p =>
    mem_ball_zero_iff.2 ((hle' p).trans_lt hr)
  obtain ⟨-, hder⟩ := fderiv_rectangleEquation_ae (hC := isSpaced_pair hh) (p := 4)
    (by norm_num) (by norm_num) h0h hab hU (ξ := η) ⟨r, hr, hle⟩
  obtain ⟨-, hder'⟩ := fderiv_rectangleEquation_ae (hC := isSpaced_pair hH) (p := 4)
    (by norm_num) (by norm_num) (by linarith : 0 < h + δ) hab' hU' (ξ := η') ⟨r, hr, hle'⟩
  set col := heightLinearization K hH (moveChart (bandBack h δ) Φ₀) 0 η' (1, 0)
  have hcol : ⇑col =ᵐ[puncturedMeasure ({0, h + δ} : Finset ℝ)] _ := hder' (0, 1) 0
  refine Lp.ext ?_
  rw [coe_moveFields]
  filter_upwards [hder (0, 1) ζ₀, coeFn_moveTarget hg hh hH col, ae_movePoint hg hh hH hcol,
    Punctured.jet_ae_eq_fderiv η (hsmo.of_le (by simp)),
    ae_movePoint hg hh hH (Punctured.jet_ae_eq_fderiv η' (hsmo'.of_le (by simp))),
    Punctured.jet_ae_eq_fderiv ζ₀ (hζ₀c.mono Punctured.openStrip_subset_puncturedStrip),
    ae_movePoint hg hh hH
      (Lp.coeFn_zero (TR.Jet d) 4 (puncturedMeasure ({0, h + δ} : Finset ℝ))),
    Punctured.ae_mem_interior ({0, h} : Finset ℝ)] with p h₁ h₂ h₃ h₄ h₅ h₆ h₇ hp
  have hpo : p ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hp
  rw [movePoint_band] at h₂ h₃ h₅ h₇
  have hps : p ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ) :=
    Punctured.openStrip_subset_puncturedStrip hpo
  have hys : bandPoint h δ p ∈ Punctured.puncturedStrip ({0, h + δ} : Finset ℝ) :=
    Punctured.openStrip_subset_puncturedStrip ⟨hpo.1, mem_univ _⟩
  have key := fderiv_bandExpr_moved (J := fun _ : EuclideanSpace ℝ (Fin 0) => K) hh hδ
    hf hf' hab hab' hU hU' hsmo' (fun p _ => hball p) (fun p _ => hball' p) hV hV' hrep
    (fun p hp => bandExpr_eq_zero_of_ae hab' hU' hsmo' (fun p _ => hball' p)
      (ae_bandExpr_classical hab' hU' ⟨r, hr, hle'⟩ hsmo' heq0) hp) hpo
  have e := (hζ₀.mono Punctured.openStrip_subset_puncturedStrip).eventuallyEq_of_mem
    (isOpen_openStrip.mem_nhds hpo)
  rw [classicalJet, classicalJet, ← e.eq_of_nhds, ← e.fderiv_eq] at key
  have hj : (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) p =
    scaleJet (scale ({0, h} : Finset ℝ) p) (classicalJet (Punctured.rep η) p) := h₄
  have hj' : (η' : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h + δ} : Finset ℝ)))
      (bandPoint h δ p) = scaleJet (scale ({0, h + δ} : Finset ℝ) (bandPoint h δ p))
        (classicalJet (Punctured.rep η') (bandPoint h δ p)) := h₅
  have hjw : (ζ₀ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) p =
    scaleJet (scale ({0, h} : Finset ℝ) p) (classicalJet (Punctured.rep ζ₀) p) := h₆
  refine Eq.trans (show _ = _ from h₁) (Eq.trans ?_ h₂.symm)
  have e₁ := fderiv_bandExpr_scaleJet (w := deriv (rectangleBandWeight h)) hab hps hU (hball p)
    ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) (classicalJet (Punctured.rep ζ₀) p)
    (j := classicalJet (Punctured.rep η) p)
  have e₂ := fderiv_bandExpr_scaleJet (w := deriv (rectangleBandWeight (h + δ))) hab' hys hU'
    (hball' _) ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ)) (0 : TR.Jet d)
    (j := classicalJet (Punctured.rep η') (bandPoint h δ p))
  rw [h₃, show ((0 : RectangleW d hH) : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h + δ} : Finset ℝ)))
      (bandPoint h δ p) = scaleJet (scale ({0, h + δ} : Finset ℝ) (bandPoint h δ p)) 0 from
    h₇.trans (map_zero _).symm, hj, hj', hjw, e₁, e₂, classicalJet, classicalJet, key, smul_smul,
    smul_smul, moveRatio, movePoint_band, deriv_band]
  refine congrArg (· • _) ?_
  linear_combination (-(scale ({0, h} : Finset ℝ) p * bandSpeed h δ p.2)) *
    (Punctured.scale_spec ({0, h + δ} : Finset ℝ) (bandPoint h δ p)).2.2

/-- **The correspondence.**  The derivatives in the height and the section at a reading and at the
reading moved to the height of its rectangle correspond with factor one. -/
theorem exists_heightColumn (hS : IsRectangleSpace a b c e K x y z v M) {hh : 1 / 5 ≤ h}
    (hc : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x' y' z' v' Φ₀ Ψ₀ V₀ W₀ ρ₀ R₀)
    (hδ : |δ| < bandRadius h) (hH : 1 / 5 ≤ h + δ) {η : RectangleW d hh}
    (hbs : IsBandSection h Φ₀ ρ₀ δ (Punctured.rep η) u₀)
    (hsm : ContDiffOn ℝ ∞ (Punctured.rep η) (rectangleStrip h))
    (hr' : IsRectangleReading a b c e K q hH (moveChart (bandBack h δ) Φ₀)
      (moveChart (bandBack h δ) Ψ₀) 0
      ((moveSections (isHeightMove_band hh hδ) hh hH).symm η)) :
    ∃ w : RectangleW d hH, ∀ (t : ℝ) (ζ : RectangleW d hh),
      (moveFields (isHeightMove_band hh hδ) hh hH).symm (heightLinearization K hh Φ₀ δ η (t, ζ)) =
        heightLinearization K hH (moveChart (bandBack h δ) Φ₀) 0
          ((moveSections (isHeightMove_band hh hδ) hh hH).symm η)
          (t, (moveSections (isHeightMove_band hh hδ) hh hH).symm ζ + t • w) := by
  set g := fun t => t + δ * rectangleBandWeight h t
  set hg : IsHeightMove h (h + δ) g := isHeightMove_band hh hδ
  set η' := (moveSections hg hh hH).symm η with hη'
  have h0h : 0 < h := hc.height_pos
  have h0H : 0 < h + δ := by linarith
  obtain ⟨r, hr, hle⟩ := hbs.exists_norm_le
  have hrep : Punctured.rep η' = fun p => Punctured.rep η (movePoint (bandBack h δ) p) :=
    rep_moveSections_symm η
  have hle' : ∀ p, ‖Punctured.rep η' p‖ ≤ r := fun p => by rw [hrep]; exact hle _
  obtain ⟨R', hc'⟩ := (isHeightMove_bandBack hh hδ).exists_isRectangleChart h0H hc
  obtain ⟨_, hab⟩ := hS.coeff _ _ _ _ _ hh Φ₀ Ψ₀ V₀ W₀ ρ₀ R₀ hc
  obtain ⟨_, hab'⟩ := hS.coeff _ _ _ _ _ hH _ _ _ _ ρ₀ R' hc'
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, heq0⟩ := hr'
  have hU : ((0, δ) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h) :=
    ⟨mem_univ _, abs_lt.1 hδ⟩
  have hU' : ((0, 0) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius (h + δ)) (bandRadius (h + δ)) :=
    have hb := bandRadius_pos h0H
    ⟨mem_univ _, neg_neg_iff_pos.2 hb, hb⟩
  have hsub : ∀ {k : ℝ}, openStrip ⊆ rectangleStrip k := fun {k} p hp => by
    rw [rectangleStrip_eq]
    exact Punctured.openStrip_subset_puncturedStrip hp
  have hsmo : ContDiffOn ℝ ∞ (Punctured.rep η) openStrip := hsm.mono hsub
  have hsmo' : ContDiffOn ℝ ∞ (Punctured.rep η') openStrip := by
    rw [hrep]
    exact hsmo.comp (isHeightMove_bandBack hh hδ).contDiff_movePoint.contDiffOn
      fun p hp => ⟨hp.1, mem_univ _⟩
  have hball' : ∀ p, Punctured.rep η' p ∈ ball (0 : Fin d → ℂ) ρ₀ := fun p =>
    mem_ball_zero_iff.2 ((hle' p).trans_lt hr)
  have hrep' : ∀ p, Punctured.rep η' (bandPoint h δ p) = Punctured.rep η p := fun p => by
    rw [hrep]
    exact congrArg (Punctured.rep η) (bandBack_bandPoint hh hδ p)
  obtain ⟨ζ₀, hζ₀, hζ₀c⟩ := exists_section_bandShift hc hδ hH hbs hsm
  have hD := heightLinearization_bandShift hδ hH hc.isChartFamily hc'.isChartFamily hab hab' hU
    hU' hr hle hle' hsmo hsmo' (fun p hp => (sectionPoint_mem hc hbs (hsub hp)).1)
    (fun p hp => hc'.subset_source ⟨hsub hp, hball' p⟩) hrep' heq0 hζ₀ hζ₀c
  have hconj := sliceLinearization_eq_moveOperator (J := K) hδ hH hc.isOpen_source hc.contMDiffOn
    hc.subset_source hab hab' hU hU' (ξ := η) ⟨r, hr, hle⟩
  have hslice : ∀ ζ, (moveFields hg hh hH).symm (sliceLinearization K hh Φ₀ δ η ζ) =
      sliceLinearization K hH (moveChart (bandBack h δ) Φ₀) 0 η'
        ((moveSections hg hh hH).symm ζ) := fun ζ => by
    rw [hconj, moveOperator_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hcol : (moveFields hg hh hH).symm (heightLinearization K hh Φ₀ δ η (1, 0)) =
      heightLinearization K hH (moveChart (bandBack h δ) Φ₀) 0 η'
        (1, -(moveSections hg hh hH).symm ζ₀) := by
    have h₁ : heightLinearization K hh Φ₀ δ η (1, 0) =
        heightLinearization K hh Φ₀ δ η (1, ζ₀) - sliceLinearization K hh Φ₀ δ η ζ₀ := by
      simp [sliceLinearization, ← map_sub]
    rw [h₁, map_sub, hD, ContinuousLinearEquiv.symm_apply_apply, hslice]
    simp [sliceLinearization, ← map_sub]
  refine ⟨-(moveSections hg hh hH).symm ζ₀, fun t ζ => ?_⟩
  simpa using correspondence_of_column
    (Q := (moveFields (d := d) hg hh hH).symm.toContinuousLinearMap)
    (P := (moveSections (d := d) hg hh hH).symm.toContinuousLinearMap) hcol hslice t ζ

end FloerTheory.RectangleSigns

end
