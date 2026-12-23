/-
The representative of a section in a chart family for a settled family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.RigidNear
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.PieceScaling
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotationChange
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationFamily

/-!
# Representatives for settled families

Deep in an end a settled family is a path read at an abscissa with a limit.  The structure then
enters the potential of a section in a chart family only through terms that die out and through a
factor tending to one, so the representative of a decaying section has the ends of one for a
static family and lies over the class of its triangle.

## Main results

* `FloerTheory.RectangleSigns.hasEnd_of_abscissa`: ends where the path is read at an abscissa.
* `FloerTheory.RectangleSigns.hasEnd_triangleRep_abscissa`: the ends of the strip.
* `FloerTheory.RectangleSigns.hasEnd_cornerRep_triangleRep_abscissa`: the middle corner.
* `FloerTheory.RectangleSigns.IsSettledTriangleFamily.isOverTriangle_of_section`: the class.
* `FloerTheory.RectangleSigns.IsSettledTriangleFamily.isFraming_noBorder`: rigid sections are framed
  by the empty border.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory ContinuousLinearMap SingularInstanton
open HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerDerivative cornerRep scaleBy
  frameStructure IsOverTriangle IsTriangleLinearization triangleOperator triangleSections
  triangleTargets triangleForms)

noncomputable section

namespace FloerTheory.RectangleSigns

section Ends

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {γ : ℝ → ℝ × ℝ} {z : X}

/-- **The end with an abscissa.**  The end of `hasEnd_of_static` for a path read at an abscissa
with a limit in `[0, 1]`. -/
theorem hasEnd_of_abscissa (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hinv : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible) (hγ : ContDiff ℝ ∞ γ)
    (hγV : ∀ s ∈ Icc (0 : ℝ) 1, (γ s, (0 : Fin d → ℂ)) ∈ V)
    (hz : ∀ s ∈ Icc (0 : ℝ) 1, Φ (γ s, 0) = z) {σ : ℤˣ} {S : ℝ × ℝ → ℝ}
    {F : ℝ × ℝ → Fin d → ℂ} (hS : EndLimit S id σ) (hF : EndLimit F (fun _ => 0) σ)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {a : ℝ × ℝ → ℝ} {α : ℝ → ℝ} (ha : EndLimit a α σ) {r : StripRep d X}
    {v₀ : ℝ × ℝ → Fin d → ℂ} {η ν : ℝ × ℝ → ℂ} {η₀ : ℝ → ℂ}
    (hv₀ : EndLimit v₀ (fun _ => 0) σ) (hη : EndLimit η η₀ σ)
    (hν : EndLimit ν (fun _ => 1) σ) {T : ℝ}
    (haI : ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 → a q ∈ Icc (0 : ℝ) 1)
    (hr : ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 →
      r.map q = Φ (γ (S q), F q) ∧ r.frame q = GLUB.fibreDeriv Φ (γ (S q), F q) ∧
      r.potential q =
        (Punctured.cornerFactor (GLUB.chartA Φ (fun _ => J (a q)) (γ (S q), F q)) (η q)).comp
          ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (v₀ q)).comp
            (fderiv ℝ (fun w => GLUB.chartA Φ (fun _ => J (a q)) (γ (S q), w)) (F q))) +
        (Punctured.cornerFactor (GLUB.chartA Φ (fun _ => J (a q)) (γ (S q), F q)) (ν q)).comp
          (fderiv ℝ (fun w => (GLUB.fibreDeriv Φ (γ (S q), w)).inverse
            (GLUB.baseDeriv Φ (γ (S q), w) (deriv γ (S q)))) (F q))) :
    r.HasEnd z σ := by
  set b : ℝ × (Fin d → ℂ) → Fin d → ℂ := fun a => (GLUB.fibreDeriv Φ (γ a.1, a.2)).inverse
    (GLUB.baseDeriv Φ (γ a.1, a.2) (deriv γ a.1))
  set dB : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun q => fderiv ℝ (fun w => b (S q, w)) (F q)
  obtain ⟨l, l', hll, hl, hR, hm, hf, hp⟩ : StripRep.HasEnd
      (r.map, r.frame, r.coframe, dB) z σ := hasEnd_of_static hV hΦ hinv hγ hγV hz hS hF hJ
    (v₀ := fun _ => 0) (η := fun _ => 1) (ν := fun _ => 1) (η₀ := fun _ => 1)
    (EndLimit.const 0 σ) (EndLimit.const 1 σ) (EndLimit.const 1 σ) (T := T) fun q hq hT => by
      refine ⟨(hr q hq hT).1, (hr q hq hT).2.1, ContinuousLinearMap.ext fun w => ?_⟩
      simp [dB, b, StripRep.potential, Punctured.cornerFactor_apply]
  obtain ⟨O, G, L, hO, h0, -, -, hb, hOm, -⟩ := exists_curveChart hV hΦ hinv hγ hγV hz
  have hA := contDiffOn_chartA_curve hV hΦ hinv hγ (fun p hp => (hOm p hp).1) hJ
  set D : Set (ℝ × (ℝ × (Fin d → ℂ))) := Icc (0 : ℝ) 1 ×ˢ O
  have hdA : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × (Fin d → ℂ)) =>
      fderiv ℝ (fun w => GLUB.chartA Φ (fun _ => J p.1) (γ p.2.1, w)) p.2.2) D := by
    have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc zero_lt_one).prod hO.uniqueDiffOn
    refine ((hA.fderivWithin hD le_rfl).clm_comp (contDiffOn_const
      (c := (ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin d → ℂ))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℂ))))).congr fun p hp => ?_
    have hi : HasFDerivWithinAt (fun w : Fin d → ℂ => (p.1, (p.2.1, w)))
        ((ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin d → ℂ))).comp
          (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℂ)))
        ((fun w : Fin d → ℂ => (p.2.1, w)) ⁻¹' O) p.2.2 :=
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 (p.2.1, p.2.2)).comp p.2.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.2.1 p.2.2)).hasFDerivWithinAt
    exact (((hA.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp p.2.2 hi
      fun w hw => (⟨hp.1, hw⟩ : (p.1, (p.2.1, w)) ∈ D)).hasFDerivAt
        ((hO.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp.2)).fderiv
  have hdB : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin d → ℂ) => fderiv ℝ (fun w => b (p.1, w)) p.2) O := by
    refine ((hb.fderiv_of_isOpen hO le_rfl).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Fin d → ℂ)))).congr fun p hp => ?_
    exact (((hb.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  have hSF := hS.prodMk hF
  have hβ : EndLimit dB (fun s => fderiv ℝ (fun w => b (s, w)) 0) σ :=
    endLimit_comp_within ha haI hSF hO (hdB.comp contDiffOn_snd fun p hp => hp.2) h0
  have hP := (endLimit_staticPotential hv₀ hη hν (endLimit_comp_within ha haI hSF hO hA h0)
    (endLimit_comp_within ha haI hSF hO hdA h0) hβ).congr (g := r.potential) (T₀ := T)
      fun q hq hT => (hr q hq hT).2.2
  refine ⟨l, l', hll, hl, hR, hm, hf, (hP.congr_limit fun s hs => ?_).convergesAtEnd⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨R₁, h₁⟩ := exists_norm_sub_le_of_convergesAtEnd hβ.convergesAtEnd (half_pos hε)
  obtain ⟨R₂, h₂⟩ := exists_norm_sub_le_of_convergesAtEnd hp (half_pos hε)
  have hq : ((s, ((σ : ℤ) : ℝ) * max R₁ R₂) : ℝ × ℝ) ∈ strip := ⟨hs, mem_univ _⟩
  have e : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * max R₁ R₂) = max R₁ R₂ := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have g₁ := h₁ _ hq (e.symm ▸ le_max_left R₁ R₂)
  have g₂ : ‖dB (s, ((σ : ℤ) : ℝ) * max R₁ R₂) - (l' s).comp (derivWithin l (Icc 0 1) s)‖ ≤ ε / 2 :=
    h₂ _ hq (e.symm ▸ le_max_right R₁ R₂)
  rw [← dist_eq_norm, dist_comm] at g₂
  rw [← dist_eq_norm] at g₁
  exact (dist_triangle _ (dB (s, ((σ : ℤ) : ℝ) * max R₁ R₂)) _).trans (by linarith)

variable {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ} {Tα Tβ Tγ : Set X}
  {x y v : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hsmall : ∀ p ∈ FloerAnalysis.triangleStrip, ‖f p‖ < ρ)
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
  {a : ℝ × ℝ → ℝ} {α : ℝ → ℝ}
include hc hsmall hJ

/-- **The ends of the strip.**  A representative of a decaying section has its end where the
family is a path read at an abscissa with a limit. -/
theorem hasEnd_triangleRep_abscissa {σ : ℤˣ} (ha : EndLimit a α σ)
    (hend : EndLimit f (fun _ => 0) σ) {T₀ : ℝ}
    (hK : ∀ q ∈ strip, T₀ ≤ ((σ : ℤ) : ℝ) * q.2 →
      a q ∈ Icc (0 : ℝ) 1 ∧ K (HeegaardFloer.stripPoint q) = J (a q))
    (hz : ∀ p ∈ FloerAnalysis.triangleStrip, R < ((σ : ℤ) : ℝ) * p.2 → Φ (p, 0) = z) :
    (triangleRep Φ K f).HasEnd z σ := by
  set τ : ℝ := ((σ : ℤ) : ℝ)
  have hR := hc.time_nonneg
  set γ : ℝ → ℝ × ℝ := fun s => (s, τ * (R + 1))
  have hγt : τ * (τ * (R + 1)) = R + 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [τ]
  have hmem : ∀ p ∈ strip, R < τ * p.2 → p ∈ FloerAnalysis.triangleStrip := fun p hp hlt =>
    ⟨hp, fun h0 => by rw [mem_singleton_iff.1 h0] at hlt; simp at hlt; linarith⟩
  have hγm : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ FloerAnalysis.triangleStrip := fun s hs =>
    hmem _ ⟨hs, mem_univ _⟩ (by show R < τ * (τ * (R + 1)); rw [hγt]; linarith)
  -- in the end the chart is the one along the segment
  have hstat : ∀ p ∈ strip, R + 1 / 2 ≤ τ * p.2 → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      Φ (p, w) = Φ (γ p.1, w) ∧ GLUB.fibreDeriv Φ (p, w) = GLUB.fibreDeriv Φ (γ p.1, w) :=
    fun p hp hle w hw => by
    have he : EndEquiv (R + 1 / 2) p (γ p.1) := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [τ] at hle
      · exact Or.inl ⟨by linarith, by simp [γ, τ]; linarith, rfl⟩
      · exact Or.inr (Or.inl ⟨by linarith, by simp [γ, τ]; linarith, rfl⟩)
    exact ⟨(hc.endEquiv_static (by linarith) (hmem p hp (by linarith)) (hγm _ hp.1) he hw).1,
      (hc.endEquiv_static (by linarith) (hmem p hp (by linarith)) (hγm _ hp.1) he hw).2.1⟩
  refine hasEnd_of_abscissa (γ := γ) (S := Prod.fst) (F := f) (T := max T₀ (R + 1))
    hc.isOpen_source hc.contMDiffOn hc.isInvertible (contDiff_id.prodMk contDiff_const)
    (fun s hs => hc.zero_mem (hγm s hs))
    (fun s hs => hz _ (hγm s hs) (by show R < τ * (τ * (R + 1)); rw [hγt]; linarith))
    (EndLimit.of_fst contDiffOn_id σ) hend hJ ha
    (v₀ := fun q => fderivWithin ℝ f strip q (0, 1)) (η := fun _ => 1) (ν := fun _ => 1)
    ((hend.fderivWithin_apply (0, 1)).congr_limit fun s _ => by simp) (EndLimit.const 1 σ)
    (EndLimit.const 1 σ) (fun q hq hT => (hK q hq ((le_max_left _ _).trans hT)).1)
    fun q hq hT => ?_
  obtain ⟨haq, hKq⟩ := hK q hq ((le_max_left _ _).trans hT)
  have hle : R + 1 ≤ τ * q.2 := (le_max_right _ _).trans hT
  have hqm := hmem q hq (by linarith)
  have hbase : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ∀ u : ℝ × ℝ, GLUB.baseDeriv Φ (q, w) u =
      ((1 : ℂ) * Complex.equivRealProdCLM.symm u).re •
        GLUB.baseDeriv Φ (γ q.1, w) (deriv γ q.1) := fun w hw u => by
    have hev : (fun p => Φ (p, w)) =ᶠ[𝓝[strip] q] fun p => Φ (γ p.1, w) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (continuous_const (y := R + 1 / 2)) (continuous_const.mul continuous_snd))
          |>.mem_nhds (show R + 1 / 2 < τ * q.2 by linarith))] with p hp hlt
      exact (hstat p hp hlt.le w hw).1
    have hd := fun p (hp : p ∈ FloerAnalysis.triangleStrip) =>
      mdifferentiableAt_of_contMDiffOn hc.isOpen_source hc.contMDiffOn
        (hc.subset_source (mk_mem_prod hp hw))
    rw [baseDeriv_eq_of_eventuallyEq (TR.uniqueDiffOn_strip q hq) hq differentiableAt_fst
      (γ := γ) (differentiableAt_id.prodMk (differentiableAt_const _)) (hd q hqm)
      (hd _ (hγm _ hq.1)) hev u, fderiv_fst]
    simp [Complex.equivRealProdCLM_symm_apply]
  obtain ⟨hm, hf, -, -, hpot⟩ := triangleRep_eq_of_static hc hsmall hJ hqm (hγm _ hq.1) haq hKq
    (hstat q hq (by linarith)) hbase
  refine ⟨hm, hf, hpot.trans (ContinuousLinearMap.ext fun h => ?_)⟩
  simp [Punctured.cornerFactor_apply]

omit hc hsmall hJ in
/-- The derivative of the change to the coordinates of the middle corner is `exp (π t)` times a
phase with a limit. -/
theorem exists_cornerPhase : ∃ η : ℝ × ℝ → ℂ, (∃ η₀, EndLimit η η₀ (-1)) ∧
    (∃ η₁, EndLimit (fun q => (η q)⁻¹) η₁ (-1)) ∧ ∀ q : ℝ × ℝ, q.2 < 0 →
      η q ≠ 0 ∧ cornerDerivative q = (Real.exp (Real.pi * q.2) : ℂ) * η q := by
  set u : ℝ × ℝ → ℂ := fun q => (FarFloer.ContactIndependence.halfPlanePoint q)⁻¹
  have hu : EndLimit u (fun _ => 0) (-1) := endLimit_inv_halfPlanePoint
  have hB : IsOpen ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := isOpen_univ.prod isOpen_ball
  have hne : ∀ z ∈ ball (0 : ℂ) 1, (1 - z ^ 2 : ℂ) ≠ 0 := fun z hz h => by
    rw [mem_ball_zero_iff] at hz
    have h1 : ‖z‖ ^ 2 = 1 := by
      rw [← norm_pow, show z ^ 2 = 1 from (sub_eq_zero.1 h).symm, norm_one]
    nlinarith [norm_nonneg z]
  have hexp : ∀ c : ℝ, ContDiff ℝ ∞ fun s : ℝ => Complex.exp (((c * s : ℝ) : ℂ) * Complex.I) :=
    fun c => ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp
  refine ⟨fun q => 2 * Complex.exp (((-Real.pi * q.1 : ℝ) : ℂ) * Complex.I) * (1 - u q ^ 2)⁻¹,
    ⟨_, ((EndLimit.of_fst (hexp (-Real.pi)).contDiffOn _).prodMk (hu.comp
      (Φ := fun a : ℝ × ℂ => (1 - a.2 ^ 2)⁻¹) hB ((contDiff_const.sub (contDiff_snd.pow 2))
        |>.contDiffOn.inv fun a ha => hne a.2 ha.2.2)
      fun _ _ => ⟨mem_univ _, mem_ball_self one_pos⟩)).comp_contDiff
        (Φ := fun w : ℂ × ℂ => 2 * w.1 * w.2) (by fun_prop)⟩,
    ⟨_, (((EndLimit.of_fst (hexp Real.pi).contDiffOn _).prodMk hu).comp_contDiff
      (Φ := fun w : ℂ × ℂ => w.1 * (1 - w.2 ^ 2) * 2⁻¹) (by fun_prop)).congr (T₀ := 0)
        fun q _ _ => ?_⟩, fun q hq => ?_⟩
  · simp only [mul_inv_rev, inv_inv, ← Complex.exp_neg, neg_mul, Complex.ofReal_neg, neg_neg]
    ring
  have hw0 : FarFloer.ContactIndependence.halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
  have hu1 := hne (u q) (inv_halfPlanePoint_mem_ball hq)
  refine ⟨by simp [hu1], ?_⟩
  have hk : cornerDerivative q = 2 * u q * (1 - u q ^ 2)⁻¹ := by
    have h2 : FarFloer.ContactIndependence.halfPlanePoint q ^ 2 - 1 ≠ 0 := by
      rw [show FarFloer.ContactIndependence.halfPlanePoint q ^ 2 - 1 =
        FarFloer.ContactIndependence.halfPlanePoint q ^ 2 * (1 - u q ^ 2) by simp [u]; field_simp]
      exact mul_ne_zero (pow_ne_zero 2 hw0) hu1
    rw [← div_eq_mul_inv, eq_div_iff hu1]
    simp only [cornerDerivative, u]
    field_simp
  simp only [hk, neg_mul]
  rw [mul_comm (2 : ℂ) (u q)]
  conv_lhs => arg 1; arg 1; rw [show u q = _ from inv_halfPlanePoint q]
  ring

/-- **The middle corner.**  Read in its coordinates the representative of a decaying section has
its end at the middle generator where the family is a path read at an abscissa with a limit. -/
theorem hasEnd_cornerRep_triangleRep_abscissa (ha : EndLimit a α (-1))
    (hf : ContDiffOn ℝ ∞ f FloerAnalysis.triangleStrip)
    (hend : EndLimit (f ∘ cornerPoint) (fun _ => 0) (-1)) {T₀ : ℝ}
    (hK : ∀ q ∈ strip, T₀ ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      a q ∈ Icc (0 : ℝ) 1 ∧ K (HeegaardFloer.stripPoint (cornerPoint q)) = J (a q)) :
    (cornerRep (triangleRep Φ K f) K).HasEnd y (-1) := by
  have hR := hc.time_nonneg
  have hM : -(R + 1) < 0 := by linarith
  set γ : ℝ → ℝ × ℝ := fun s => holoMap (cornerInv 0) (s, -(R + 1))
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ FloerAnalysis.triangleStrip ∧
      cornerCoord (γ s) = (s, -(R + 1)) := fun s hs =>
    ⟨(cornerInv_point (w := (s, -(R + 1))) hs hM).1, (cornerInv_point
      (w := (s, -(R + 1))) hs hM).2.1⟩
  have hγd : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun s =>
    ContDiffAt.comp (g := holoMap (cornerInv 0)) (f := fun a : ℝ => (a, -(R + 1))) s
      (FloerAnalysis.contDiffAt_cornerInv (w := (s, -(R + 1))) hM)
      (contDiffAt_id.prodMk contDiffAt_const)
  have hγV : ∀ s ∈ Icc (0 : ℝ) 1, (γ s, (0 : Fin d → ℂ)) ∈ V := fun s hs =>
    hc.zero_mem (hγ s hs).1
  have hγz : ∀ s ∈ Icc (0 : ℝ) 1, Φ (γ s, 0) = y := fun s hs =>
    hc.zero_corner _ (hγ s hs).1 (by rw [(hγ s hs).2]; show -(R + 1) < -R; linarith)
  obtain ⟨e, T₁, he, hcoord⟩ := exists_cornerCoord_corner
  obtain ⟨T₂, hsmallE⟩ := exists_forall_norm_le_of_endLimit he one_pos
  obtain ⟨η, ⟨η₀, hη⟩, ⟨η₁, hη'⟩, hk⟩ := exists_cornerPhase
  set S : ℝ × ℝ → ℝ := fun q => q.1 + (e q).1
  have hS : EndLimit S id (-1) := (((EndLimit.of_fst contDiffOn_id (-1)).prodMk he).comp_contDiff
    (Φ := fun w : ℝ × (ℝ × ℝ) => w.1 + w.2.1) (by fun_prop)).congr_limit fun s _ => by simp
  set ν : ℝ × ℝ → ℂ := fun q => (1 + (FarFloer.ContactIndependence.halfPlanePoint q)⁻¹)⁻¹
  have hν : EndLimit ν (fun _ => 1) (-1) := endLimit_one_add_inv_halfPlanePoint.2
  set g := f ∘ cornerPoint
  set bb : ℝ × ℝ → Fin d → ℂ := fun q => (GLUB.fibreDeriv Φ (γ (S q), g q)).inverse
    (GLUB.baseDeriv Φ (γ (S q), g q) (deriv γ (S q)))
  set v₀ : ℝ × ℝ → Fin d → ℂ := fun q => (η q)⁻¹.re • fderivWithin ℝ g strip q (0, 1) -
    (η q)⁻¹.im • fderivWithin ℝ g strip q (1, 0) - ((η q)⁻¹ * ν q).im • bb q
  have hv₀ : EndLimit v₀ (fun _ => 0) (-1) := by
    have hD : ∀ w : ℝ × ℝ, EndLimit (fun q => fderivWithin ℝ g strip q w) (fun _ => 0) (-1) :=
      fun w => (hend.fderivWithin_apply w).congr_limit fun s _ => by simp
    exact ((((hη'.prodMk hν).prodMk ((hD (0, 1)).prodMk (hD (1, 0)))).prodMk
      (endLimit_curveBase hc.isOpen_source hc.contMDiffOn hc.isInvertible hγd hγV hγz hS hend))
      |>.comp_contDiff (Φ := fun w : ((ℂ × ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) × (Fin d → ℂ) =>
        Complex.reCLM w.1.1.1 • w.1.2.1 - Complex.imCLM w.1.1.1 • w.1.2.2 -
          Complex.imCLM (w.1.1.1 * w.1.1.2) • w.2) (by fun_prop)).congr_limit fun s _ => by simp
  refine hasEnd_of_abscissa (γ := γ) (S := S) (F := g)
    (T := max (max T₀ (max T₁ T₂)) (R + 3)) hc.isOpen_source hc.contMDiffOn hc.isInvertible hγd
    hγV hγz hS hend hJ ha hv₀ hη hν
    (fun q hq hT => (hK q hq (((le_max_left _ _).trans (le_max_left _ _)).trans hT)).1)
    fun q hq hT => ?_
  obtain ⟨haq, hKq⟩ := hK q hq (((le_max_left _ _).trans (le_max_left _ _)).trans hT)
  have hsm := hsmallE q hq
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT)
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    max_le_iff] at hT
  have hq0 : q.2 < 0 := by linarith
  obtain ⟨hp, hcc⟩ := hcoord q hq hT.1.2.1
  set p := cornerPoint q
  have hS1 : (cornerCoord p).1 = S q := by simp [hcc, S]
  have hSm : S q ∈ Icc (0 : ℝ) 1 := hS1 ▸ cornerCoord_fst_mem hp
  have hlow : (cornerCoord p).2 < -(R + 3 / 4) := by
    have he2 : |(e q).2| ≤ 1 := (Real.norm_eq_abs _ ▸ norm_snd_le (e q)).trans hsm
    have hlog : Real.log 2 / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]
      linarith [Real.log_two_lt_d9, Real.pi_gt_three]
    rw [hcc]
    simp only [Prod.snd_add]
    linarith [(abs_le.1 he2).2]
  have hstat : ∀ p' ∈ FloerAnalysis.triangleStrip, (cornerCoord p').2 ≤ -(R + 1 / 2) →
      ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p', w) = Φ (γ (cornerCoord p').1, w) ∧
        GLUB.fibreDeriv Φ (p', w) = GLUB.fibreDeriv Φ (γ (cornerCoord p').1, w) :=
    fun p' hp' hle w hw => by
    obtain ⟨hm, hcm⟩ := hγ _ (cornerCoord_fst_mem hp')
    have he : EndEquiv (R + 1 / 2) p' (γ (cornerCoord p').1) :=
      Or.inr (Or.inr ⟨hle, by rw [hcm]; show -(R + 1) ≤ _; linarith, by rw [hcm]⟩)
    exact ⟨(hc.endEquiv_static (by linarith) hp' hm he hw).1,
      (hc.endEquiv_static (by linarith) hp' hm he hw).2.1⟩
  obtain ⟨O, κ, hO, hOs, hκs, hκ⟩ := exists_extension_abscissa
  have hbase : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ∀ u : ℝ × ℝ, GLUB.baseDeriv Φ (p, w) u =
      (cornerDeriv 0 (Complex.equivRealProdCLM.symm p) * Complex.equivRealProdCLM.symm u).re •
        GLUB.baseDeriv Φ (γ (S q), w) (deriv γ (S q)) := fun w hw u => by
    have hev : (fun p' => Φ (p', w)) =ᶠ[𝓝[FloerAnalysis.triangleStrip] p]
        fun p' => Φ (γ (κ p'), w) := by
      filter_upwards [self_mem_nhdsWithin,
        (contDiffOn_cornerCoord.continuousOn.snd p hp).eventually_lt continuousWithinAt_const
          (show (cornerCoord p).2 < -(R + 1 / 2) by linarith)] with p' hp' hlt
      rw [(hκ p' hp').1]
      exact (hstat p' hp' hlt.le w hw).1
    have hκp : κ p = S q := (hκ p hp).1.trans hS1
    have hd := fun p' (hp' : p' ∈ FloerAnalysis.triangleStrip) =>
      mdifferentiableAt_of_contMDiffOn hc.isOpen_source hc.contMDiffOn
        (hc.subset_source (mk_mem_prod hp' hw))
    rw [baseDeriv_eq_of_eventuallyEq (FloerAnalysis.uniqueDiffOn_triangleStrip p hp) hp
      ((hκs.contDiffAt (hO.mem_nhds (hOs hp))).differentiableAt (by simp)) (γ := γ)
      ((hγd.differentiable (by simp)) _) (hd p hp)
      (by rw [hκp]; exact hd _ (hγ _ hSm).1) hev u, (hκ p hp).2 u, hκp]
  obtain ⟨hm, hfr, hfs, hsq, hpot⟩ := triangleRep_eq_of_static hc hsmall hJ hp (hγ _ hSm).1 haq hKq
    (fun w hw => hS1 ▸ hstat p hp (by linarith) w hw) hbase
  refine ⟨hm, hfr, ?_⟩
  show (scaleBy (starRingEnd ℂ (cornerDerivative q))
    (frameStructure (triangleRep Φ K f) K p)).comp ((triangleRep Φ K f).potential p) = _
  rw [scaleBy_conj, hfs, hpot]
  -- the derivative of the change of coordinates
  obtain ⟨hη0, hkc⟩ := hk q hq0
  set c := Real.exp (Real.pi * q.2)
  set m := cornerDeriv 0 (Complex.equivRealProdCLM.symm p)
  have hkm : cornerDerivative q * m = ν q := (cornerCoord_cornerPoint hq hq0).2
  have hν' : (η q)⁻¹ * ν q = (c : ℂ) * m := by
    rw [← hkm, hkc]
    field_simp
  have hfd : DifferentiableWithinAt ℝ f strip p :=
    ((hf p hp).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2))
  have hv : v₀ q = c • (fderivWithin ℝ f strip p (0, 1) - m.im •
      (GLUB.fibreDeriv Φ (γ (S q), f p)).inverse
        (GLUB.baseDeriv Φ (γ (S q), f p) (deriv γ (S q)))) := by
    have him : ((η q)⁻¹ * ν q).im = c * m.im := by rw [hν']; simp
    have h₁ := congrArg Complex.re (inv_mul_cancel₀ hη0)
    have h₂ := congrArg Complex.im (inv_mul_cancel₀ hη0)
    simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im] at h₁ h₂
    simp only [v₀, bb, g, him, Function.comp_apply]
    rw [fderivWithin_comp_cornerPoint hq hq0 hfd, fderivWithin_comp_cornerPoint hq hq0 hfd]
    simp only [hkc, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    match_scalars
    · linear_combination c * (-h₂)
    · linear_combination c * h₁
    · ring
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.apply_apply, map_add,
    Punctured.cornerFactor_cornerFactor hsq, hkm, hv, map_smul]
  congr 1
  simp only [Punctured.cornerFactor_apply, hkc, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, smul_apply, ContinuousLinearMap.apply_apply, map_smul, g,
    Function.comp_apply,
    p]
  module

end Ends

section Over

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {Tα Tβ Tγ : Set X} {x y v : X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ}
  (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
include hK

/-- **The representative lies over the class** of the triangle of its map. -/
theorem IsSettledTriangleFamily.isOverTriangle_triangleRep
    (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hsmall : ∀ p ∈ FloerAnalysis.triangleStrip, ‖f p‖ < ρ) (hf : f ∈ triangleSections d) {R' : ℝ}
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hmap : ∀ p ∈ triangleStrip, Φ (p, f p) = diskExtension u (HeegaardFloer.stripPoint p)) :
    IsOverTriangle (triangleRep Φ K f) K
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass Tα Tβ Tγ x y v) := by
  obtain ⟨-, hfs, hfe, hfc⟩ := mem_triangleTargets_iff.1 hf.1
  obtain ⟨Jl, al, αl, Rl, hJl, hal, hel⟩ := hK.left
  obtain ⟨Jc, ac, αc, Rc, hJc, hac, hec⟩ := hK.corner
  obtain ⟨Jr, ar, αr, Rr, hJr, har, her⟩ := hK.right
  have hz : ∀ {t : ℝ}, t ≠ 0 → ((0 : ℝ), t) ∈ triangleStrip := fun ht =>
    ⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  refine ⟨⟨u, hu, rfl, fun p hp => (map_triangleRep p).trans (hmap p hp)⟩,
    fun p hp => frame_comp_coframe_triangleRep hc hsmall hp,
    contMDiffOn_triangleRep hc hfs hsmall, contDiffOn_potential_triangleRep hfs hsmall hab,
    fun t => ⟨?_, fun ht => ?_, fun ht => ?_⟩, ?_, ?_, ?_⟩
  · exact frame_image_triangleRep hc hsmall
      (p := ((1 : ℝ), t)) ⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, fun h => one_ne_zero
        (congrArg Prod.fst (mem_singleton_iff.1 h))⟩ (hf.2 t).2 (hc.edge_one t)
  · exact frame_image_triangleRep hc hsmall (hz ht.ne) (hf.2 t).1 (hc.edge_lower t ht)
  · exact frame_image_triangleRep hc hsmall (hz ht.ne') (hf.2 t).1 (hc.edge_upper t ht)
  · exact hasEnd_triangleRep_abscissa hc hsmall hJl.1 hal (hfe (-1)) hel
      fun p hp h => hc.zero_neg p (hc.zero_mem hp) (by simp at h; linarith)
  · exact hasEnd_triangleRep_abscissa hc hsmall hJr.1 har (hfe 1) her
      fun p hp h => hc.zero_pos p (hc.zero_mem hp) (by simpa using h)
  · exact hasEnd_cornerRep_triangleRep_abscissa hc hsmall hJc.1 hac hfs hfc hec

/-- In a frame the structure has limits at the three ends. -/
theorem IsSettledTriangleFamily.hasStructureEnds {r : StripRep d X}
    {ψ : TriangleClass Tα Tβ Tγ x y v} (hr : IsOverTriangle r K ψ) :
    HasStructureEnds (frameStructure r K) :=
  ⟨hK.contDiffOn_frameStructure hr, fun _ hp => hK.frameStructure_mul_self hr hp,
    (hK.exists_endLimit_frameStructure hr).1, (hK.exists_endLimit_frameStructure hr).2⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTriple (d := d) Tα Tβ Tγ}
  {r : StripRep d X} {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- **The scaling path** of a representative over the class is a path of Fredholm operators. -/
theorem IsSettledTriangleFamily.isTriangleFredholmFamily_scaling (hF : F.ExtendsLocally)
    (hr : IsOverTriangle r K ψ) :
    IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1) := by
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
    (Jac := fun _ => K 0) hF hr₀ (isComplexFamily_scaledFamily_zero K)
  exact ⟨_, continuousOn_scaledPieceMap hK hr hG hF, fun τ hτ =>
    ⟨realises_scaledPieceMap hK hr hG hF hτ, isFredholm_scaledPieceMap hK hr hG hF hτ⟩⟩

end Over

/-- A smooth family over the triangle is smooth rotated. -/
theorem isSmoothTriangleFamily_rotateFamily {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hK : IsSmoothTriangleFamily K) :
    IsSmoothTriangleFamily (rotateFamily K) :=
  hK.comp ((((contDiffOn_vertexShiftFun.mono sdiff_subset).contMDiffOn).comp
    contMDiff_fst.contMDiffOn fun _ ha => ha.1).prodMk contMDiff_snd.contMDiffOn)
    fun _ ha => ⟨vertexShiftFun_mem_puncturedTriangle ha.1, mem_univ _⟩

section Section

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {Tα Tβ Tγ : Set X} {x y v : X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {W : Set ((ℝ × ℝ) × X)} {ρ R R' : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : Punctured.PuncturedSections d isSpaced_zero p}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
    (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
include hp hp' hc hab

/-- **The linearisation at a zero.**  At a small good zero the operator of the representative is
the linearised equation. -/
theorem isTriangleLinearization_settledRep (hsm : IsSmoothTriangleFamily K)
    (hsq : ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      K z q (K z q w) = -w)
    (hf : Punctured.rep ξ ∈ triangleSections d) (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (h0 : triangleEquation (p := p) Φ K ξ = 0) :
    IsTriangleLinearization (triangleRep Φ K (Punctured.rep ξ)) K := by
  obtain ⟨-, heq⟩ := Punctured.contDiffOn_rep_of_zero hp hp' hab (mem_univ _) hξ h0
  obtain ⟨r, hr, hle⟩ := hξ
  refine isTriangleLinearization_triangleRep hc hf.1.2.1 (fun q _ => (hle q).trans_lt hr)
    hsm hsq fun q hq => ?_
  have h := heq q hq
  simp only [triangleLead, triangleZero, trianglePoint] at h
  rw [Orientation.stripPoint_eq_stripMap]
  exact h

variable (hK : IsSettledTriangleFamily Tα Tβ Tγ K) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ)
  (hv : v ∈ Tα ∩ Tγ) {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
  {ξ₀ : ℝ × ℝ → Fin d → ℂ} (hu₀ : IsTriangleSection Φ ρ ξ₀ u)
include hK hx hy hv hu hu₀

/-- **The representative of a small good section lies over the class** of the triangles with
sections in the chart family. -/
theorem IsSettledTriangleFamily.isOverTriangle_of_section {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ triangleSections d) {r : ℝ} (hr : r < ρ)
    (hfr : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f q‖ ≤ r) :
    IsOverTriangle (triangleRep Φ K f) K (Quot.mk _ ⟨u, hu⟩ : TriangleClass Tα Tβ Tγ x y v) := by
  have hrep : Punctured.rep (triangleSectionEmb (p := p) hp hp' ⟨f, hf⟩) = f :=
    rep_triangleSectionEmb hp hp' _
  obtain ⟨w, hw, hwf⟩ := exists_whitneyTriangle_of_section hp hp' hc hx hy hv (r := max r 0)
    (max_lt hr hc.radius_pos) (ξ := triangleSectionEmb (p := p) hp hp' ⟨f, hf⟩) fun q => by
      rw [hrep]
      by_cases hq : q ∈ FloerAnalysis.triangleStrip
      · exact (hfr q hq).trans (le_max_left _ _)
      · rw [show f q = 0 from hf.1.1 q hq, norm_zero]
        exact le_max_right _ _
  rw [mk_eq_of_isTriangleSection hc hu hw hu₀ hwf]
  refine hK.isOverTriangle_triangleRep hc (fun q hq => (hfr q hq).trans_lt hr) hf hab hw
    fun q hq => ?_
  rw [Orientation.stripPoint_eq_stripMap]
  exact (hrep ▸ hwf.2 q hq).symm

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTriple (d := d) Tα Tβ Tγ}
  (hF : F.ExtendsLocally) (hf : Punctured.rep ξ ∈ triangleSections d)
  (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
include hF hf hξ

/-- **The realisation.**  A Fredholm derivative at a good section realises the operator of its
representative. -/
theorem IsSettledTriangleFamily.realises_triangleEquation
    (hL : (fderiv ℝ (triangleEquation (p := p) Φ K) ξ).IsFredholm) :
    (triangleRealisation hp hp').Realises (triangleOperator (triangleRep Φ K (Punctured.rep ξ)) K)
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ) := by
  obtain ⟨r, hr, hle⟩ := id hξ
  have hfld := hK.isTriangleField
    (hK.isOverTriangle_of_section hp hp' hc hab hx hy hv hu hu₀ hf hr fun q _ => hle q) hF
  have hz : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ Punctured.puncturedDomain univ ρ :=
    ⟨mem_univ _, hξ⟩
  have hd := (Punctured.contDiffOn_puncturedMap (hC := isSpaced_zero) hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hz)
  have hder : fderiv ℝ (triangleEquation (p := p) Φ K) ξ = _ :=
    ((hd.differentiableAt (by simp)).hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right _ ξ)).fderiv
  rw [hder] at hL ⊢
  have hsm : ContDiffOn ℝ 1 (Punctured.rep ξ) openStrip :=
    (hf.1.2.1.mono openStrip_subset_triangleStrip).of_le (by exact_mod_cast le_top)
  have hζ : (fun q => ((ξ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q).2.2)
      =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun q => Punctured.scale ({0} : Finset ℝ) q •
        fderiv ℝ (Punctured.rep ξ) q (0, 1) :=
    (Punctured.jet_ae_eq_fderiv ξ hsm).mono fun q hq => by simp [hq]
  refine realises_triangleFieldOperator hp hp' hfld hL fun η => ?_
  filter_upwards [Punctured.fderiv_puncturedMap_slice_ae hp hp' hab hz hζ η, ae_mem_openStrip]
    with q hq hqo
  rw [hq, frameStructure_triangleRep, potential_triangleRep]
  simp only [Punctured.linLead, Punctured.linZero, Transverse.chartPotential, triangleLead,
    triangleZero, trianglePoint, ← Orientation.stripPoint_eq_stripMap,
    fderivWithin_of_mem_nhds (strip_mem_nhds hqo), map_smul, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_add]

/-- **Bijectivity frames** by the empty border. -/
theorem IsSettledTriangleFamily.isFraming_noBorder
    (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ)) :
    (noBorder d).IsFraming (triangleOperator (triangleRep Φ K (Punctured.rep ξ)) K)
        (triangleSections d) (triangleTargets d) (triangleForms d) ∧
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ).IsFredholm := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have hb' : ∀ (e : Fin 0 → Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) (l : Fin 0 → _)
      (M : Matrix (Fin 0) (Fin 0) ℝ), Function.Bijective
        (Orientation.bordered (fderiv ℝ (triangleEquation (p := p) Φ K) ξ) e l M) := fun e l M => by
    rw [show e = Fin.elim0 from Subsingleton.elim _ _,
      show l = fun i : Fin 0 => i.elim0 from Subsingleton.elim _ _,
      show M = 0 from Subsingleton.elim _ _]
    exact Continuation.bijective_bordered_of_equations (n := 0) Fin.elim0 (fun i => i.elim0) 0
      ⟨fun a b e => hb.1 (congrArg Prod.fst e), fun z => (hb.2 z.1).imp fun w hw =>
        Prod.ext hw (funext fun i => i.elim0)⟩
  have hL := Orientation.isFredholm_of_bordered (hb' Fin.elim0 (fun i => i.elim0) 0)
  exact ⟨((triangleRealisation hp hp').isFraming_iff
    (hK.realises_triangleEquation hp hp' hc hab hx hy hv hu hu₀ hF hf hξ hL) hL (noBorder d)
    (fun j => j.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)).2 (hb' _ _ _), hL⟩

end Section

end FloerTheory.RectangleSigns

end
