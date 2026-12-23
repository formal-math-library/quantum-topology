/-
The linearisation at a band section and that at the moved section.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.MovedMap
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedChart

/-!
# The linearisation at a band section, moved

At a point `x` of the strip of height `h` the band expression of the translation `δ` is the ratio
of the scales times the speed times the expression of the height `h + δ` at the moved point, in
the moved chart family and the moved jet.  So the linearisation in the section at a band section
is the one at the moved section, conjugated by the move.

## Main results

* `FloerTheory.RectangleSigns.bandExpr_moveChart`: the pointwise identity.
* `FloerTheory.RectangleSigns.sliceLinearization_eq_moveOperator`: the conjugation.
-/

open Set Metric Filter MeasureTheory
open HeegaardFloer (strip)
open FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The speed of the translation and that of its inverse at the translated point. -/
theorem deriv_bandBack {h δ : ℝ} (hh : 1 / 5 ≤ h) (hδ : |δ| < bandRadius h) (t : ℝ) :
    deriv (bandBack h δ) (t + δ * rectangleBandWeight h t) * bandSpeed h δ t = 1 := by
  have hd : HasDerivAt (fun t => t + δ * rectangleBandWeight h t) (bandSpeed h δ t) t :=
    (hasDerivAt_id t).add (((contDiff_bandWeight (h := h)).differentiable (by simp)
      t).hasDerivAt.const_mul δ)
  have h1 := ((isHeightMove_bandBack hh hδ).hasDerivAt
    (t + δ * rectangleBandWeight h t)).comp t hd
  exact h1.unique ((hasDerivAt_id t).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (isHeightMove_band hh hδ).invFun_apply s))

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {h δ : ℝ}

/-- The stored jet at the translated point of the strip of the height `h + δ`. -/
def bandJet (h δ : ℝ) (x : ℝ × ℝ) : TR.Jet d →L[ℝ] TR.Jet d :=
  moveJetField d (h + δ) h (bandBack h δ) (bandPoint h δ x)

/-- The values of the jet at the translated point. -/
theorem bandJet_apply (hh : 1 / 5 ≤ h) (hδ : |δ| < bandRadius h) (x : ℝ × ℝ) (z : TR.Jet d) :
    bandJet h δ x z = (z.1,
      (Punctured.scale ({0, h + δ} : Finset ℝ) (bandPoint h δ x) *
        Punctured.unscale ({0, h} : Finset ℝ) x) • z.2.1,
      (Punctured.scale ({0, h + δ} : Finset ℝ) (bandPoint h δ x) *
        Punctured.unscale ({0, h} : Finset ℝ) x *
          deriv (bandBack h δ) (x.2 + δ * rectangleBandWeight h x.2)) • z.2.2) := by
  rw [bandJet, moveJetField_apply, moveRatio, bandBack_bandPoint hh hδ]
  rfl

/-- **The band expression is the moved expression.** -/
theorem bandExpr_moveChart {P : Type} (c : P)
    (hh : 1 / 5 ≤ h) (hδ : |δ| < bandRadius h) {x : ℝ × ℝ} {z : TR.Jet d}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (x, z.1)) :
    bandExpr (deriv (rectangleBandWeight h)) (rectangleLead h Φ fun _ : P => J)
        (Punctured.scaledZero ({0, h} : Finset ℝ) (rectangleZero h Φ fun _ : P => J)) x
        ((c, δ), z) =
      (moveRatio h (h + δ) (fun t => t + δ * rectangleBandWeight h t) x * bandSpeed h δ x.2) •
        bandExpr (deriv (rectangleBandWeight (h + δ)))
          (rectangleLead (h + δ) (moveChart (bandBack h δ) Φ) fun _ : P => J)
          (Punctured.scaledZero ({0, h + δ} : Finset ℝ)
            (rectangleZero (h + δ) (moveChart (bandBack h δ) Φ) fun _ : P => J))
          (bandPoint h δ x) ((c, 0), bandJet h δ x z) := by
  have hg := isHeightMove_bandBack hh hδ
  have hx : movePoint (bandBack h δ) (bandPoint h δ x) = x := bandBack_bandPoint hh hδ x
  have hm : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (movePoint (bandBack h δ) (bandPoint h δ x), z.1) := by rwa [hx]
  have hval : moveChart (bandBack h δ) Φ (bandPoint h δ x, z.1) = Φ (x, z.1) := by
    rw [moveChart, hx]
  have hfib : GLUB.fibreDeriv (moveChart (bandBack h δ) Φ) (bandPoint h δ x, z.1) =
      GLUB.fibreDeriv Φ (x, z.1) := by
    rw [hg.fibreDeriv_moveChart (q := (bandPoint h δ x, z.1)) hm, hx]
  set m := deriv (bandBack h δ) (x.2 + δ * rectangleBandWeight h x.2) with hmdef
  have hbase : ∀ w : ℝ × ℝ,
      GLUB.baseDeriv (moveChart (bandBack h δ) Φ) (bandPoint h δ x, z.1) w =
        GLUB.baseDeriv Φ (x, z.1) (w.1, m * w.2) := fun w => by
    simp only [GLUB.baseDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    rw [hg.flatDeriv_moveChart (q := (bandPoint h δ x, z.1)) hm, hx]
    rfl
  have hone : m * bandSpeed h δ x.2 = 1 := deriv_bandBack hh hδ x.2
  have hA : rectangleLead (h + δ) (moveChart (bandBack h δ) Φ) (fun _ : P => J) (bandPoint h δ x)
      ((c, 0), z.1) = rectangleLead h Φ (fun _ : P => J) x ((c, δ), z.1) := by
    simp only [rectangleLead, GLUB.chartA, rectanglePoint, bandPoint_zero, add_zero, hfib]
    rw [hval]
    rfl
  have hsc : Punctured.scale ({0, h + δ} : Finset ℝ) (bandPoint h δ x) *
      Punctured.unscale ({0, h + δ} : Finset ℝ) (bandPoint h δ x) = 1 :=
    (Punctured.scale_spec _ _).2.2
  have hsc' : Punctured.unscale ({0, h} : Finset ℝ) x * Punctured.scale ({0, h} : Finset ℝ) x =
      1 := by
    rw [mul_comm]
    exact (Punctured.scale_spec _ _).2.2
  have hbase1 := hbase (1, 0)
  have hbase2 := hbase (0, 1)
  have e01 : GLUB.baseDeriv Φ (x, z.1) (0, m) = m • GLUB.baseDeriv Φ (x, z.1) (0, 1) := by
    rw [← map_smul]
    simp
  simp only [mul_zero, mul_one] at hbase1 hbase2
  rw [e01] at hbase2
  set K := fun _ : ℝ => J (h + δ, trianglePoint (bandPoint h δ x)) with hK
  set b₁ := (GLUB.fibreDeriv Φ (x, z.1)).inverse (GLUB.baseDeriv Φ (x, z.1) (1, 0)) with hb₁
  set b₂ := (GLUB.fibreDeriv Φ (x, z.1)).inverse
    (GLUB.flatPath K x.1 (Φ (x, z.1)) (GLUB.baseDeriv Φ (x, z.1) (0, 1))) with hb₂
  have hB : GLUB.chartB (moveChart (bandBack h δ) Φ) K (bandPoint h δ x, z.1) = b₁ + m • b₂ := by
    rw [GLUB.chartB, hfib, hbase1, hbase2, hval, map_smul, map_add, map_smul]
    rfl
  have hB' : GLUB.chartB Φ K (x, z.1) = b₁ + b₂ := by
    rw [GLUB.chartB, map_add]
  have hB₀ : GLUB.chartB Φ (fun _ _ => 0) (x, z.1) = b₁ := by
    rw [GLUB.chartB, map_add]
    exact add_eq_left.2 (map_zero _)
  simp only [bandExpr, TR.jetExpr, Punctured.scaledZero, bandJet_apply hh hδ, rectangleZero,
    hA, moveRatio, movePoint_band, rectanglePoint, bandPoint_zero, add_zero, zero_mul, zero_smul]
  rw [hB, hB', hB₀]
  simp only [map_smul, smul_add, smul_smul]
  rw [← hmdef]
  simp only [bandSpeed] at hone ⊢
  generalize Punctured.scale ({0, h} : Finset ℝ) x = σ at hsc' ⊢
  generalize Punctured.unscale ({0, h} : Finset ℝ) x = U at hsc' ⊢
  generalize δ * deriv (rectangleBandWeight h) x.2 = a at hone ⊢
  match_scalars
  · linear_combination (-(1 + a) * σ * U) * hsc - (1 + a) * hsc'
  · linear_combination (-(1 + a) * m * σ * U) * hsc - (1 + a) * m * hsc' - hone
  · linear_combination (-(1 + a) * σ) * hsc
  · linear_combination (-(1 + a) * m * σ) * hsc - σ * hone

/-- The derivatives in the second argument of two maps that agree after a linear change of
it. -/
theorem fderiv_inr_eq_of_eventually {P Z E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : P × Z → E} {p q : P} {z : Z} {L : Z →L[ℝ] Z} {k : ℝ}
    (hf : DifferentiableAt ℝ f (p, z)) (hg : DifferentiableAt ℝ g (q, L z))
    (h : (fun u => f (p, u)) =ᶠ[𝓝 z] fun u => k • g (q, L u)) (η : Z) :
    fderiv ℝ f (p, z) (0, η) = k • fderiv ℝ g (q, L z) (0, L η) := by
  have h1 := hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z)
  have h2 := ((hg.hasFDerivAt.comp (L z) (hasFDerivAt_prodMk_right q (L z))).comp z
    L.hasFDerivAt).const_smul k
  simpa using congrArg (fun T : Z →L[ℝ] E => T η) (h1.unique (h2.congr_of_eventuallyEq h))

section Slice

open HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The speed of the translation as a derivative. -/
theorem deriv_band {h δ : ℝ} (t : ℝ) :
    deriv (fun t => t + δ * rectangleBandWeight h t) t = bandSpeed h δ t :=
  ((hasDerivAt_id t).add (((contDiff_bandWeight (h := h)).differentiable (by simp)
    t).hasDerivAt.const_mul δ)).deriv

/-- The stored jets of a section moved back, at the translated points. -/
theorem coeFn_moveSections_symm {hh : 1 / 5 ≤ h} (hδ : |δ| < bandRadius h) (hH : 1 / 5 ≤ h + δ)
    (η : RectangleW d hh) :
    (fun x => (((moveSections (isHeightMove_band hh hδ) hh hH).symm η : RectangleW d hH) :
        Lp (TR.Jet d) 4 (puncturedMeasure ({0, h + δ} : Finset ℝ))) (bandPoint h δ x))
      =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)]
      fun x => bandJet h δ x ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x) := by
  have hb := isHeightMove_bandBack hh hδ
  have e : (((moveSections (isHeightMove_band hh hδ) hh hH).symm η : RectangleW d hH) :
      Lp (TR.Jet d) 4 (puncturedMeasure ({0, h + δ} : Finset ℝ))) =
      moveJets hb hH hh (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) := rfl
  rw [e]
  filter_upwards [ae_movePoint (isHeightMove_band hh hδ) hh hH
    (coeFn_moveJets hb hH hh (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))))]
    with x hx
  rw [movePoint_band] at hx
  rw [hx, bandJet, moveJetField_apply, bandBack_bandPoint hh hδ]

/-- **The linearisation at a band section is that at the moved section, conjugated by the
move.** -/
theorem sliceLinearization_eq_moveOperator {J : RectangleFields S d} {hh : 1 / 5 ≤ h}
    (hδ : |δ| < bandRadius h) (hH : 1 / 5 ≤ h + δ)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {ρ R R' : ℝ}
    {U U' : Set (EuclideanSpace ℝ (Fin 0) × ℝ)} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hsub : rectangleStrip h ×ˢ ball 0 ρ ⊆ V)
    (hab : Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hab' : Punctured.IsPuncturedCoeff ({0, h + δ} : Finset ℝ) U' ρ R'
      (rectangleLead (h + δ) (moveChart (bandBack h δ) Φ) fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero (h + δ) (moveChart (bandBack h δ) Φ) fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hU : (0, δ) ∈ U) (hU' : (0, 0) ∈ U') {ξ : RectangleW d hh}
    (hξ : ∃ r < ρ, ∀ x, ‖Punctured.rep ξ x‖ ≤ r) :
    sliceLinearization J hh Φ δ ξ = moveOperator (isHeightMove_band hh hδ) hh hH
      (sliceLinearization J hH (moveChart (bandBack h δ) Φ) 0
        ((moveSections (isHeightMove_band hh hδ) hh hH).symm ξ)) := by
  set g := fun t => t + δ * rectangleBandWeight h t
  set hg : IsHeightMove h (h + δ) g := isHeightMove_band hh hδ
  set ξ' := (moveSections hg hh hH).symm ξ with hξ'def
  obtain ⟨r, hr, hle⟩ := hξ
  have hξ' : ∃ r < ρ, ∀ y, ‖Punctured.rep ξ' y‖ ≤ r := ⟨r, hr, fun y => by
    rw [hξ'def, rep_moveSections_symm]
    exact hle _⟩
  refine ContinuousLinearMap.ext fun η => Lp.ext ?_
  set η' := (moveSections hg hh hH).symm η with hη'def
  obtain ⟨-, hder⟩ := fderiv_rectangleEquation_ae (hC := isSpaced_pair hh) (p := 4) (by norm_num)
    (by norm_num) (by linarith : 0 < h) hab hU (ξ := ξ) ⟨r, hr, hle⟩
  obtain ⟨-, hder'⟩ := fderiv_rectangleEquation_ae (hC := isSpaced_pair hH) (p := 4) (by norm_num)
    (by norm_num) (by linarith : 0 < h + δ) hab' hU' (ξ := ξ') hξ'
  rw [moveOperator_apply, ← hη'def, coe_moveFields]
  filter_upwards [hder (0, 0) η,
    coeFn_moveTarget hg hh hH
      (sliceLinearization J hH (moveChart (bandBack h δ) Φ) 0 ξ' η'),
    ae_movePoint hg hh hH (hder' (0, 0) η'), coeFn_moveSections_symm hδ hH ξ,
    coeFn_moveSections_symm hδ hH η, Punctured.rep_ae_eq ξ,
    Punctured.ae_mem_puncturedStrip ({0, h} : Finset ℝ)] with x h₁ h₂ h₃ h₄ h₅ h₆ hx
  rw [movePoint_band] at h₂ h₃
  simp only [hξ'def, hη'def] at h₃
  rw [h₄, h₅] at h₃
  refine Eq.trans (show _ = _ from h₁) (Eq.trans ?_ h₂.symm)
  show _ = (moveRatio h (h + δ) g x * deriv g x.2) • _
  refine Eq.trans ?_ (congrArg _ h₃).symm
  rw [deriv_band]
  set k := moveRatio h (h + δ) g x * bandSpeed h δ x.2
  set z := ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x)
  have hzb : z.1 ∈ ball (0 : Fin d → ℂ) ρ :=
    mem_ball_zero_iff.2 (((congrArg norm h₆).trans_le (hle x)).trans_lt hr)
  have hxh : x ∈ rectangleStrip h := by rwa [rectangleStrip_eq]
  have hxg : bandPoint h δ x ∈ Punctured.puncturedStrip ({0, h + δ} : Finset ℝ) :=
    hg.mapsTo_puncturedStrip hx
  have hzb' : (bandJet h δ x z).1 ∈ ball (0 : Fin d → ℂ) ρ := by
    rw [bandJet_apply hh hδ]
    exact hzb
  obtain ⟨hE, -⟩ := hasFDerivAt_bandExpr (w := deriv (rectangleBandWeight h)) hab hx
    (z := (((0, δ) : EuclideanSpace ℝ (Fin 0) × ℝ), z)) hU hzb
  obtain ⟨hE', -⟩ := hasFDerivAt_bandExpr (w := deriv (rectangleBandWeight (h + δ))) hab' hxg
    (z := (((0, 0) : EuclideanSpace ℝ (Fin 0) × ℝ), bandJet h δ x z)) hU' hzb'
  have hev : (fun u : TR.Jet d => bandExpr (deriv (rectangleBandWeight h))
        (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (Punctured.scaledZero ({0, h} : Finset ℝ)
          (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) x ((0, δ), u)) =ᶠ[𝓝 z]
      fun u => k • bandExpr (deriv (rectangleBandWeight (h + δ)))
        (rectangleLead (h + δ) (moveChart (bandBack h δ) Φ)
          fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (Punctured.scaledZero ({0, h + δ} : Finset ℝ)
          (rectangleZero (h + δ) (moveChart (bandBack h δ) Φ)
            fun _ : EuclideanSpace ℝ (Fin 0) => J))
        (bandPoint h δ x) ((0, 0), bandJet h δ x u) := by
    filter_upwards [(isOpen_ball.preimage continuous_fst).mem_nhds hzb] with u hu
    have hmd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (x, u.1) :=
      (hΦ.contMDiffAt (hV.mem_nhds (hsub (mk_mem_prod hxh hu)))).mdifferentiableAt (by simp)
    have key := bandExpr_moveChart (J := J) (P := EuclideanSpace ℝ (Fin 0)) 0 hh hδ (z := u) hmd
    simp only [k, g]
    exact key
  exact fderiv_inr_eq_of_eventually hE hE' hev _

end Slice

end FloerTheory.RectangleSigns

end
