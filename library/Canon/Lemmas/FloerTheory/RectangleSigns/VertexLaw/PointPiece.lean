/-
The piece of a disc normalised by the value of a form at a point.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FloerAnalysis.GLUB.OrbitChart
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge
import Canon.Lemmas.FloerAnalysis.TRI.DiscPiece
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# A disc normalised at a point

A piece on the strip without punctures with the coefficients of a chart family of a disc has as
linearisation the derivative of the equation of the disc.  So where that derivative is completed
by the value of a form at a point to a bijection, the piece normalised by that value is
nondegenerate, with the same coefficients and zero (Ozsváth and Szabó, proof of Theorem 8.16).

## Main results

* `FloerTheory.RectangleSigns.exists_pointPiece`: the piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter
open HeegaardFloer (strip EndomorphismPath)
open FloerAnalysis FloerAnalysis.Punctured

noncomputable section

namespace FloerTheory.RectangleSigns

/-- Maps of functions for equal measures that are almost everywhere equal. -/
theorem exists_equiv_Lp_of_eq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)] {μ ν : Measure α} (h : μ = ν) :
    ∃ Z : Lp E q μ ≃L[ℝ] Lp E q ν, ∀ f, ⇑(Z f) =ᵐ[ν] ⇑f := by
  subst h
  exact ⟨ContinuousLinearEquiv.refl ℝ _, fun f => EventuallyEq.rfl⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

section Strip

variable {P : PuncturedPiece (CR.realSubspace d) isSpaced_empty p G}
  (ha : ∀ q e, P.coeff.a q e = TR.chartLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
  (hb : ∀ q e, P.coeff.b q e =
    scaledZero (∅ : Finset ℝ) (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
include ha hb

/-- The quasilinear map of the piece is the equation of the disc. -/
theorem op_ae_eq_equation {η : PuncturedSections d isSpaced_empty p}
    (hin : P.coeff.InBall P.jets η) :
    ⇑(P.coeff.op P.jets η) =ᵐ[volume.restrict strip]
      ⇑(Continuation.equation Φ (fun _ => K) (stripEquiv η)) := by
  have h₀ := ae_empty_iff.1 (P.coeff.coeFn_op P.jets hin)
  have heq : P.coeff.opFun P.jets η =ᵐ[volume.restrict strip] fun q =>
      TR.jetExpr (Continuation.familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => fun _ => K)
        (Continuation.familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => fun _ => K) q
        (0, CR.jet (stripEquiv η) q) := by
    filter_upwards [ae_empty_iff.1 (P.isStoredJets η), coeFn_mainPart_empty η] with q hj he
    simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, TR.jetExpr, Continuation.familyLead,
      Continuation.familyZero, TR.chartLead, TR.chartZero, ha, hb, scaledZero, scale_empty,
      one_smul, hj.1, hj.2.1, hj.2.2]
    rw [← he]
    rfl
  have hm₀ := P.coeff.memLp_opFun P.jets hin
  have hm := (hm₀.mono_measure (puncturedMeasure_empty.symm.le :
    volume.restrict strip ≤ puncturedMeasure (∅ : Finset ℝ))).ae_eq heq
  refine EventuallyEq.trans h₀ (heq.trans ?_)
  rw [Continuation.equation, TR.stripMap, dif_pos hm]
  exact hm.coeFn_toLp.symm

/-- A form that completes the derivative of the equation completes the linearisation. -/
theorem bijective_deriv_form (hp : 2 < p) (hp' : p ≠ ⊤) {ξ : TR.StripSections d p}
    (hsol : EqOn (rep P.sol) (CR.rep ξ) strip) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hbij : Function.Bijective fun w : TR.StripSections d p =>
      (fderiv ℝ (Continuation.equation (p := p) Φ fun _ => K) ξ w, ℓ (CR.rep w p₀))) :
    Function.Bijective fun η : PuncturedSections d isSpaced_empty p =>
      (P.coeff.deriv P.jets P.inBall η, ℓ (rep η p₀)) := by
  obtain ⟨Z, hZ⟩ := exists_equiv_Lp_of_eq (E := Fin d → ℂ) (q := p)
    (puncturedMeasure_empty : puncturedMeasure (∅ : Finset ℝ) = volume.restrict strip)
  let e : PuncturedSections d isSpaced_empty p ≃L[ℝ] TR.StripSections d p := stripEquiv
  have hξ : e P.sol = ξ := GLUB.eq_of_rep_eqOn hp hp' fun q hq =>
    (rep_eq_rep_stripEquiv P.sol hq).symm.trans (hsol hq)
  have hr := half_pos P.coeff.radius_pos
  have hop := hasFDerivAt_op P.jets P.coeff P.inBall hr
    (P.ae_norm_sol_le.mono fun x hx => by linarith)
  obtain ⟨Kr, hKr, hKrle⟩ := exists_norm_rep_le (d := d) (hC := isSpaced_empty) hp hp'
  have hev : ∀ᶠ η in 𝓝 P.sol, Z (P.coeff.op P.jets η) =
      Continuation.equation Φ (fun _ => K) (e η) := by
    filter_upwards [closedBall_mem_nhds P.sol
      (show 0 < P.coeff.radius / 2 / (Kr + 1) by positivity)] with η hη
    refine Lp.ext ((hZ _).trans (op_ae_eq_equation ha hb ?_))
    filter_upwards [P.ae_norm_sol_le, P.isStoredJets P.sol, rep_ae_eq P.sol, P.isStoredJets η,
      rep_ae_eq η] with x h₁ h₂ h₃ h₄ h₅
    rw [h₂.1, h₃] at h₁
    rw [mem_closedBall_zero_iff, h₄.1, h₅]
    have e₁ := norm_add_le (rep P.sol x) (rep (η - P.sol) x)
    rw [← Pi.add_apply, ← map_add rep, add_sub_cancel] at e₁
    have h₆ : ‖rep (η - P.sol) x‖ ≤ Kr * (P.coeff.radius / 2 / (Kr + 1)) :=
      (hKrle _ x).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hη) hKr)
    have h₇ : Kr * (P.coeff.radius / 2 / (Kr + 1)) ≤ P.coeff.radius / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hmid := ((Z : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)) →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict strip)).hasFDerivAt.comp P.sol hop).congr_of_eventuallyEq
    (hev.mono fun η h => h.symm)
  have heq : HasFDerivAt (Continuation.equation (p := p) Φ fun _ => K)
      (((Z : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)) →L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict strip)).comp
          (P.coeff.deriv P.jets P.inBall)).comp (e.symm : TR.StripSections d p →L[ℝ]
            PuncturedSections d isSpaced_empty p)) (e P.sol) := by
    have h' : HasFDerivAt (fun η => Continuation.equation (p := p) Φ (fun _ => K) (e η))
        ((Z : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)) →L[ℝ]
          Lp (Fin d → ℂ) p (volume.restrict strip)).comp (P.coeff.deriv P.jets P.inBall))
        (e.symm (e P.sol)) := by
      rw [e.symm_apply_apply]
      exact hmid
    simpa [Function.comp_def] using h'.comp (e P.sol) e.symm.hasFDerivAt
  rw [← hξ, heq.fderiv] at hbij
  have hcomp : (fun w : TR.StripSections d p =>
      ((((Z : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)) →L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict strip)).comp
          (P.coeff.deriv P.jets P.inBall)).comp (e.symm : TR.StripSections d p →L[ℝ]
            PuncturedSections d isSpaced_empty p)) w, ℓ (CR.rep w p₀))) ∘ e =
      Prod.map Z id ∘ fun η => (P.coeff.deriv P.jets P.inBall η, ℓ (rep η p₀)) :=
    funext fun η => by simp [e, rep_eq_rep_stripEquiv η hp₀]
  exact ((Z.bijective.prodMap Function.bijective_id).of_comp_iff' _).1
    (hcomp ▸ hbij.comp e.bijective)

end Strip

/-- **The piece normalised at a point.**  It keeps the coefficients and the zero, and its one
value is that of the form at the point. -/
theorem exists_pointPiece (hp : 2 < p) (hp' : p ≠ ⊤) {C : Finset ℝ} {hC : IsSpaced C}
    (hC₀ : C = ∅) (P : PuncturedPiece (CR.realSubspace d) hC p G)
    (ha : ∀ q e, P.coeff.a q e = TR.chartLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
    (hb : ∀ q e, P.coeff.b q e =
      scaledZero C (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
    {ξ : TR.StripSections d p} (hsol : EqOn (rep P.sol) (CR.rep ξ) strip) {p₀ : ℝ × ℝ}
    (hp₀ : p₀.1 ∈ Ioo (0 : ℝ) 1) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hbij : Function.Bijective fun w : TR.StripSections d p =>
      (fderiv ℝ (Continuation.equation (p := p) Φ fun _ => K) ξ w, ℓ (CR.rep w p₀))) :
    ∃ Q : PuncturedPiece (CR.realSubspace d) hC p (Fin 1 → ℝ),
      Q.IsNondegenerate ∧ Q.coeff = P.coeff ∧ Q.sol = P.sol ∧
      ∀ ζ, Q.functional ζ 0 = ℓ (rep ζ p₀) := by
  subst hC₀
  have hs : p₀ ∈ strip := ⟨Ioo_subset_Icc_self hp₀, mem_univ _⟩
  have hb' := bijective_deriv_form (P := P) ha hb hp hp' hsol hs hbij
  obtain ⟨Kr, hKr, hKrle⟩ := exists_norm_rep_le (d := d) (hC := isSpaced_empty) hp hp'
  let ev : PuncturedSections d isSpaced_empty p →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ => ℓ.comp (LinearMap.mkContinuous
      ((LinearMap.proj p₀).comp rep) Kr fun ζ => hKrle ζ p₀)
  have := completeSpace_puncturedSections (d := d) (hC := isSpaced_empty) hp hp'
  let L := (P.coeff.deriv P.jets P.inBall).prod ev
  have hL : Function.Bijective L := by
    refine ⟨fun u v h => hb'.1 ?_, fun y => ?_⟩
    · exact Prod.ext (congrArg Prod.fst h :) (congrFun (congrArg Prod.snd h :) 0)
    · obtain ⟨u, hu⟩ := hb'.2 (y.1, y.2 0)
      exact ⟨u, Prod.ext (congrArg Prod.fst hu :)
        (funext fun i => by rw [Subsingleton.elim i 0]; exact (congrArg Prod.snd hu :))⟩
  refine ⟨{
    jets := P.jets
    isStoredJets := P.isStoredJets
    coeff := P.coeff
    sol := P.sol
    ae_norm_sol_le := P.ae_norm_sol_le
    op_sol := P.op_sol
    functional := ev
    window := |p₀.2| + 1
    functional_eq_zero := fun ζ hζ => funext fun _ => ?_ },
    ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hL.1)
      (LinearMap.range_eq_top.2 hL.2), fun _ => rfl⟩, rfl, rfl, fun ζ => rfl⟩
  show ℓ (rep ζ p₀) = 0
  set O : Set (ℝ × ℝ) := interior strip ∩ {x | |x.2| < |p₀.2| + 1}
  have hO : IsOpen O := isOpen_interior.inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hmem : p₀ ∈ O := by
    refine ⟨?_, (lt_add_one |p₀.2| : |p₀.2| < |p₀.2| + 1)⟩
    rw [strip, interior_prod_eq, interior_Icc, interior_univ]
    exact ⟨hp₀, mem_univ _⟩
  have hsub : O ⊆ puncturedStrip (∅ : Finset ℝ) := fun x hx => interior_strip_subset hx.1
  have hae : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict O, rep ζ x = 0 := by
    have h := ((Measure.restrict_mono (μ := (volume : Measure (ℝ × ℝ)))
      (fun x hx => puncturedStrip_subset (hsub hx)) le_rfl).absolutelyContinuous.trans
      (restrict_strip_absolutelyContinuous (∅ : Finset ℝ))).ae_le
      (hζ.and (rep_ae_eq ζ))
    filter_upwards [h, ae_restrict_mem hO.measurableSet] with x hx hxO
    rw [← hx.2, hx.1 hxO.2.le]
    rfl
  rw [Measure.eqOn_open_of_ae_eq hae hO ((continuousOn_rep ζ).mono hsub) continuousOn_const hmem,
    map_zero]

end FloerTheory.RectangleSigns

end
