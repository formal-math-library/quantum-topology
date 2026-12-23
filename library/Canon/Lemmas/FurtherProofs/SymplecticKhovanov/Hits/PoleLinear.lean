/-
The linearised equation of a disc with a pole of small residue.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripMapParameter
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.LinearisedMaps
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleEquation

/-!
# The linearised equation of a disc with a pole

The linearised equation of a disc with a pole is that of a disc with a new term, which is linear in
the residue.  In the coordinates of the blow-down it is the Cauchy-Riemann equation.

## Main results

* `SeidelSmith.BlowDown.IsHitChart.fderiv_stripMap_ae`: the linearised equation.
* `SeidelSmith.BlowDown.IsHitChart.fderiv_variation`: the same in the coordinates of the blow-down.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections)
open FloerAnalysis.Continuation (equation memberRep)

noncomputable section

namespace SeidelSmith

namespace BlowDown.IsHitChart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- The new term is linear in the parameter. -/
theorem hasFDerivAt_poleField (q : ℝ × ℝ) (t : ℂ) :
    ∃ L : ℂ →L[ℝ] Fin d → ℂ, (∀ s, L s = B.poleField Φ c r s q) ∧
      HasFDerivAt (fun t => B.poleField Φ c r t q) L t := by
  set L : ℂ →L[ℝ] Fin d → ℂ := (B.fibreForm Φ (q, 0)).inverse.comp
    ((((ContinuousLinearMap.mul ℝ ℂ).flip (poleSlope c r q))).smulRight B.vector) with hL
  have h : ∀ t, L t = B.poleField Φ c r t q := fun t => by simp [hL, poleField, mul_comm]
  exact ⟨L, h, L.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun t => (h t).symm)⟩

/-- **The linearised equation of a disc with a pole** is that of a disc with a new term. -/
theorem fderiv_stripMap_ae [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) (t : ℂ) {η : StripSections d p}
    (hη : ∃ r' < ρ, ∀ q, ‖CR.rep η q‖ ≤ r') (hηs : ContDiffOn ℝ ∞ (CR.rep η) openStrip) (s : ℂ)
    {ζ : StripSections d p} (hζ : ContDiffOn ℝ ∞ (CR.rep ζ) openStrip) :
    fderiv ℝ (TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r)) (t, η) (s, ζ)
      =ᵐ[volume.restrict HeegaardFloer.strip] fun q =>
        (memberRep Φ (fun _ => J) (CR.rep η)).operator J (CR.rep ζ) q + B.poleField Φ c r s q := by
  obtain ⟨R', hab⟩ := h.exists_isStripCoeff hT hJ
  obtain ⟨r', hr', hle⟩ := hη
  have hio : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict HeegaardFloer.strip, q ∈ openStrip := by
    rw [← TR.restrict_interior_strip]
    exact (ae_restrict_mem isOpen_interior.measurableSet).mono fun q hq =>
      CR.interior_strip.subset hq
  filter_upwards [TR.fderiv_stripMap_ae hp hp' hab (z := (t, η)) ⟨mem_univ _, r', hr', hle⟩ (s, ζ),
    TR.jet_ae_eq_of_interior η (f := CR.rep η) ((hηs.of_le (by simp)).mono CR.interior_strip.subset)
      fun _ _ => rfl,
    TR.jet_ae_eq_of_interior ζ (f := CR.rep ζ) ((hζ.of_le (by simp)).mono CR.interior_strip.subset)
      fun _ _ => rfl, hio] with q h1 h2 h3 hq
  have hqs := TR.openStrip_subset_strip hq
  have hn : HeegaardFloer.strip ∈ 𝓝 q :=
    mem_of_superset (isOpen_openStrip.mem_nhds hq) TR.openStrip_subset_strip
  have hU : IsOpen ((univ : Set ℂ) ×ˢ ball (0 : Fin d → ℂ) ρ) := isOpen_univ.prod isOpen_ball
  have hmem : (t, (CR.jet η q).1) ∈ (univ : Set ℂ) ×ˢ ball (0 : Fin d → ℂ) ρ := by
    rw [h2]
    exact ⟨mem_univ _, mem_ball_zero_iff.2 ((hle q).trans_lt hr')⟩
  refine (h1.trans (TR.fderiv_jetExpr_apply
    (TR.differentiableAt_slice hU hab.contDiffOn_lead hqs hmem)
    (TR.differentiableAt_slice hU hab.contDiffOn_zero hqs hmem) s (CR.jet ζ q))).trans ?_
  rw [h2, h3]
  have hw : CR.rep η q ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 ((hle q).trans_lt hr')
  obtain ⟨hA, hB, -, -⟩ := Transverse.contDiffOn_chartPotential h.toIsDiscChart hJ.1
  have hA' := (TR.differentiableAt_slice (f := fun q w => GLUB.chartA Φ J (q, w)) isOpen_ball hA hqs
    hw).hasFDerivAt.comp (f := Prod.snd) (t, CR.rep η q) hasFDerivAt_snd
  have hB' := (TR.differentiableAt_slice (f := fun q w => GLUB.chartB Φ J (q, w)) isOpen_ball hB hqs
    hw).hasFDerivAt.comp (f := Prod.snd) (t, CR.rep η q) hasFDerivAt_snd
  obtain ⟨L, hL, hL'⟩ := hasFDerivAt_poleField (B := B) (Φ := Φ) (c := c) (r := r) q t
  have hC' := hB'.add (hL'.comp (f := Prod.fst) (t, CR.rep η q) hasFDerivAt_fst)
  have hC'' : HasFDerivAt (B.poleZero Φ c r q) _ (t, CR.rep η q) := hC'
  have hA'' : HasFDerivAt (TR.chartLead Φ (fun _ : ℂ => J) q) _ (t, CR.rep η q) := hA'
  rw [hC''.fderiv, hA''.fderiv]
  refine Eq.trans ?_ (congrArg (· + B.poleField Φ c r s q)
    (Transverse.operator_chartRep Φ J (CR.rep η) (CR.rep ζ) hqs)).symm
  simp only [Transverse.chartPotential, fderivWithin_of_mem_nhds hn, add_apply,
    ContinuousLinearMap.comp_apply, hL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.apply_apply, TR.chartLead]
  abel

/-- Without a pole the equation is that of a disc. -/
theorem stripMap_zero (η : StripSections d p) :
    TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) (0, η) =
      equation (p := p) Φ (fun _ => J) η := by
  classical
  have h : ∀ q z, TR.jetExpr (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) q (0, z) =
      TR.jetExpr (Continuation.familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => fun _ => J)
        (Continuation.familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => fun _ => J) q (0, z) :=
    fun q z => congrArg (z.2.1 + GLUB.chartA Φ J (q, z.1) z.2.2 + ·)
      ((congrArg (GLUB.chartB Φ J (q, z.1) + ·) (by simp [poleField])).trans (add_zero _))
  exact dite_congr (by simp only [h]) (fun _ => by simp only [h]) fun _ => rfl

/-- Without a pole the linearised equation along the sections is that of a disc. -/
theorem fderiv_stripMap_zero [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) {η : StripSections d p}
    (hη : ∃ r' < ρ, ∀ q, ‖CR.rep η q‖ ≤ r') (ζ : StripSections d p) :
    fderiv ℝ (TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r)) (0, η) (0, ζ) =
      fderiv ℝ (equation (p := p) Φ fun _ => J) η ζ := by
  obtain ⟨R', hab⟩ := h.exists_isStripCoeff hT hJ
  have h1 := (((TR.contDiffOn_stripMap hp hp' hab).contDiffAt ((TR.isOpen_stripDomain hp hp'
    isOpen_univ ρ).mem_nhds (show ((0 : ℂ), η) ∈ TR.stripDomain univ ρ from
      ⟨mem_univ _, hη⟩))).differentiableAt (by simp)).hasFDerivAt.comp η
        (hasFDerivAt_prodMk_right (0 : ℂ) η)
  rw [(h1.congr_of_eventuallyEq (.of_forall fun η => (stripMap_zero η).symm)).fderiv]
  rfl

/-- The equation in the coordinates of the blow-down, for a jet of first order. -/
theorem fderiv_toFun_jet (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) {q : ℝ × ℝ}
    (hq : StripRep.distFrom c q ≤ 3 * r) {w : Fin d → ℂ} (hw : w ∈ ball (0 : Fin d → ℂ) ρ)
    (v v' : Fin d → ℂ) :
    fderiv ℝ (fun a => B.toFun (Φ a)) (q, w) ((1, 0), v) +
      Complex.I • fderiv ℝ (fun a => B.toFun (Φ a)) (q, w) ((0, 1), v') =
    fderiv ℝ (fun a => B.toFun (Φ a)) (q, w)
      (0, v + GLUB.chartA Φ J (q, w) v' + GLUB.chartB Φ J (q, w)) := by
  set L : ℝ × ℝ →L[ℝ] Fin d → ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v' with hL
  have h1 : HasFDerivAt (fun q' => w + L (q' - q)) L q :=
    (L.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const q)).const_add w
  have h2 := (h.toFun_equation h1.differentiableAt hq (by simpa using hw) 0).2
  have h3 : HasFDerivAt (fun a => B.toFun (Φ a)) (fderiv ℝ (fun a => B.toFun (Φ a)) (q, w))
      (q, w + L (q - q)) := by
    simpa using ((h.contDiffAt_toFun hq hw).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun q' => B.toFun (Φ (q', w + L (q' - q)))) _ q :=
    h3.comp (f := fun q' => (q', w + L (q' - q))) (g := fun a => B.toFun (Φ a)) q
      ((hasFDerivAt_id q).prodMk h1)
  simp only [mul_zero, zero_smul, add_zero, h4.fderiv, h1.fderiv, sub_self, map_zero] at h2
  have h5 : B.poleZero Φ c r q (0, w) = GLUB.chartB Φ J (q, w) := by simp [poleZero, poleField]
  simpa [hL, h5, fibreForm] using h2

/-- **The linearised equation in the coordinates of the blow-down**, along a section that solves the
equation of a disc with a pole. -/
theorem fderiv_variation [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) (hJ : IsTamedPath Tα Tβ J) {t : ℂ}
    {η ζ : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} (hq : StripRep.distFrom c q < 3 * r)
    (hη : ∀ q, η q ∈ ball (0 : Fin d → ℂ) ρ) (hηs : DifferentiableAt ℝ η q)
    (heq : fderiv ℝ η q (1, 0) + GLUB.chartA Φ J (q, η q) (fderiv ℝ η q (0, 1)) +
      B.poleZero Φ c r q (t, η q) = 0) (hζ : DifferentiableAt ℝ ζ q) :
    fderiv ℝ (variation B.toFun (memberRep Φ (fun _ => J) η) ζ) q (1, 0) +
        Complex.I • fderiv ℝ (variation B.toFun (memberRep Φ (fun _ => J) η) ζ) q (0, 1) =
      variation B.toFun (memberRep Φ (fun _ => J) η)
        ((memberRep Φ (fun _ => J) η).operator J ζ) q := by
  set G : (ℝ × ℝ) × (Fin d → ℂ) → F := fun a => B.toFun (Φ a) with hG
  have hv : ∀ (ξ : ℝ × ℝ → Fin d → ℂ) (q' : ℝ × ℝ), StripRep.distFrom c q' ≤ 3 * r →
      variation B.toFun (memberRep Φ (fun _ => J) η) ξ q' = fderiv ℝ G (q', η q') (0, ξ q') :=
    fun ξ q' h1 => (DFunLike.congr_fun (h.fibreForm_eq h1 (hη q')) (ξ q')).symm
  have hs : ContDiffAt ℝ ∞ G (q, η q) := h.contDiffAt_toFun hq.le (hη q)
  obtain ⟨D, hD⟩ : ∃ D, HasFDerivAt (fderiv ℝ G) D (q, η q) :=
    ⟨_, ((hs.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      (by simp)).hasFDerivAt⟩
  have hsym : ∀ a b, D a b = D b a := fun a b => by
    rw [← hD.fderiv]
    exact ContDiffAt.isSymmSndFDerivAt hs (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) a b
  have hV : HasFDerivAt (variation B.toFun (memberRep Φ (fun _ => J) η) ζ) _ q :=
    (((hD.comp (f := fun q' => (q', η q')) q ((hasFDerivAt_id q).prodMk hηs.hasFDerivAt)).clm_apply
      ((hasFDerivAt_const (0 : ℝ × ℝ) q).prodMk hζ.hasFDerivAt)).congr_of_eventuallyEq (by
        filter_upwards [(continuous_distFrom c).continuousAt.eventually_lt continuousAt_const hq]
          with q' hq' using hv ζ q' hq'.le))
  -- the derivative along the fibre
  have hqs := TR.openStrip_subset_strip (h.mem_openStrip hq.le)
  obtain ⟨hA, hB, -, -⟩ := Transverse.contDiffOn_chartPotential h.toIsDiscChart hJ.1
  have hA' := (TR.differentiableAt_slice (f := fun q w => GLUB.chartA Φ J (q, w)) isOpen_ball hA hqs
    (hη q)).hasFDerivAt
  have hB' := (TR.differentiableAt_slice (f := fun q w => GLUB.chartB Φ J (q, w)) isOpen_ball hB hqs
    (hη q)).hasFDerivAt
  have hfib : HasFDerivAt (fun w => fderiv ℝ G (q, w)) _ (η q) :=
    hD.comp (f := fun w => (q, w)) (η q) (hasFDerivAt_prodMk_right q (η q))
  set v := fderiv ℝ η q (1, 0) with hv1
  set v' := fderiv ℝ η q (0, 1) with hv2
  have h1 := (hfib.clm_apply (hasFDerivAt_const ((1, 0), v) (η q))).add
    ((hfib.clm_apply (hasFDerivAt_const ((0, 1), v') (η q))).const_smul Complex.I)
  have h2 := hfib.clm_apply ((hasFDerivAt_const (0 : ℝ × ℝ) (η q)).prodMk
    (((hA'.clm_apply (hasFDerivAt_const v' (η q))).const_add v).add hB'))
  have h3 := DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds (hη q)] with w hw using
      h.fderiv_toFun_jet hq.le hw v v'))) (ζ q)
  have h4 : D (0, ζ q) (0, v + GLUB.chartA Φ J (q, η q) v' + GLUB.chartB Φ J (q, η q)) = 0 := by
    rw [show v + GLUB.chartA Φ J (q, η q) v' + GLUB.chartB Φ J (q, η q) =
      -B.poleField Φ c r t q from eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).trans heq)]
    by_cases hr : StripRep.distFrom c q < r ∨ 2 * r < StripRep.distFrom c q
    · rw [poleField_eq_zero h.pos hr, neg_zero]
      exact map_zero _
    · push Not at hr
      have h5 := (hfib.clm_apply (hasFDerivAt_const ((0 : ℝ × ℝ), -B.poleField Φ c r t q)
        (η q))).unique ((hasFDerivAt_const (B.fibreForm Φ (q, 0) (-B.poleField Φ c r t q))
          (η q)).congr_of_eventuallyEq (by
            filter_upwards [isOpen_ball.mem_nhds (hη q)] with w hw using
              DFunLike.congr_fun (h.fibreForm_eq_zero_section hr.1 hr.2 hw) _))
      simpa using DFunLike.congr_fun h5 (ζ q)
  have hadd : ∀ (e e' : ℝ × ℝ) (a b : Fin d → ℂ), fderiv ℝ G (q, η q) (e + e', a + b) =
      fderiv ℝ G (q, η q) (e, a) + fderiv ℝ G (q, η q) (e', b) := fun e e' a b =>
    map_add (fderiv ℝ G (q, η q)) (e, a) (e', b)
  have h5 : ∀ a b : Fin d → ℂ, fderiv ℝ G (q, η q) (0, a) + Complex.I • fderiv ℝ G (q, η q) (0, b) =
      fderiv ℝ G (q, η q) (0, a + GLUB.chartA Φ J (q, η q) b) := fun a b => by
    have h6 := h.fderiv_toFun_jet hq.le (hη q) a b
    have h7 := h.fderiv_toFun_jet hq.le (hη q) 0 0
    have h8 := hadd 0 0 (a + GLUB.chartA Φ J (q, η q) b) (GLUB.chartB Φ J (q, η q))
    have h9 := hadd (1, 0) 0 0 a
    have h10 := hadd (0, 1) 0 0 b
    simp only [add_zero, zero_add, map_zero] at h7 h8 h9 h10
    linear_combination (norm := module) h6 - h7 + h8 - h9 - Complex.I • h10
  have hn : HeegaardFloer.strip ∈ 𝓝 q := mem_of_superset
    (isOpen_openStrip.mem_nhds (h.mem_openStrip hq.le)) TR.openStrip_subset_strip
  have h6 : Transverse.chartPotential Φ J η q (ζ q) =
      fderiv ℝ (fun w => GLUB.chartA Φ J (q, w)) (η q) (ζ q) v' +
        fderiv ℝ (fun w => GLUB.chartB Φ J (q, w)) (η q) (ζ q) := by
    simp only [Transverse.chartPotential, fderivWithin_of_mem_nhds hn]
    rfl
  rw [hV.fderiv, hv _ q hq.le, show (memberRep Φ (fun _ => J) η).operator J ζ q = _ from
    Transverse.operator_chartRep Φ J η ζ hqs, fderivWithin_of_mem_nhds hn, h6]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.inr_apply, zero_apply, map_zero, zero_add,
    Function.comp_apply, ContinuousLinearMap.id_apply, Pi.add_apply, h4, add_zero] at h3 ⊢
  have h7 := hadd 0 0 (fderiv ℝ ζ q (1, 0) + GLUB.chartA Φ J (q, η q) (fderiv ℝ ζ q (0, 1)))
    (fderiv ℝ (fun w => GLUB.chartA Φ J (q, w)) (η q) (ζ q) v' +
        fderiv ℝ (fun w => GLUB.chartB Φ J (q, w)) (η q) (ζ q))
  rw [add_zero] at h7
  rw [h7, ← h5, ← h3, hsym _ (0, ζ q), hsym _ (0, ζ q), smul_add]
  abel

end BlowDown.IsHitChart

end SeidelSmith
