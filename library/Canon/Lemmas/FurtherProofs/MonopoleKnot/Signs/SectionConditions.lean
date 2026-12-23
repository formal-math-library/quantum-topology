/-
The conditions on variations which the derivative of a section gives.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.ContinuousDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GivenBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TimeConditions

/-!
# The conditions of a section

The derivative at time zero of an equivariant function is a condition with complex values on the
solutions of the linearised equations along a trajectory.  If the trajectory has dimension two and
the function is a cut function with a zero at time zero, the two real parts of the condition make
the linearised equations invertible, and they give the borders which the section of the function
orients.

## Main definitions

* `SliceDatum.realParts`: the two real parts of a condition.
* `SliceDatum.sectionOperator`: the linearised equations with the two real conditions.

## Main results

* `SliceDatum.isInvertible_sectionOperator`: the equations with the conditions are invertible.
* `SliceDatum.separatesVariations_realParts`: the conditions separate the variations modulo gauge.
* `SliceDatum.isGivenAt_realParts_iff`: the borders which they give are those of the section.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold MeasureTheory UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Let `k` conditions take all values on the kernel of an operator onto of index `k`.  Then they
vanish on no vector of the kernel. -/
private theorem eq_zero_of_forall_exists {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {L : E →L[ℝ] F} (hL : L.IsFredholm)
    (hs : Function.Surjective L) (hi : L.toLinearMap.index = k) {ℓ : E →L[ℝ] Fin k → ℝ}
    (h : ∀ a, ∃ x, L x = 0 ∧ ℓ x = a) (x : E) (hx : L x = 0) (hx' : ℓ x = 0) : x = 0 := by
  have := hL.finite_ker
  rw [LinearMap.index_of_surjective hs, Nat.cast_inj] at hi
  have h1 : Function.Surjective (ℓ.toLinearMap.domRestrict (LinearMap.ker L.toLinearMap)) :=
    fun a => (h a).elim fun x hx => ⟨⟨x, hx.1⟩, hx.2⟩
  have h2 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hi.trans (Module.finrank_fin_fun ℝ).symm)).2 h1
  exact congrArg Subtype.val (@h2 ⟨x, hx⟩ 0 (hx'.trans (map_zero _).symm))

/-- Multiples of two complex numbers have the same orientation. -/
theorem im_conj_mul_mul (c a b : ℂ) :
    (conj (c * a) * (c * b)).im = ‖c‖ ^ 2 * (conj a * b).im := by
  rw [map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    Complex.im_ofReal_mul]

namespace SliceDatum

variable {D : SliceDatum}

/-- The real and the imaginary part of a condition. -/
def realParts (Λ : Completion (SmoothSection D.pairs) →L[ℝ] ℂ) :
    Completion (SmoothSection D.pairs) →L[ℝ] Fin 2 → ℝ :=
  .pi ![Complex.reCLM ∘L Λ, Complex.imCLM ∘L Λ]

/-- The orientation of the two real parts. -/
theorem det_realParts (Λ : Completion (SmoothSection D.pairs) →L[ℝ] ℂ)
    (v : Fin 2 → Completion (SmoothSection D.pairs)) :
    (Matrix.of fun i j => realParts Λ (v j) i).det = (conj (Λ (v 0)) * Λ (v 1)).im := by
  rw [Matrix.det_fin_two]
  simp [realParts]
  ring

/-- Conditions which are multiples have the same orientation. -/
theorem det_realParts_eq_mul {Λ Λ' : Completion (SmoothSection D.pairs) →L[ℝ] ℂ}
    {v v' : Fin 2 → Completion (SmoothSection D.pairs)} {c : ℂ} (h : ∀ j, Λ' (v' j) = c * Λ (v j)) :
    (Matrix.of fun i j => realParts Λ' (v' j) i).det =
      ‖c‖ ^ 2 * (Matrix.of fun i j => realParts Λ (v j) i).det := by
  rw [det_realParts, det_realParts, h, h, im_conj_mul_mul]

/-- Where a condition vanishes, its real parts do. -/
theorem realParts_eq_zero {Λ : Completion (SmoothSection D.pairs) →L[ℝ] ℂ}
    {v : Completion (SmoothSection D.pairs)} (h : Λ v = 0) : realParts Λ v = 0 := by
  funext i
  fin_cases i <;> simp [realParts, h]

variable {χ : (D.Slice → ℂ) → ℂ} {τ f g : MonopoleFloer.Field D.Slice → ℂ} {p : D.Slice} {m : ℤ}
  {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
  {Λ : Completion (SmoothSection D.pairs) →L[ℝ] ℂ}

/-- The derivative along a smooth field over the cylinder. -/
theorem IsDerivAt.apply_atTime {x : MonopoleFloer.Field D.Slice} (hΛ : D.IsDerivAt f x Λ)
    {J : D.spinc.pairs.jets} {c : ℝ → D.Slice → ℝ} {κ : ℝ → MonopoleFloer.Field D.Slice}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ))) (t : ℝ) :
    Λ (D.atTime t J) = deriv (fun s : ℝ => f (x + s • κ t)) 0 := by
  have hs := isSmooth_path.1 hJ.isSmooth
  let v : FrameFields D.isLocalFrameOn SpinorPair := .mk _ (extendedSection (c t, κ t))
    (contMDiff_extendedSection ⟨hs.1.comp (contMDiff_const.prodMk contMDiff_id),
      isSmoothField_slice hs.2 t⟩)
  have hv : extendedSection.symm ⇑v = (c t, κ t) := extendedSection.symm_apply_apply _
  rw [atTime_eq hJ hv, hΛ, hv]

/-- The derivative of a function along a field which is a variation up to gauge. -/
private theorem atTime_eq_deriv (hf : D.IsEquivariantFunction χ f) (hx : IsSmoothField x)
    (h0 : f x = 0) (hΛ : D.IsDerivAt f x Λ) {J : D.spinc.pairs.jets} {c : ℝ → D.Slice → ℝ}
    {κ : ℝ → MonopoleFloer.Field D.Slice} (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ)))
    {w : MonopoleFloer.Field D.Slice} {F : D.Slice → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (hw : w = κ 0 + orbitDirection D.isLocalFrameOn D.field x F) :
    Λ (D.atTime 0 J) = deriv (fun s : ℝ => f (x + s • w)) 0 := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  rw [hΛ.apply_atTime hJ, hw, deriv_add_of_contDiff hf.contDiff hx
    (isSmoothField_slice (isSmooth_path.1 hJ.isSmooth).2 0) (isSmoothField_orbitDirection hF hn hx),
    hf.deriv_orbitDirection hx h0 hF, add_zero]

/-- The derivative on the elements of a kernel. -/
private theorem exists_atTime_eq_deriv (hf : D.IsEquivariantFunction χ f) (hz : IsSmoothField (z 0))
    (h0 : f (z 0) = 0) (hΛ : D.IsDerivAt f (z 0) Λ)
    {A : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    {w : ℝ → MonopoleFloer.Field D.Slice}
    (h : ∃ (J : D.spinc.pairs.jets) (c : ℝ → D.Slice → ℝ) (κ : ℝ → MonopoleFloer.Field D.Slice)
      (F : ℝ → D.Slice → ℝ), FarTopology.InstantonClosed.IsSmoothFamily F ∧
        D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ)) ∧ A J = 0 ∧
          ∀ t, w t = κ t + orbitDirection D.isLocalFrameOn D.field (z t) (F t)) :
    ∃ J, A J = 0 ∧ Λ (D.atTime 0 J) = deriv (fun s : ℝ => f (z 0 + s • w 0)) 0 := by
  obtain ⟨J, c, κ, F, hF, hJ, hJ0, hwκ⟩ := h
  exact ⟨J, hJ0, atTime_eq_deriv hf hz h0 hΛ hJ (FarTopology.InstantonClosed.contMDiff_slice hF 0)
    (hwκ 0)⟩

/-- **The derivative takes all values** on the solutions along a trajectory. -/
private theorem exists_atTime_eq (hD : D.IsRegular) (h : D.IsCutFunction f g m)
    (hf : D.IsEquivariantFunction χ f) (hx : D.IsGenerator x) (hy : D.IsGenerator y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (hm : D.flow x y ≤ m)
    (h0 : f (z 0) = 0) (hΛ : D.IsDerivAt f (z 0) Λ) (a : ℂ) :
    ∃ J, D.operator (D.pathEquiv (0, z)) J = 0 ∧ Λ (D.atTime 0 J) = a := by
  obtain ⟨w, hw, hw0, rfl⟩ := h.exists_deriv_eq a hx hy hz hm h0
  exact exists_atTime_eq_deriv (A := D.operator (D.pathEquiv (0, z))) hf
    (isSmoothField_slice hz.smooth 0) h0 hΛ
      (exists_operator_eq_zero hD.hasRegularLines hx hy hz hw hw0)

/-- The linearised equations along a path with the two real conditions. -/
abbrev sectionOperator (z : ℝ → MonopoleFloer.Field D.Slice)
    (Λ : Completion (SmoothSection D.pairs) →L[ℝ] ℂ) : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin 2 → ℝ) :=
  withForms (D.operator (D.pathEquiv (0, z))) (realParts Λ ∘L D.atTime 0)

section Conditions

variable (hD : D.IsRegular) (h : D.IsCutFunction f g m) (hf : D.IsEquivariantFunction χ f)
  (hx : D.IsGenerator x) (hy : D.IsGenerator y)
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (hm : 2 ≤ m)
  (h2 : D.flow x y = 2) (h0 : f (z 0) = 0) (hΛ : D.IsDerivAt f (z 0) Λ)

include hD h hf hx hy hz hm h2 h0 hΛ

/-- **The derivative vanishes on no solution** along a trajectory of dimension two. -/
private theorem eq_zero_of_realParts (J : D.spinc.pairs.jets)
    (hJ : D.operator (D.pathEquiv (0, z)) J = 0) (hJ' : realParts Λ (D.atTime 0 J) = 0) :
    J = 0 := by
  have hx' := hD.isNondegenerate hx.1
  have hy' := hD.isNondegenerate hy.1
  have h1 := isFredholm_operator hx' hy' (isAsymptotic_flowLine hz hx' hy')
  refine eq_zero_of_forall_exists h1.1 (surjective_operator hz hx hy hD.hasRegularLines)
    (h1.2.trans h2) (ℓ := realParts Λ ∘L D.atTime 0) (fun a => ?_) J hJ hJ'
  refine (exists_atTime_eq hD h hf hx hy hz (h2.trans_le hm) h0 hΛ ⟨a 0, a 1⟩).imp fun J hJ =>
    ⟨hJ.1, ?_⟩
  funext i
  fin_cases i <;> simp [realParts, hJ.2]

/-- **The equations with the two conditions are invertible** along a trajectory of dimension two. -/
theorem isInvertible_sectionOperator : (sectionOperator z Λ).IsInvertible :=
  isInvertible_withForms hD.hasRegularLines hx hy hz
    (eq_zero_of_realParts hD h hf hx hy hz hm h2 h0 hΛ) h2

/-- **The derivative separates the variations** along a trajectory of dimension two modulo gauge. -/
theorem separatesVariations_realParts :
    SeparatesVariations D.isLocalFrameOn D.field D.perturbation x y z 0 fun v =>
      realParts Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)) :=
  separatesVariations hD.hasRegularLines hx hy hz
    (eq_zero_of_realParts hD h hf hx hy hz hm h2 h0 hΛ) fun v g hg hv => realParts_eq_zero (by
      rw [hΛ, hv, hf.deriv_orbitDirection (isSmoothField_slice hz.smooth 0) h0 hg])

omit hD h hm h2 in
/-- The derivative of a section along a variation of the blow-up is that along the variation of
pairs below it. -/
private theorem sectionDeriv_eq_mul (hτ : D.IsBasepointFactor p χ τ) {w : ExtendedPath D.Slice}
    (hw : IsSmoothField (w 0).2) {v : FrameFields D.isLocalFrameOn SpinorPair}
    (hv : extendedSection (spread D.frame (blowUp D.frame (z 0)) (w 0)) = ⇑v) :
    sectionDeriv (fun c => τ c.blowDown * f c.blowDown) (fun t => blowUp D.frame (z t))
        (fun t => toTangent D.frame (blowUp D.frame (z t)) (w t).2) =
      τ (z 0) * Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)) := by
  obtain ⟨-, hc, -, -, hb⟩ := hz.blowUp_path D.contMDiff_field D.field_ne_zero D.isTame hx.1 hy.1
  have h1 := isTangent_toTangent D.isLocalFrameOn (hc 0) hw
  refine (hτ.sectionDeriv_eq hf (γ := fun t => blowUp D.frame (z t)) (hc 0).1
    ((congrArg f (hb 0)).trans h0) h1.1).trans ?_
  rw [hΛ, ← hv, LinearEquiv.symm_apply_apply]
  simp only [hb]
  rfl

/-- **The borders** which the section orients. -/
theorem isGivenAt_realParts_iff (hτ : D.IsBasepointFactor p χ τ)
    {b : SingularInstanton.Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} :
    D.IsGivenAt z 0 (realParts Λ) (sectionOperator z Λ) b ↔
      IsPlaneBorder D.isLocalFrameOn D.field D.perturbation
        (fun c => τ c.blowDown * f c.blowDown) (fun t => blowUp D.frame (z t)) b ∧ b.m = 0 := by
  obtain ⟨-, hc, -, -, -⟩ := hz.blowUp_path D.contMDiff_field D.field_ne_zero D.isTame hx.1 hy.1
  have h1 {w : Fin 2 → ExtendedPath D.Slice} (hw : ∀ j, w j ∈ weightedPaths D.Slice)
      {v : Fin 2 → FrameFields D.isLocalFrameOn SpinorPair}
      (hv : ∀ j, extendedSection (spread D.frame (blowUp D.frame (z 0)) (w j 0)) = ⇑(v j)) :
      (conj (sectionDeriv (fun c => τ c.blowDown * f c.blowDown) (fun t => blowUp D.frame (z t))
          fun t => toTangent D.frame (blowUp D.frame (z t)) (w 0 t).2) *
        sectionDeriv (fun c => τ c.blowDown * f c.blowDown) (fun t => blowUp D.frame (z t))
          fun t => toTangent D.frame (blowUp D.frame (z t)) (w 1 t).2).im =
        (Matrix.of fun i j => realParts Λ
          (D.sectionEquiv (v j) : Completion (SmoothSection D.pairs)) i).det := by
    rw [det_realParts Λ fun j => (D.sectionEquiv (v j) : Completion (SmoothSection D.pairs)),
      sectionDeriv_eq_mul hf hx hy hz h0 hΛ hτ (isSmoothField_slice (hw 0).2.1 0) (hv 0),
      sectionDeriv_eq_mul hf hx hy hz h0 hΛ hτ (isSmoothField_slice (hw 1).2.1 0) (hv 1),
      im_conj_mul_mul, hτ.norm_eq_one, one_pow, one_mul]
  constructor
  · intro h
    obtain ⟨w, ⟨hn, hw⟩, hw0, v, hv, hv0⟩ := h.exists_isPositiveOn
    exact ⟨⟨h.isFraming, hn, w, hw0, hw, (h1 (fun j => (hw0 j).1) hv).symm ▸ hv0⟩, h.m_eq⟩
  · rintro ⟨⟨hfr, hn, w, hw0, hw, hpos⟩, hb⟩
    have hv (j) : ∃ v : FrameFields D.isLocalFrameOn SpinorPair,
        extendedSection (spread D.frame (blowUp D.frame (z 0)) (w j 0)) = ⇑v :=
      ⟨.mk _ _ (contMDiff_extendedSection ⟨(hw0 j).1.1.comp (contMDiff_const.prodMk contMDiff_id),
        isSmoothField_pushTangent (hc 0).1 (isTangent_toTangent D.isLocalFrameOn (hc 0)
          (isSmoothField_slice (hw0 j).1.2.1 0)).1⟩), rfl⟩
    choose v hv using hv
    exact ⟨rfl, fun J => rfl, isInvertible_sectionOperator hD h hf hx hy hz hm h2 h0 hΛ, hfr, hb, w,
      ⟨hn, hw⟩, hw0, v, hv, h1 (fun j => (hw0 j).1) hv ▸ hpos⟩

end Conditions

end SliceDatum

end FurtherProofs.MonopoleKnot
