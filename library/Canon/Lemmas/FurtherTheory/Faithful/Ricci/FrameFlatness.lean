/-
The curvature of a connection frame along coordinate vectors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ConjugateClosed
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.KernelForm
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.MatrixFormula

/-!
# The one-form of the Cauchy kernel along conjugate directions

The connection forms of a family of irreducible representations along two coordinate vectors have no
curvature.  So the one-form of the Cauchy kernel, whose component of type `(0, 1)` is the integral
of the constant term of the kernel, is closed along the conjugate directions.

## Main definition

* `FurtherTheory.Faithful.IsConnectionFrame.holCurvature`: the curvature.

## Main results

* `FurtherTheory.Faithful.IsConnectionFrame.holCurvature_eq_zero`: it vanishes.
* `FurtherTheory.Faithful.IsConnectionFrame.dBar_kernelForm_symm`: the one-form.
-/

open Complex MeasureTheory Set Filter Topology
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups InnerProduct Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful.IsConnectionFrame

variable {g n m : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {F : (Fin m → ℂ) → IrreducibleRep g n d} {U : Set (Fin m → ℂ)}
  {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ}

variable (B) in
/-- The curvature of the connection forms along two coordinate vectors. -/
def holCurvature (i a : Fin m) (p : (Fin m → ℂ) × ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  cderiv (paramVector (holVector (Pi.single i 1))) (B a) p -
    cderiv (paramVector (holVector (Pi.single a 1))) (B i) p - (B i p * B a p - B a p * B i p)

variable (hB : IsConnectionFrame h F U B) (i a : Fin m) {s : Fin m → ℂ} {z : ℂ}

include hB

/-- The curvature along coordinate vectors is smooth. -/
theorem contDiffAt_holCurvature {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (holCurvature B i a) p := by
  have h1 := hB.contDiffAt a hp
  have h2 := hB.contDiffAt i hp
  exact ((contDiffAt_cderiv h1).sub (contDiffAt_cderiv h2)).sub ((h2.mul h1).sub (h1.mul h2))

/-- The derivatives of the curvature along the surface. -/
theorem cderiv_holCurvature {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    cderiv (barVector _) (holCurvature B i a) p = 0 ∧
      cderiv (conjVector (barVector _)) (holCurvature B i a) p =
        cderiv (paramVector (holVector (Pi.single i 1))) (form B a) p -
          (B i p * form B a p - form B a p * B i p) -
        (cderiv (paramVector (holVector (Pi.single a 1))) (form B i) p -
          (B a p * form B i p - form B i p * B a p)) := by
  have t : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 := hB.contDiffAt a hp
  have h2 := hB.contDiffAt i hp
  have key : ∀ ζ, cderiv ζ (holCurvature B i a) p =
      cderiv (paramVector (holVector (Pi.single i 1))) (cderiv ζ (B a)) p -
        cderiv (paramVector (holVector (Pi.single a 1))) (cderiv ζ (B i)) p -
          (cderiv ζ (B i) p * B a p + B i p * cderiv ζ (B a) p -
            (cderiv ζ (B a) p * B i p + B a p * cderiv ζ (B i) p)) := fun ζ => by
    unfold holCurvature
    rw [cderiv_sub (((contDiffAt_cderiv h1).sub (contDiffAt_cderiv h2)).differentiableAt t)
        (((h2.mul h1).sub (h1.mul h2)).differentiableAt t),
      cderiv_sub ((contDiffAt_cderiv h1).differentiableAt t)
        ((contDiffAt_cderiv h2).differentiableAt t),
      cderiv_sub ((h2.mul h1).differentiableAt t) ((h1.mul h2).differentiableAt t),
      cderiv_mul (h1.differentiableAt t) (h2.differentiableAt t),
      cderiv_mul (h2.differentiableAt t) (h1.differentiableAt t), cderiv_comm h1, cderiv_comm h2]
  have hn := (hB.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds hp
  refine ⟨?_, ?_⟩
  · rw [key, cderiv_congr (eventually_of_mem hn fun q hq => hB.cderiv_barVector_eq a hq),
      cderiv_congr (eventually_of_mem hn fun q hq => hB.cderiv_barVector_eq i hq),
      hB.cderiv_barVector_eq a hp, hB.cderiv_barVector_eq i hp, cderiv_const, cderiv_const]
    simp
  · rw [key]
    change _ - _ - (form B i p * B a p + B i p * form B a p -
      (form B a p * B i p + B a p * form B i p)) = _
    unfold form
    abel

/-- The curvature along coordinate vectors as an operator. -/
theorem curvature_bracketCLM_hol (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    curvature (holVector (Pi.single i 1)) (holVector (Pi.single a 1))
      (fun t => bracketCLM n (B i (t, z))) (fun t => bracketCLM n (B a (t, z))) s =
        bracketCLM n (holCurvature B i a (s, z)) := by
  have h1 := fun a => (hB.contDiffAt a
    (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)).differentiableAt (by simp)
  rw [curvature, cderiv_clm _ (hB.differentiableAt_slice a hs hz),
    cderiv_clm _ (hB.differentiableAt_slice i hs hz), holCurvature, cderiv_paramVector (h1 a),
    cderiv_paramVector (h1 i), map_sub, map_sub, bracketCLM_sub_mul]
  abel

/-- The curvature along coordinate vectors has trace zero. -/
theorem trace_holCurvature {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    (holCurvature B i a p).trace = 0 := by
  rw [holCurvature, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm,
    sub_self, hB.trace_cderiv a hp, hB.trace_cderiv i hp, sub_zero, sub_zero]

/-- The curvature along coordinate vectors is a twisted function. -/
theorem holCurvature_moebius {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hs : s ∈ U) (w : FreeGroup (Fin g × Fin 2)) (hz : z ∈ upperHalfPlaneSet) :
    holCurvature B i a (s, moebius (ι (PresentedGroup.mk _ w)) z) =
      (F s).holonomy w * holCurvature B i a (s, z) * star ((F s).holonomy w) := by
  have hz' := moebius_mem (ι (PresentedGroup.mk _ w)) hz
  have hd : ∀ (i : Fin m), ∀ z ∈ upperHalfPlaneSet,
      DifferentiableAt ℝ (fun t => bracketCLM n (B i (t, z))) s := fun i z hz =>
    ((bracketCLM n).restrictScalars ℝ).differentiableAt.comp s (hB.differentiableAt_slice i hs hz)
  have hU := hB.isOpen.mem_nhds hs
  have key := curvature_comp_frame
    ((hB.isSmoothFamilyAt s hs).contDiffAt_repMap (PresentedGroup.mk _ w)) (hd i z hz)
    (hd a z hz) (hd i _ hz') (hd a _ hz')
    (eventually_of_mem hU fun t ht => hB.conn_moebius hι i ht _ z hz)
    (eventually_of_mem hU fun t ht => hB.conn_moebius hι a ht _ z hz)
  rw [hB.curvature_bracketCLM_hol i a hs hz', hB.curvature_bracketCLM_hol i a hs hz,
    ← bracketCLM_comp_repMap] at key
  refine eq_of_bracketCLM_eq ?_ ?_
  · have h1 := congrArg (fun f => f ∘L (repMap (fun r => adjointRep (F r))
      (PresentedGroup.mk _ w) s)†) key
    simp only [ContinuousLinearMap.comp_assoc, repMap_comp_adjoint] at h1
    exact h1
  · rw [hB.trace_holCurvature i a ⟨hs, hz'⟩, Matrix.trace_mul_cycle,
      mul_eq_one_comm.1 ((F s).holonomy_mul_star w), one_mul,
      hB.trace_holCurvature i a ⟨hs, hz⟩]

/-- **The curvature along coordinate vectors vanishes.** -/
theorem holCurvature_eq_zero {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact ι)
    (hg : 2 ≤ g) (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) : holCurvature B i a (s, z) = 0 := by
  have hsm : ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (fun w => holCurvature B i a (s, w)) z :=
    fun z hz => ContDiffAt.comp (g := holCurvature B i a) (f := fun w => (s, w)) z
      (hB.contDiffAt_holCurvature i a ⟨hs, hz⟩) (by fun_prop)
  have hb : ∀ z ∈ upperHalfPlaneSet, dzbar (fun w => holCurvature B i a (s, w)) z = 0 :=
    fun z hz => (cderiv_barVector ((hB.contDiffAt_holCurvature i a
      (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)).differentiableAt (by simp))).symm.trans
        (hB.cderiv_holCurvature i a ⟨hs, hz⟩).1
  let T : Matrix (Fin n) (Fin n) ℂ →L[ℂ] MatrixVec n :=
    LinearMap.toContinuousLinearMap toVec.toLinearMap
  have key := traceFreeCLM_eq_zero (ρ := F s) hg hp fun γ => apply_eq_of_dz_dzbar_eq_zero
    (R := adjointRep (F s)) hp (u := fun w => T (holCurvature B i a (s, w))) (fun γ w hw => ?_)
    (fun w hw => ((T.restrictScalars ℝ).contDiff.contDiffAt.comp w (hsm w hw)).contDiffWithinAt)
    (fun w hw => ?_) γ hz
  · have e : traceFreeCLM n (toVec (holCurvature B i a (s, z))) = 0 := key
    rw [traceFreeCLM_toVec, hB.trace_holCurvature i a ⟨hs, hz⟩, zero_div, zero_smul, sub_zero] at e
    exact toVec.map_eq_zero_iff.1 e
  · obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
    exact (congrArg toVec (hB.holCurvature_moebius i a hι hs v hw)).trans (adjointRep_mk _ _ _).symm
  · have e : dzbar (fun w => T (holCurvature B i a (s, w))) =ᶠ[𝓝 w] fun _ => 0 :=
      eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hw) fun u hu =>
        (dz_clm T ((hsm u hu).differentiableAt (by simp))).2.trans (by rw [hb u hu, map_zero])
    rw [(dz_congr e).1]
    simp [dz]

/-- The derivatives of the forms of the frame along coordinate vectors are symmetric. -/
theorem cderiv_form_symm {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact ι)
    (hg : 2 ≤ g) (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    cderiv (paramVector (holVector (Pi.single i 1))) (form B a) (s, z) -
        (B i (s, z) * form B a (s, z) - form B a (s, z) * B i (s, z)) =
      cderiv (paramVector (holVector (Pi.single a 1))) (form B i) (s, z) -
        (B a (s, z) * form B i (s, z) - form B i (s, z) * B a (s, z)) := by
  have hsz : (s, z) ∈ U ×ˢ upperHalfPlaneSet := ⟨hs, hz⟩
  rw [← sub_eq_zero, ← (hB.cderiv_holCurvature i a hsz).2, cderiv_congr (eventually_of_mem
    ((hB.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds hsz) fun q hq =>
      hB.holCurvature_eq_zero i a hι hp hg hq.1 hq.2), cderiv_const]

/-- **The one-form of the Cauchy kernel is closed along the conjugate directions.** -/
theorem dBar_kernelForm_symm {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact ι)
    (hg : 2 ≤ g) {χ : ℂ → ℝ} (hχ : IsCutoff ι χ)
    {N : (Fin m → ℂ) → ℂ → ℂ → MatrixVec n →L[ℂ] MatrixVec n}
    (hN : (hB.formFrame hι).IsPoleKernel χ N) (hs : s ∈ U) :
    dBar (Pi.single i 1) (fun r => kernelForm χ (fun z => N r z z) fun z => form B a (r, z)) s =
      dBar (Pi.single a 1)
        (fun r => kernelForm χ (fun z => N r z z) fun z => form B i (r, z)) s := by
  have hoff : ∀ z ∉ upperHalfPlaneSet, χ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => hz (hχ.tsupport_subset hm)
  have e1 : ∀ i a, dBar (Pi.single i 1)
      (fun r => kernelForm χ (fun z => N r z z) fun z => form B a (r, z)) s =
        cderiv (conjVector (holVector (Pi.single i 1))) (fun r => ∫ z, χ z • traceCLM (MatrixVec n)
          (N r z z ∘L ((hB.formFrame hι).variation a (r, z))†)) s := fun i a => by
    rw [← (cderiv_holVector _ _ _).2]
    refine cderiv_congr (eventually_of_mem (hB.isOpen.mem_nhds hs) fun r hr =>
      integral_congr_ae (Eventually.of_forall fun z => ?_))
    by_cases hz : z ∈ upperHalfPlaneSet
    · beta_reduce
      rw [hB.variation_formFrame hι a hr hz, bracketCLM_adjoint]
    · simp [hoff z hz]
  have hflat : ∀ i a, ∀ z ∈ upperHalfPlaneSet,
      cderiv (paramVector (conjVector (holVector (Pi.single i 1))))
          (fun p => ((hB.formFrame hι).variation a p)†) (s, z) +
        ((hB.formFrame hι).variation a (s, z))† ∘L (hB.formFrame hι).connBar i (s, z) -
          (hB.formFrame hι).connBar i (s, z) ∘L ((hB.formFrame hι).variation a (s, z))† =
      bracketCLM n (star (cderiv (paramVector (holVector (Pi.single i 1))) (form B a) (s, z) -
        (B i (s, z) * form B a (s, z) - form B a (s, z) * B i (s, z)))) := fun i a z hz => by
    have hsz : (s, z) ∈ U ×ˢ upperHalfPlaneSet := ⟨hs, hz⟩
    have hd := (hB.contDiffAt_form a hsz).differentiableAt (by simp)
    have e2 : (hB.formFrame hι).connBar i (s, z) = -bracketCLM n (star (B i (s, z))) :=
      congrArg Neg.neg (bracketCLM_adjoint (B i (s, z)))
    have e3 : cderiv (paramVector (conjVector (holVector (Pi.single i 1))))
        (fun p => ((hB.formFrame hι).variation a p)†) (s, z) =
          bracketCLM n
            (star (cderiv (paramVector (holVector (Pi.single i 1))) (form B a) (s, z))) := by
      have hds : DifferentiableAt ℝ (fun p => star (form B a p)) (s, z) :=
        (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).differentiableAt.comp _ hd
      refine (cderiv_congr (g := fun p => bracketCLM n (star (form B a p))) (eventually_of_mem
        ((hB.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds hsz) fun p hp =>
          (congrArg (fun A => A†) (hB.variation_formFrame hι a hp.1 hp.2)).trans
            (bracketCLM_adjoint _))).trans ((cderiv_clm (bracketCLM n) hds).trans ?_)
      rw [cderiv_star hd, conjVector_paramVector, conjVector_conjVector]
    rw [e2, e3, hB.variation_formFrame hι a hs hz, bracketCLM_adjoint, star_sub, star_sub, star_mul,
      star_mul, map_sub, bracketCLM_sub_mul]
    simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp]
    abel
  rw [e1, e1]
  exact hN.cderiv_bar_integral_trace i a hp (fun γ z hz => eq_one_of_moebius_eq_self hp
    (fun _ => isOfFinOrder_relatorGroup hg) hz) hχ hs fun z hz =>
      (hflat i a z hz).trans ((congrArg (fun A => bracketCLM n (star A))
        (hB.cderiv_form_symm i a hι hp hg hs hz)).trans (hflat a i z hz).symm)

end FurtherTheory.Faithful.IsConnectionFrame
