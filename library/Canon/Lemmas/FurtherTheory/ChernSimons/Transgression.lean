/-
The transgression form of two connections on the base of their bundle.
-/
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.ChernSimons.Universal.Descent
import Canon.Lemmas.ChernSimons.Universal.FormDescent
import Canon.Lemmas.FurtherTheory.ChernSimons.CylinderStokes
import Canon.Lemmas.FurtherTheory.ChernSimons.SegmentForm
import Canon.Lemmas.Gauge.ChernWeilClosed
import Canon.Lemmas.Geometry.Manifold.ChainFibreIntegral
import Canon.Lemmas.Geometry.Manifold.ChainIntegralFamily
import Canon.Lemmas.Geometry.Manifold.ChainPrism
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Geometry.Manifold.SmoothSingularCycles

/-!
# The transgression form on the base

For two connections `A₀`, `A₁` on a smooth bundle `P → X` the Chern–Weil form of the segment
descends to `ℝ × X`, and its integral along `[0, 1]` is a form on `X` whose pullback to `P` is the
Chern–Simons form of the pair. Over the boundary of a chain it integrates to the difference of the
Chern–Weil forms.

## Main results

* `FurtherTheory.Transgression.exists_segmentBase`: the descended form of the segment.
* `FurtherTheory.Transgression.exists_form`: the form on the base.
* `FurtherTheory.Transgression.chainIntegral_chainBoundary`: the transgression formula on chains.
* `FurtherTheory.Transgression.chernSimonsForm_self`: a constant segment has no transgression.
-/

open Bundle MulOpposite Manifold Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.Transgression

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A₀ A₁ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  (h₀ : P.IsConnection I IP hP A₀) (h₁ : P.IsConnection I IP hP A₁)
  {k : ℕ} (pol : LieGroup.invariantForms I G (k + 1))

omit [FiniteDimensional ℝ E] in
include h₀ h₁ in
/-- The segment of two connections is a smooth form. -/
theorem isSmoothForm_segment :
    IsSmoothForm (𝓘(ℝ, ℝ).prod IP) (LieGroup.oneForm (segment A₀ A₁)) := by
  let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
  have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
  exact LieGroup.isSmoothForm_oneForm
    (PrincipalBundle.isConnection_universalConnectionSegment h₀ h₁).contMDiff

include h₀ h₁ in
/-- The Chern–Weil form of the segment descends to a smooth closed form on `ℝ × X`. -/
theorem exists_segmentBase :
    ∃ W : (z : ℝ × X) → TangentSpace (𝓘(ℝ, ℝ).prod IX) z [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ,
      IsSmoothForm (𝓘(ℝ, ℝ).prod IX) W ∧ extDeriv (𝓘(ℝ, ℝ).prod IX) W = 0 ∧
        pullback (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod IX) (Prod.map id P.proj) W =
          LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IP) pol (segment A₀ A₁) := by
  have h : ∃ W : (z : ℝ × X) → TangentSpace (𝓘(ℝ, ℝ).prod IX) z [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ,
      IsSmoothForm (𝓘(ℝ, ℝ).prod IX) W ∧
        pullback (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod IX) (Prod.map id P.proj) W =
          LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IP) pol (segment A₀ A₁) := by
    let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
    have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
    exact ChernWeil.exists_baseForm
      (PrincipalBundle.isConnection_universalConnectionSegment h₀ h₁) pol
  obtain ⟨W, hW, hpull⟩ := h
  refine ⟨W, hW, ?_, hpull⟩
  refine hP.eq_zero_of_pullback_prod ?_
  rw [← extDeriv_pullback hW (contMDiff_id.prodMap hP.contMDiff_proj), hpull]
  exact LieGroup.extDeriv_chernWeilForm pol (isSmoothForm_segment h₀ h₁)

omit [IsManifold IX ∞ X] [IsManifold IP ∞ P.E] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The connection of the segment at a time. -/
theorem segment_comp_slice (t : ℝ) (p : P.E) :
    segment A₀ A₁ (t, p) ∘L mfderiv IP (𝓘(ℝ, ℝ).prod IP) (fun r : P.E => (t, r)) p =
      (1 - t) • A₀ p + t • A₁ p := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [mfderiv_prod_right]
  show (AffineMap.lineMap A₀ A₁ t : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) p v
    = _
  rw [AffineMap.lineMap_apply_module]
  rfl

include h₀ h₁ in
/-- A slice of the descended form is the form on the base of the connection at that time. -/
theorem pullback_slice_eq
    {W : (z : ℝ × X) → TangentSpace (𝓘(ℝ, ℝ).prod IX) z [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ}
    (hW : pullback (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod IX) (Prod.map id P.proj) W =
      LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IP) pol (segment A₀ A₁))
    (t : ℝ) {B : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
    (hB : ∀ p, (1 - t) • A₀ p + t • A₁ p = B p)
    {Ω : (x : X) → TangentSpace IX x [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ}
    (hΩ : pullback IP IX P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol B) :
    pullback IX (𝓘(ℝ, ℝ).prod IX) (fun x : X => (t, x)) W = Ω := by
  refine ChernSimons.Universal.eq_of_pullback_proj_eq (I := I) hP ?_
  have hφ : ContMDiff IP (𝓘(ℝ, ℝ).prod IP) ∞ fun r : P.E => (t, r) :=
    contMDiff_const.prodMk contMDiff_id
  have hn := LieGroup.chernWeilForm_comp_mfderiv hφ pol fun q =>
    LieGroup.differentiableWithinAt_formInChart
      (by
        let _ := P.prodTotalChartedSpace (H' := HP) (HX := ℝ) ℝ
        have := P.isManifold_prodTotal IP 𝓘(ℝ, ℝ) ℝ
        exact (PrincipalBundle.isConnection_universalConnectionSegment h₀ h₁).contMDiff) q
  rw [funext fun p => (segment_comp_slice t p).trans (hB p), ← hW,
    ← pullback_comp ((contMDiff_id.prodMap hP.contMDiff_proj).mdifferentiable (by simp))
      (hφ.mdifferentiable (by simp))] at hn
  have hs : ContMDiff IX (𝓘(ℝ, ℝ).prod IX) ∞ fun x : X => (t, x) :=
    contMDiff_const.prodMk contMDiff_id
  rw [hΩ, hn]
  exact (pullback_comp (hs.mdifferentiable (by simp))
    (hP.contMDiff_proj.mdifferentiable (by simp)) W).symm

set_option maxRecDepth 4000 in
include h₀ h₁ in
/-- The Chern–Simons form of the pair on vectors of the total space, from the descended form. -/
theorem chernSimonsForm_apply
    {W : (z : ℝ × X) → TangentSpace (𝓘(ℝ, ℝ).prod IX) z [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ}
    (hW : pullback (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod IX) (Prod.map id P.proj) W =
      LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IP) pol (segment A₀ A₁))
    (p : P.E) (w : Fin (2 * k + 1) → EP) :
    (show EP [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ from LieGroup.chernSimonsForm pol
        (⟨A₀, AffineSubspace.mem_top _ _ _⟩ : (⊤ : AffineSubspace ℝ _))
        ⟨A₁, AffineSubspace.mem_top _ _ _⟩ p) w =
      ∫ t in (0 : ℝ)..1, (show (ℝ × EX) [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ from W (t, P.proj p))
        (Matrix.vecCons ((1, 0) : ℝ × EX) fun i => (0, mfderiv IP IX P.proj p (w i))) := by
  refine (chernSimonsForm_apply_eq_integral pol (isSmoothForm_segment h₀ h₁) p w).trans
    (intervalIntegral.integral_congr fun t _ => ?_)
  rw [← hW]
  refine congrArg (show (ℝ × EX) [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ from W (t, P.proj p))
    (funext fun i => ?_)
  rw [mfderiv_prodMap mdifferentiableAt_id
    (hP.contMDiff_proj.mdifferentiableAt (by simp)), mfderiv_id]
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Prod.ext rfl (ContinuousLinearMap.map_zero (mfderiv IP IX P.proj p))
  · rfl

include h₀ h₁ in
/-- A form on the base that pulls back to the Chern–Simons form of the pair is the descended form
integrated along the segment. -/
theorem form_apply
    {W : (z : ℝ × X) → TangentSpace (𝓘(ℝ, ℝ).prod IX) z [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ}
    (hW : pullback (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod IX) (Prod.map id P.proj) W =
      LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IP) pol (segment A₀ A₁))
    {η : (x : X) → TangentSpace IX x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
    (hη : pullback IP IX P.proj η = LieGroup.chernSimonsForm pol
      (⟨A₀, AffineSubspace.mem_top _ _ _⟩ : (⊤ : AffineSubspace ℝ _))
      ⟨A₁, AffineSubspace.mem_top _ _ _⟩)
    (x : X) (v : Fin (2 * k + 1) → EX) :
    (show EX [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ from η x) v = ∫ t in (0 : ℝ)..1,
      (show (ℝ × EX) [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ from W (t, x))
        (Matrix.vecCons ((1, 0) : ℝ × EX) fun i => (0, v i)) := by
  obtain ⟨p, rfl⟩ := P.surjective_proj x
  choose w hw using fun i => hP.surjective_mfderiv_proj p (v i)
  have hv : v = fun i => mfderiv IP IX P.proj p (w i) := funext fun i => (hw i).symm
  subst hv
  rw [← chernSimonsForm_apply h₀ h₁ pol hW p w, ← hη]
  rfl

include h₀ h₁ in
/-- **Transgression on chains.** A form on the base that pulls back to the Chern–Simons form of
two connections integrates over `∂B` to the difference over `B` of their Chern–Weil forms. -/
theorem chainIntegral_chainBoundary
    {η : (x : X) → TangentSpace IX x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
    (hη : pullback IP IX P.proj η = LieGroup.chernSimonsForm pol
      (⟨A₀, AffineSubspace.mem_top _ _ _⟩ : (⊤ : AffineSubspace ℝ _))
      ⟨A₁, AffineSubspace.mem_top _ _ _⟩)
    {Ω₀ Ω₁ : (x : X) → TangentSpace IX x [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ}
    (hΩ₀ : pullback IP IX P.proj Ω₀ = LieGroup.invariantForms.chernWeilForm I IP pol A₀)
    (hΩ₁ : pullback IP IX P.proj Ω₁ = LieGroup.invariantForms.chernWeilForm I IP pol A₁)
    (B : SmoothSimplex IX X (2 * k + 1 + 1) →₀ ℤ) :
    chainIntegral IX η (chainBoundary (2 * k + 1) B) =
      chainIntegral IX Ω₁ B - chainIntegral IX Ω₀ B := by
  obtain ⟨W, hW, hd, hpull⟩ := exists_segmentBase h₀ h₁ pol
  rw [chainIntegral_chainBoundary_of_closed hW hd (form_apply h₀ h₁ pol hpull hη),
    pullback_slice_eq h₀ h₁ pol hpull 1 (B := A₁) (fun p => by simp) hΩ₁,
    pullback_slice_eq h₀ h₁ pol hpull 0 (B := A₀) (fun p => by simp) hΩ₀]

include h₀ h₁ in
/-- The Chern–Simons form of two connections is the pullback of a form on the base. -/
theorem exists_form :
    ∃ η : (x : X) → TangentSpace IX x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ,
      pullback IP IX P.proj η = LieGroup.chernSimonsForm pol
        (⟨A₀, AffineSubspace.mem_top _ _ _⟩ : (⊤ : AffineSubspace ℝ _))
        ⟨A₁, AffineSubspace.mem_top _ _ _⟩ := by
  obtain ⟨W, hW, -, hpull⟩ := exists_segmentBase h₀ h₁ pol
  refine ⟨formIntegral (sliceContraction W) 0 1, funext fun p => ?_⟩
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine Eq.trans ?_ (chernSimonsForm_apply h₀ h₁ pol hpull p w).symm
  exact ((ContinuousAlternatingMap.apply ℝ EX ℝ fun i => mfderiv IP IX P.proj p (w i))
    |>.intervalIntegral_comp_comm
      ((hW.sliceContraction.contDiff_eval (P.proj p)).continuous.intervalIntegrable 0 1)).symm

include h₀ h₁ in
/-- Over a manifold without boundary the form on the base is smooth. -/
theorem isSmoothForm_form [FiniteDimensional ℝ EX] [IX.Boundaryless]
    {η : (x : X) → TangentSpace IX x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
    (hη : pullback IP IX P.proj η = LieGroup.chernSimonsForm pol
      (⟨A₀, AffineSubspace.mem_top _ _ _⟩ : (⊤ : AffineSubspace ℝ _))
      ⟨A₁, AffineSubspace.mem_top _ _ _⟩) :
    IsSmoothForm IX η := by
  obtain ⟨W, hW, -, hpull⟩ := exists_segmentBase h₀ h₁ pol
  have e : η = formIntegral (sliceContraction W) 0 1 := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (form_apply h₀ h₁ pol hpull hη x v).trans ?_
    exact (ContinuousAlternatingMap.apply ℝ EX ℝ v).intervalIntegral_comp_comm
      ((hW.sliceContraction.contDiff_eval x).continuous.intervalIntegrable 0 1)
  rw [e]
  exact (hW.sliceContraction.formIntegral 0).isSmoothForm 1

set_option maxRecDepth 4000 in
include h₀ in
/-- The Chern–Simons form of a connection with itself is zero. -/
theorem chernSimonsForm_self :
    LieGroup.chernSimonsForm pol (⟨A₀, AffineSubspace.mem_top _ _ _⟩ : (⊤ : AffineSubspace ℝ _))
      ⟨A₀, AffineSubspace.mem_top _ _ _⟩ = 0 := by
  have hn := LieGroup.chernWeilForm_comp_mfderiv
    (K := 𝓘(ℝ, ℝ).prod IP) (f := fun q : ℝ × P.E => q.2) contMDiff_snd pol fun p =>
      PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections (hP := hP) h₀ p
  have hseg : (fun q : ℝ × P.E => A₀ q.2 ∘L
      mfderiv (𝓘(ℝ, ℝ).prod IP) IP (fun q : ℝ × P.E => q.2) q) = segment A₀ A₀ := by
    funext q
    refine ContinuousLinearMap.ext fun v => ?_
    rw [show mfderiv (𝓘(ℝ, ℝ).prod IP) IP (fun q : ℝ × P.E => q.2) q = _ from mfderiv_snd]
    show A₀ q.2 v.2 = (AffineMap.lineMap A₀ A₀ q.1 :
      ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) q.2 v.2
    rw [AffineMap.lineMap_same]
    rfl
  rw [hseg] at hn
  funext p
  have hz : ∀ t : ℝ, ((LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IP) pol
      (segment A₀ A₀) (t, p) : (ℝ × EP) [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ).curryLeft
        ((1, 0) : ℝ × EP)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ EP) = 0 := by
    intro t
    rw [hn]
    refine ContinuousAlternatingMap.ext fun w => ?_
    show (show EP [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ from
        LieGroup.invariantForms.chernWeilForm I IP pol A₀ p)
      (fun i => mfderiv (𝓘(ℝ, ℝ).prod IP) IP (fun q : ℝ × P.E => q.2) (t, p)
        (Matrix.vecCons ((1, 0) : ℝ × EP) (fun j => ((0, w j) : ℝ × EP)) i)) = 0
    refine ContinuousAlternatingMap.map_coord_zero _ 0 ?_
    rw [show mfderiv (𝓘(ℝ, ℝ).prod IP) IP (fun q : ℝ × P.E => q.2) (t, p) = _ from mfderiv_snd]
    rfl
  exact (intervalIntegral.integral_congr fun t _ => hz t).trans intervalIntegral.integral_zero

omit [IsManifold IP ∞ P.E] in
/-- The Chern–Weil form of a pulled back connection is the pullback of the Chern–Weil form. -/
theorem pullback_proj_pullback_base {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type}
    [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {ET : Type} [NormedAddCommGroup ET] [NormedSpace ℝ ET] {HT : Type} [TopologicalSpace HT]
    {IT : ModelWithCorners ℝ ET HT} {T : PrincipalBundle.{0} G B} [ChartedSpace HT T.E]
    [IsManifold IT ∞ T.E] [IsManifold IP ∞ P.E] {hT : T.IsSmooth IB I IT}
    {Θ : ∀ q : T.E, TangentSpace IT q →L[ℝ] GroupLieAlgebra I G}
    (hΘ : T.IsConnection I IT hT Θ)
    {Ω : (b : B) → TangentSpace IB b [⋀^Fin (2 * k + 1 + 1)]→L[ℝ] ℝ}
    (hΩ : pullback IT IB T.proj Ω = LieGroup.invariantForms.chernWeilForm I IT pol Θ)
    (hP : P.IsSmooth IX I IP) {F : P.E → T.E} (hF : ContMDiff IP IT ∞ F) {f : X → B}
    (hf : ContMDiff IX IB ∞ f) (hfF : ∀ p, f (P.proj p) = T.proj (F p)) :
    pullback IP IX P.proj (pullback IX IB f Ω) =
      LieGroup.invariantForms.chernWeilForm I IP pol fun p => Θ (F p) ∘L mfderiv IP IT F p := by
  rw [LieGroup.chernWeilForm_comp_mfderiv hF pol fun q =>
      PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections (hP := hT) hΘ q,
    ← hΩ, ← pullback_comp (hT.contMDiff_proj.mdifferentiable (by simp))
      (hF.mdifferentiable (by simp)),
    ← pullback_comp (hf.mdifferentiable (by simp))
      (hP.contMDiff_proj.mdifferentiable (by simp))]
  rw [show T.proj ∘ F = f ∘ P.proj from funext fun p => (hfF p).symm]

end FurtherTheory.Transgression

end
