/-
The exterior derivative of the Chern–Simons form is the Chern–Weil form.
-/
import Canon.Lemmas.Checks.DifferentialCharacter.Curvature
import Canon.Lemmas.FurtherTheory.ChernSimons.CylinderStokes
import Canon.Lemmas.FurtherTheory.ChernSimons.SegmentForm
import Canon.Lemmas.Gauge.ChernWeilClosed
import Canon.Lemmas.Geometry.Manifold.ChainFibreIntegral

/-!
# Chern–Simons forms are primitives of Chern–Weil forms

In every degree the exterior derivative of the Chern–Simons form of a pair of one-forms with values
in a Lie algebra is the difference of their Chern–Weil forms.  On the total space of a principal
bundle the Chern–Simons form of a connection is a primitive of its Chern–Weil form.

## Main results

* `FurtherTheory.Transgression.extDeriv_chernSimonsForm`: the formula for a pair.
* `PrincipalBundle.extDeriv_chernSimonsForm`: the formula for a connection.
-/

open Bundle MulOpposite Manifold Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {k : ℕ}
  (pol : LieGroup.invariantForms I G (k + 1))

namespace FurtherTheory.Transgression

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {A₀ A₁ : ∀ p : M, TangentSpace IM p →L[ℝ] GroupLieAlgebra I G}
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod IM).tangent 𝓘(ℝ, E) ∞
    fun v : TangentBundle (𝓘(ℝ, ℝ).prod IM) (ℝ × M) => @id E (segment A₀ A₁ v.1 v.2))

include hA in
/-- The slice at a time of the Chern–Weil form of a segment is the Chern–Weil form of the one-form
at that time. -/
theorem pullback_slice_chernWeilForm (t : ℝ)
    {A : ∀ p : M, TangentSpace IM p →L[ℝ] GroupLieAlgebra I G}
    (ht : ∀ p, (1 - t) • A₀ p + t • A₁ p = A p) :
    pullback IM (𝓘(ℝ, ℝ).prod IM) (fun x : M => (t, x))
        (LieGroup.invariantForms.chernWeilForm I (𝓘(ℝ, ℝ).prod IM) pol (segment A₀ A₁)) =
      LieGroup.invariantForms.chernWeilForm I IM pol A := by
  refine (LieGroup.chernWeilForm_comp_mfderiv (contMDiff_const.prodMk contMDiff_id) pol
    fun q => LieGroup.differentiableWithinAt_formInChart hA q).symm.trans
      (congrArg _ (funext fun p => ContinuousLinearMap.ext fun v => ?_))
  rw [← ht]
  refine (congrArg (segment A₀ A₁ (t, p)) (congrArg (fun L : EM →L[ℝ] ℝ × EM => L v)
    (mfderiv_prod_right (I := 𝓘(ℝ, ℝ)) (I' := IM) (x₀ := t) (y₀ := p)))).trans ?_
  show (AffineMap.lineMap A₀ A₁ t : ∀ p : M, TangentSpace IM p →L[ℝ] GroupLieAlgebra I G) p v = _
  rw [AffineMap.lineMap_apply_module]
  rfl

variable [FiniteDimensional ℝ EM] [IM.Boundaryless]

include hA in
/-- The Chern–Simons form of a pair of one-forms with a smooth segment is smooth. -/
theorem isSmoothForm_chernSimonsForm :
    IsSmoothForm IM (LieGroup.chernSimonsForm (𝒜 := ⊤) pol ⟨A₀, AffineSubspace.mem_top _ _ _⟩
      ⟨A₁, AffineSubspace.mem_top _ _ _⟩) :=
  ((ChernWeil.isSmoothForm_chernWeilForm pol _
    (LieGroup.isSmoothForm_oneForm hA)).sliceContraction.formIntegral 0).isSmoothForm 1

include hA in
/-- **The exterior derivative of the Chern–Simons form** of a pair of one-forms is the difference of
their Chern–Weil forms. -/
theorem extDeriv_chernSimonsForm :
    extDeriv IM (LieGroup.chernSimonsForm (𝒜 := ⊤) pol ⟨A₀, AffineSubspace.mem_top _ _ _⟩
        ⟨A₁, AffineSubspace.mem_top _ _ _⟩) =
      LieGroup.invariantForms.chernWeilForm I IM pol A₁ -
        LieGroup.invariantForms.chernWeilForm I IM pol A₀ := by
  have hs := LieGroup.isSmoothForm_oneForm hA
  have hW := ChernWeil.isSmoothForm_chernWeilForm pol _ hs
  have h₁ := pullback_slice_chernWeilForm pol hA 1 (A := A₁) fun p => by simp
  have h₀ := pullback_slice_chernWeilForm pol hA 0 (A := A₀) fun p => by simp
  have hφ (t : ℝ) : ContMDiff IM (𝓘(ℝ, ℝ).prod IM) ∞ fun x : M => (t, x) :=
    contMDiff_const.prodMk contMDiff_id
  have hΩ₁ := h₁ ▸ hW.pullback (hφ 1)
  have hΩ₀ := h₀ ▸ hW.pullback (hφ 0)
  have hα := isSmoothForm_chernSimonsForm pol hA
  rw [sub_eq_add_neg]
  refine Checks.DifferentialCharacter.eq_of_forall_chainIntegral (k := 2 * k + 1) hα.extDeriv
    (hΩ₁.add hΩ₀.neg) fun B => congrArg _ ?_
  refine (chainIntegral_extDeriv hα B).trans
    ((chainIntegral_chainBoundary_of_closed (n := 2 * k + 1) hW
      (LieGroup.extDeriv_chernWeilForm pol hs)
      (chernSimonsForm_apply_eq_integral pol hs) B).trans ?_)
  refine Eq.trans ?_ (chainIntegral_add hΩ₁ hΩ₀.neg B).symm
  rw [chainIntegral_neg, ← sub_eq_add_neg]
  exact congrArg₂ (fun a b => chainIntegral IM a B - chainIntegral IM b B) h₁ h₀

end FurtherTheory.Transgression

namespace PrincipalBundle

variable {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP} (Θ : P.connections I IP hP)

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [IsManifold IP ∞ P.E] in
/-- The diagonal section pulls the canonical trivial connection back to zero. -/
theorem diagonalConnection_comp_mfderiv :
    (fun p => P.diagonalConnection I IP (p, 1) ∘L
      mfderiv IP (IP.prod I) (fun p : P.E => (p, (1 : G))) p) = 0 :=
  funext fun p => ContinuousLinearMap.ext fun v => by
    refine (congrArg (P.diagonalConnection I IP (p, 1)) (?_ : _ = ((v, 0) : EP × E))).trans
      (map_zero (mfderiv I I (fun g : G => (1 : G)⁻¹ * g) 1 : E →L[ℝ] E))
    rw [mfderiv_prod_left]
    rfl

omit [FiniteDimensional ℝ E] in
/-- The diagonal section pulls the pullback of a connection back to the connection. -/
theorem pullbackConnection_comp_mfderiv :
    (fun p => pullbackConnection Θ.1 (p, 1) ∘L
      mfderiv IP (IP.prod I) (fun p : P.E => (p, (1 : G))) p) = Θ.1 :=
  funext fun p => ContinuousLinearMap.ext fun v => by
    have h := mfderiv_comp_apply_of_eq (g := fun r : P.E × G => op r.2 • r.1)
      (f := fun p : P.E => (p, (1 : G))) p (hP.contMDiff_smul.mdifferentiableAt (by simp))
      ((contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (n := ∞) (by simp)) rfl v
    rw [show ((fun r : P.E × G => op r.2 • r.1) ∘ fun p : P.E => (p, (1 : G))) = id from
      funext fun p => by simp, mfderiv_id] at h
    exact (form_apply_congr Θ.1 (by simp) _).trans (congrArg (Θ.1 p) h.symm)

/-- The Chern–Simons form of a connection is that of the pair of the zero form and the connection,
on the total space. -/
theorem chernSimonsForm_eq_pair :
    P.chernSimonsForm I IP pol Θ = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨0, AffineSubspace.mem_top _ _ _⟩ ⟨Θ.1, AffineSubspace.mem_top _ _ _⟩ := by
  have h := FurtherTheory.Transgression.chernSimonsForm_comp_mfderiv pol
    (contMDiff_diagonalSegment Θ) (φ := fun p : P.E => (p, (1 : G)))
    (contMDiff_id.prodMk contMDiff_const)
  rw [diagonalConnection_comp_mfderiv, pullbackConnection_comp_mfderiv Θ] at h
  refine Eq.trans (funext fun p => ContinuousAlternatingMap.ext fun v => ?_) h.symm
  refine Eq.trans ?_ (pullback_apply _ _ _ _).symm
  rw [mfderiv_prod_left]
  rfl

variable [FiniteDimensional ℝ EP] [IP.Boundaryless]

/-- **The Chern–Simons form of a connection is a primitive of its Chern–Weil form** on the total
space, in every degree. -/
theorem extDeriv_chernSimonsForm :
    extDeriv IP (P.chernSimonsForm I IP pol Θ) =
      LieGroup.invariantForms.chernWeilForm I IP pol Θ.1 := by
  have hφ : ContMDiff IP (IP.prod I) ∞ fun p : P.E => (p, (1 : G)) :=
    contMDiff_id.prodMk contMDiff_const
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod IP) (𝓘(ℝ, ℝ).prod (IP.prod I)) ∞
      fun q : ℝ × P.E => (q.1, (q.2, (1 : G))) := contMDiff_fst.prodMk (hφ.comp contMDiff_snd)
  have hA := (contMDiff_diagonalSegment Θ).comp (hΦ.contMDiff_tangentMap le_rfl)
  have hseg := FurtherTheory.Transgression.segment_comp_mfderiv (A₀ := P.diagonalConnection I IP)
    (A₁ := pullbackConnection Θ.1) hφ
  rw [diagonalConnection_comp_mfderiv, pullbackConnection_comp_mfderiv Θ] at hseg
  have h := FurtherTheory.Transgression.extDeriv_chernSimonsForm pol (A₀ := 0) (A₁ := Θ.1)
    (hA.congr fun v => (congrArg (fun L : ℝ × EP →L[ℝ] E => L v.2) (hseg v.1)).symm)
  rw [chernSimonsForm_eq_pair pol Θ, h, sub_eq_self]
  funext p
  refine ContinuousAlternatingMap.ext fun v => ?_
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  refine (FurtherTheory.ChernWeil.chernWeilForm_apply pol 0 p v).trans ?_
  rw [Finset.sum_eq_zero fun σ _ => ?_, mul_zero]
  · rfl
  · exact mul_eq_zero_of_right _ (pol.1.map_coord_zero (0 : Fin (k + 1))
      (LieGroup.curvatureForm_zero p _ _))

end PrincipalBundle
