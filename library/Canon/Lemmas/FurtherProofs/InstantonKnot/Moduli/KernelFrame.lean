/-
Orthonormal bases of the spaces of solutions of the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SmoothKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Volume

/-!
# Frames of the tangent spaces

Without parameters and conditions the tangent space at a solution is the kernel of the linearised
equation with gauge fixing, and its inner product is that of `L²`.  If the linearised equation is
onto, then the tangent space has an orthonormal basis with as many members as the index.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.mem_tangentSpace_iff`: the tangent space.
* `FurtherProofs.InstantonKnot.Perturbation.exists_smoothJet_eq`: solutions of the linearised
  equation are smooth.
* `FurtherProofs.InstantonKnot.Perturbation.product_direction`: its inner product.
* `FurtherProofs.InstantonKnot.Perturbation.isFrameAt_frameAt`: it has an orthonormal basis.
* `FurtherProofs.InstantonKnot.Perturbation.exists_isometry_tangentSpace`: coordinates in an
  orthonormal basis.
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
  {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}

/-- **The tangent space** is the kernel of the linearised equation. -/
theorem mem_tangentSpace_iff (hL : P.problem.IsLinearization ((), A) L) (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    {y : Unit × F.imaginaryForms.smoothSections} : y ∈ P.problem.tangentSpace ((), A) ↔
      P.sliceDeriv hA hb hC 0 (F.imaginaryForms.smoothJet y.2) = 0 := by
  have h0 (z : Unit × F.imaginaryForms.jets) : L z = (P.sliceDeriv hA hb hC 0 z.2, ()) :=
    Prod.ext (Family.linearization_apply_zero (P := P.family Unit) (fun _ => rfl)
      (P.family_term ()).symm hA hL hb hC z.2) rfl
  have h1 : P.problem.linearization ((), A) (y.1, F.imaginaryForms.smoothJet y.2) =
      (P.sliceDeriv hA hb hC 0 (F.imaginaryForms.smoothJet y.2), ()) := by
    rw [hL.linearization_eq]
    exact h0 _
  have h2 : y ∈ P.problem.tangentSpace ((), A) ↔
      P.problem.linearization ((), A) (y.1, F.imaginaryForms.smoothJet y.2) = 0 := Iff.rfl
  rw [h2, h1, Prod.mk_eq_zero, and_iff_left rfl]

/-- **Solutions of the linearised equation are smooth.** -/
theorem exists_smoothJet_eq (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) {v : F.imaginaryForms.jets}
    (hv : P.sliceDeriv hA hb hC 0 v = 0) : ∃ w, F.imaginaryForms.smoothJet w = v := by
  obtain ⟨w, hw⟩ : ∃ w, F.imaginaryForms.IsJet v.1 w := by
    obtain _ | _ := isEmpty_or_nonempty M
    · exact ⟨0, MetricBundle.isSmooth_zero, ae_of_all _ isEmptyElim, ae_of_all _ isEmptyElim⟩
    refine exists_isJet_of_sliceDeriv (P := P) T.finrank_eq hA hb hC (h := 0)
      MetricBundle.isSmooth_zero ?_
    rw [hv]
    filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx
    rw [hx]
    exact map_zero _
  exact ⟨⟨w, v, hw⟩, Subtype.ext ((MetricBundle.isJet_smoothJet ⟨w, v, hw⟩).eq hw)⟩

variable (P) in
omit [T2Space M] in
/-- **The inner product of the tangent space** is that of `L²`. -/
theorem product_direction (y y' : Unit × F.imaginaryForms.smoothSections) :
    P.problem.product () (Problem.direction y) (Problem.direction y') =
      ⟪F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet y.2),
        F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet y'.2)⟫ := by
  have h1 (a : M → FormSpace) : (1 : T.Stretch).components a = a := funext fun x =>
    PiLp.ext fun i => by
      have h : (1 : T.Stretch).toFun x = 1 := rfl
      simp [MetricFrame.Stretch.components_apply, h, Matrix.one_apply]
  have h2 : (T.stretch 1).volume = T.volume := by
    have h : (fun x => ENNReal.ofReal ((1 : T.Stretch).toFun x).det⁻¹) = 1 := funext fun x => by
      rw [show (1 : T.Stretch).toFun x = 1 from rfl]
      simp
    rw [MetricFrame.Stretch.volume_stretch, h, withDensity_one]
  have h3 : P.problem.product () (Problem.direction y) (Problem.direction y') =
      ⟪toEuclidean (0 : Unit), toEuclidean y'.1⟫ +
        ∫ x, ⟪(1 : T.Stretch).components (fun x => toForm (y.2.1 x)) x,
          (1 : T.Stretch).components (fun x => toForm (y'.2.1 x)) x⟫ ∂(T.stretch 1).volume := rfl
  rw [h3, map_zero, inner_zero_left, zero_add, h1, h1, h2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MetricBundle.isJet_smoothJet y.2).fst_ae_eq,
    (MetricBundle.isJet_smoothJet y'.2).fst_ae_eq] with x h4 h5
  rw [toForm.inner_map_map]
  exact congrArg₂ _ h4.symm h5.symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- Smooth sections are determined by their values almost everywhere. -/
private theorem injective_jetValue : Injective (F.imaginaryForms.jetValue.toLinearMap ∘ₗ
    F.imaginaryForms.smoothJet) := fun w w' h => Subtype.ext (funext fun x => by
  have hw := MetricBundle.isJet_smoothJet w
  have hw' := MetricBundle.isJet_smoothJet w'
  refine MetricBundle.eqOn_of_ae_eq isOpen_univ (fun x _ => hw.isSmooth.isSmoothAt x)
    (fun x _ => hw'.isSmooth.isSmoothAt x) ?_ (mem_univ x)
  filter_upwards [hw.fst_ae_eq, hw'.fst_ae_eq] with y h1 h2 _
  exact h1.symm.trans ((congrArg (fun f : Lp (ImaginaryForm 4) 2 T.volume => f y) h).trans h2))

/-- **An orthonormal basis of the tangent space** exists where the linearised problem is onto. -/
theorem isFrameAt_frameAt (hA : F.theory.IsField A) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (hL : P.problem.IsLinearization ((), A) L) (hF : L.IsFredholm) (hs : Surjective L) {k : ℕ}
    (hk : L.toLinearMap.index = k) :
    P.problem.IsFrameAt ((), A) (P.problem.frameAt ((), A) k) := by
  suffices h : ∃ b : Fin k → Unit × F.imaginaryForms.smoothSections,
      P.problem.IsFrameAt ((), A) b by
    rw [Problem.frameAt, dif_pos h]
    exact h.choose_spec
  let V : Submodule ℝ (Unit × F.imaginaryForms.smoothSections) := P.problem.tangentSpace ((), A)
  let g : Unit × F.imaginaryForms.smoothSections →ₗ[ℝ] Unit × F.imaginaryForms.jets :=
    LinearMap.id.prodMap F.imaginaryForms.smoothJet
  have hg : Injective g := fun y y' h => Prod.ext rfl (injective_jetValue
    (congrArg (fun z : Unit × F.imaginaryForms.jets => F.imaginaryForms.jetValue z.2) h))
  have hVg : V.map g = L.toLinearMap.ker := by
    have h1 : V = L.toLinearMap.ker.comap g := by
      rw [← hL.linearization_eq]
      exact LinearMap.ker_comp _ _
    rw [h1, Submodule.map_comap_eq, inf_eq_right]
    rintro ⟨l, J⟩ h
    obtain ⟨w, hw⟩ := (P.family Unit).exists_isJet_of_apply_eq_zero hA hC hL
      (congrArg Prod.fst (LinearMap.mem_ker.1 h))
    exact ⟨(l, ⟨w, J, hw⟩), Prod.ext rfl (Subtype.ext
      ((MetricBundle.isJet_smoothJet ⟨w, J, hw⟩).eq hw))⟩
  have hF' : FiniteDimensional ℝ L.toLinearMap.ker := hF.finite_ker
  let e : V ≃ₗ[ℝ] L.toLinearMap.ker := (V.equivMapOfInjective g hg).trans (.ofEq _ _ hVg)
  have hV' : FiniteDimensional ℝ V := e.symm.finiteDimensional
  let φ : V →ₗ[ℝ] Lp (ImaginaryForm 4) 2 T.volume := (F.imaginaryForms.jetValue.toLinearMap ∘ₗ
    F.imaginaryForms.smoothJet) ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ V.subtype
  have hφ : Injective φ := fun y y' h => Subtype.ext (Prod.ext rfl (injective_jetValue h))
  let ψ := LinearEquiv.ofInjective φ hφ
  have hk' : finrank ℝ φ.range = k := by
    rw [LinearMap.index_of_surjective (f := L.toLinearMap) hs] at hk
    rw [← ψ.finrank_eq, e.finrank_eq]
    exact_mod_cast hk
  let b := (stdOrthonormalBasis ℝ φ.range).reindex (finCongr hk')
  refine ⟨fun i => (ψ.symm (b i)).1, ?_, fun i j => ?_⟩
  · have h1 := congrArg (fun U => (U.map ψ.symm.toLinearMap).map V.subtype) b.toBasis.span_eq
    simp only [Submodule.map_span, ← range_comp, Submodule.map_top, LinearEquiv.range,
      Submodule.range_subtype, b.coe_toBasis] at h1
    exact h1
  · refine (product_direction P _ _).trans ?_
    have h1 (i : Fin k) : F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet
        (ψ.symm (b i)).1.2) = b i := congrArg Subtype.val (ψ.apply_symm_apply (b i))
    rw [h1, h1]
    exact orthonormal_iff_ite.1 b.orthonormal i j

omit [T2Space M] in
/-- **Coordinates in an orthonormal basis of the tangent space.** -/
theorem exists_isometry_tangentSpace {k : ℕ} {b : Fin k → Unit × F.imaginaryForms.smoothSections}
    (hb : P.problem.IsFrameAt ((), A) b) :
    ∃ e : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Unit × F.imaginaryForms.smoothSections,
      (∀ i, e (EuclideanSpace.basisFun (Fin k) ℝ i) = b i) ∧
        e.range = P.problem.tangentSpace ((), A) ∧
          ∀ v, ‖F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet (e v).2)‖ = ‖v‖ := by
  let c := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  let e := c.constr ℝ b
  have he (i : Fin k) : e (EuclideanSpace.basisFun (Fin k) ℝ i) = b i := by
    rw [← OrthonormalBasis.coe_toBasis]
    exact c.constr_basis ℝ b i
  refine ⟨e, he, (c.constr_range ℝ).trans hb.span_eq, fun v => ?_⟩
  let φ := F.imaginaryForms.jetValue.toLinearMap ∘ₗ F.imaginaryForms.smoothJet ∘ₗ
    LinearMap.snd ℝ Unit _ ∘ₗ e
  refine (φ.isometryOfOrthonormal (v := c) ?_ (orthonormal_iff_ite.2 fun i j => ?_)).norm_map v
  · rw [OrthonormalBasis.coe_toBasis]
    exact OrthonormalBasis.orthonormal _
  · rw [← hb.product_eq]
    refine Eq.trans ?_ (product_direction P _ _).symm
    rw [← he, ← he, ← OrthonormalBasis.coe_toBasis]
    rfl

end FurtherProofs.InstantonKnot.Perturbation
