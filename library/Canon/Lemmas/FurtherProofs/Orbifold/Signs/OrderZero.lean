/-
The part of order zero of the linearised equations over a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldFamily

/-!
# The part of order zero of the linearised equations

When the perturbation of the equations at a point only depends on the connection over the fibre of a
function through this point, then the part of order zero of the linearised equations commutes with
the multiplication with functions of this function.

## Main result

* `FurtherProofs.Orbifold.Family.exists_operator_eq_diracOperator`: the part of order zero.
-/

open scoped Manifold ContDiff NNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm imaginarySymbol)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Family

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {l : Λ}

omit [I.Boundaryless] [T2Space M] in
/-- The derivative of the perturbation in the direction of a multiple of a form. -/
private theorem ae_deriv_smul {S : Perturbation F} {τ : M → ℝ}
    (hP : ∀ ⦃A A' : M → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y, τ y = τ x → A y = A' y) → S.toFun A x = S.toFun A' x)
    {A : M → FormSpace} (hA : F.IsConnection A) {θ : ℝ → ℝ}
    (hθ : T.IsBoundedCutoff fun x => θ (τ x)) {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 w) : ∀ᵐ x ∂T.volume,
      S.deriv A (fun y => InstantonKnot.toForm (θ (τ y) • w y)) x =
        θ (τ x) • S.deriv A (fun y => InstantonKnot.toForm (w y)) x := by
  have h1 {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
      (hJ : F.imaginaryForms.IsJet J.1 w) :
      eLpNorm (fun y => InstantonKnot.toForm (w y)) 2 T.volume ≠ ⊤ := by
    rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => InstantonKnot.toForm.norm_map (w x)),
      ← eLpNorm_congr_ae hJ.fst_ae_eq]
    exact Lp.eLpNorm_ne_top _
  have hJ' : F.imaginaryForms.IsJet (F.imaginaryForms.jetSmul hθ J).1
    fun y => θ (τ y) • w y := hJ.smulJet hθ
  have hw := QuaternionBundle.isConnection_toForm (F := F) hJ.isSmooth
  have hw' := QuaternionBundle.isConnection_toForm (F := F) hJ'.isSmooth
  filter_upwards [Perturbation.ae_majorant_ne_top (P := S) hw.1 (h1 hJ),
    Perturbation.ae_majorant_ne_top (P := S) hw'.1 (h1 hJ')] with x h2 h3
  have h4 : HasDerivAt (fun s : ℝ => s * θ (τ x)) (θ (τ x)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (θ (τ x))
  have h5 := Perturbation.hasDerivAt_toFun hA hw x h2
  rw [← zero_mul (θ (τ x))] at h5
  refine (Perturbation.hasDerivAt_toFun hA hw' x h3).unique
    ((h5.scomp 0 h4).congr_of_eventuallyEq (.of_forall fun s => ?_))
  refine hP (hA.add (hw'.const_smul s)) (hA.add (hw.const_smul _)) fun y hy => ?_
  simp [hy, smul_smul]

/-- **The part of order zero** commutes with functions of `τ`, when the perturbation at a point only
depends on the connection over the fibre of `τ` through this point. -/
theorem exists_operator_eq_diracOperator {τ : M → ℝ} {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (hl : P.metric l = 1)
    (hP : ∀ ⦃A A' : M → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y, τ y = τ x → A y = A' y) → P.term l A x = P.term l A' x)
    {A : M → FormSpace} (hA : F.theory.IsField A) :
    ∃ B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      (∀ {θ : ℝ → ℝ} (hθ : T.IsBoundedCutoff fun x => θ (τ x)) f,
        B (lpSmul (ImaginaryForm 4) hθ f) = lpSmul (ImaginaryForm 4) hθ (B f)) ∧
        P.operator l A = F.imaginaryForms.diracOperator imaginarySymbol B := by
  obtain ⟨S, -, hS, -⟩ := P.exists_perturbation l
  obtain ⟨L, hL, h1⟩ := P.exists_operator_eq l hA hC
  obtain ⟨hA, hb⟩ := hA
  obtain ⟨hB, h2⟩ := S.exists_sliceDeriv_eq hA hC hb
  set B := fieldMulL T.volume _ hB + S.valueDeriv hA hC
  refine ⟨B, fun {θ} hθ f => ?_, (ContinuousLinearMap.ext fun J => (h1 J).trans
    (linearization_apply_zero (fun _ => by rw [hl]; rfl) hS hA hL hb hC J)).trans h2⟩
  refine F.imaginaryForms.denseRange_jetValue.induction_on (p := fun f =>
    B (lpSmul (ImaginaryForm 4) hθ f) = lpSmul (ImaginaryForm 4) hθ (B f)) f
      (isClosed_eq (by fun_prop) (by fun_prop)) fun J => MetricBundle.jets_induction (P := fun J =>
        B (lpSmul (ImaginaryForm 4) hθ (F.imaginaryForms.jetValue J)) =
          lpSmul (ImaginaryForm 4) hθ (B (F.imaginaryForms.jetValue J)))
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  have hJ' : F.imaginaryForms.IsJet (F.imaginaryForms.jetSmul hθ J).1
    fun y => θ (τ y) • w y := hJ.smulJet hθ
  rw [← MetricBundle.jetValue_jetSmul]
  set f := F.imaginaryForms.jetValue J
  set g := F.imaginaryForms.jetValue (F.imaginaryForms.jetSmul hθ J)
  have hf : f =ᵐ[T.volume] w := hJ.fst_ae_eq
  have hg : g =ᵐ[T.volume] fun y => θ (τ y) • w y := hJ'.fst_ae_eq
  filter_upwards [Lp.coeFn_add (fieldMulL T.volume _ hB g) (S.valueDeriv hA hC g),
    Lp.coeFn_add (fieldMulL T.volume _ hB f) (S.valueDeriv hA hC f), coeFn_lpSmul hθ (B f),
    coeFn_fieldMulL hB f, coeFn_fieldMulL hB g, S.toForm_valueDeriv hA hC hJ,
    S.toForm_valueDeriv hA hC hJ', ae_deriv_smul (hS ▸ hP) hA hθ hJ, hf, hg]
    with x e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  refine e1.trans (Eq.trans ?_ (e3.trans (congrArg (θ (τ x) • ·) e2)).symm)
  rw [Pi.add_apply, Pi.add_apply, e4, e5, e9, e10, map_smul, smul_add]
  refine congrArg (HAdd.hAdd _) (InstantonKnot.toForm.injective ?_)
  rw [e7, e8, map_smul, e6]

end FurtherProofs.Orbifold.Family
