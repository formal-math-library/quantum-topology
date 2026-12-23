/-
One-forms with values in the quaternions are sums of imaginary and of real ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.JetValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareRoots

/-!
# Imaginary and real parts of one-forms

One-forms with values in the quaternions are sums of one-forms with imaginary and with real values.
Products with self-dual two-forms and the principal part of the instanton equation respect this.

## Main definitions

* `FurtherProofs.InstantonKnot.joinLp T`: pairs of square integrable one-forms with imaginary and
  with real values are forms with values in the quaternions.
* `FurtherProofs.InstantonKnot.joinJets F`: the same for one-forms of class `L²_1`.

## Main result

* `FurtherProofs.InstantonKnot.isLocallyNear_joinJets`: operators with the principal part of the
  instanton equation.
-/

open scoped ContDiff Quaternion
open Manifold MeasureTheory
open FurtherProofs.PropertyP (lpSmul coeFn_lpSmul)
open FurtherProofs.InstantonKnot.MetricBundle (pairJets trivial mapJets jetValue_mapJets
  jetValue_pairJets jetValue_jetSmul)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- One-forms with real values, as forms with values in the quaternions. -/
def scalarForm : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  (mapForm 4 (Algebra.linearMap ℝ ℍ[ℝ])).toContinuousLinearMap

/-- The real part of a one-form with values in the quaternions. -/
def reForm : (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℝ :=
  (mapForm 4 (innerₗ ℍ[ℝ] 1)).toContinuousLinearMap

theorem scalarForm_apply (a : PiLp 2 fun _ : Fin 4 => ℝ) (i : Fin 4) : scalarForm a i = a i := rfl

theorem reForm_apply (a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (i : Fin 4) :
    reForm a i = (a i).re := by
  simp [reForm, Quaternion.inner_def]

theorem imaginaryPart_scalarForm (a : PiLp 2 fun _ : Fin 4 => ℝ) :
    imaginaryPart (scalarForm a) = 0 := by
  refine Submodule.orthogonalProjectionOnto_eq_zero_iff.2 fun b hb => ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : (b i).re = 0 := hb i
  simp [Quaternion.inner_def, scalarForm_apply, h]

theorem reForm_scalarForm (a : PiLp 2 fun _ : Fin 4 => ℝ) : reForm (scalarForm a) = a :=
  PiLp.ext fun i => by simp [reForm_apply, scalarForm_apply]

theorem reForm_toForm (a : ImaginaryForm 4) : reForm (toForm a) = 0 :=
  PiLp.ext fun i => by simp [reForm_apply]

/-- One-forms with values in the quaternions are sums. -/
theorem toForm_add_scalarForm (a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
    toForm (imaginaryPart a) + scalarForm (reForm a) = a := by
  have h : toForm (imaginaryPart (a - scalarForm (reForm a))) = a - scalarForm (reForm a) :=
    toForm_imaginaryPart fun i => by simp [scalarForm_apply, reForm_apply]
  rw [map_sub, imaginaryPart_scalarForm, sub_zero] at h
  rw [h, sub_add_cancel]

private theorem scalar_sum (c a : Fin 4 → ℝ) : Algebra.linearMap ℝ ℍ[ℝ] (∑ k, c k • a k) =
    ∑ k, c k • Algebra.linearMap ℝ ℍ[ℝ] (a k) := by
  simp only [map_sum, map_smul]

theorem formProduct_scalarForm (w a : PiLp 2 fun _ : Fin 4 => ℝ) :
    formProduct ℍ[ℝ] w (scalarForm a) = scalarForm (formProduct ℝ w a) :=
  PiLp.ext fun i => (scalar_sum (productMatrix w i) a).symm

theorem scalarForm_valueSymbol (i : Fin 4) (a : PiLp 2 fun _ : Fin 4 => ℝ) :
    scalarForm (valueSymbol ℝ i a) = valueSymbol ℍ[ℝ] i (scalarForm a) :=
  PiLp.ext fun j => scalar_sum (symbolMatrix i j) a

/-- An injective map shows that maps respect a sum. -/
theorem map_join {X Y X₁ X₂ Y₁ Y₂ : Type*} {f : X → Y} (hf : Function.Injective f)
    {f₁ : X₁ → Y₁} {f₂ : X₂ → Y₂} {e : X₁ × X₂ → X} {e' : Y₁ × Y₂ → Y}
    (he : ∀ u, f (e u) = e' (f₁ u.1, f₂ u.2)) {a : X → X} {b : Y → Y} {a₁ : X₁ → X₁} {b₁ : Y₁ → Y₁}
    {a₂ : X₂ → X₂} {b₂ : Y₂ → Y₂} (ha : ∀ u, f (a u) = b (f u)) (h₁ : ∀ u, f₁ (a₁ u) = b₁ (f₁ u))
    (h₂ : ∀ u, f₂ (a₂ u) = b₂ (f₂ u)) (hb : ∀ y, b (e' y) = e' (b₁ y.1, b₂ y.2)) (u : X₁ × X₂) :
    a (e u) = e (a₁ u.1, a₂ u.2) :=
  hf (by rw [ha, he, hb, he, h₁, h₂])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

theorem isParallel_scalarForm : IsParallel (trivial T ℝ).forms F.forms scalarForm.toLinearMap :=
  IsParallel.forms (L := Algebra.linearMap ℝ ℍ[ℝ]) (F' := F.toMetricBundle)
    { turn := fun {k x} _ r => by
        rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul, F.turn_one]
        exact (Algebra.algebraMap_eq_smul_one r).symm
      form := fun {k x} _ i r => by
        rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul, F.form_one,
          smul_zero]
        exact (map_zero (Algebra.linearMap ℝ ℍ[ℝ])).symm }

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

private theorem coeFn_toForm_add
    (f : Lp (ImaginaryForm 4) 2 T.volume × Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume) :
    (toForm.toContinuousLinearMap.compLpL 2 T.volume f.1 + scalarForm.compLpL 2 T.volume f.2 :
      Lp (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 2 T.volume) =ᵐ[T.volume]
        fun x => toForm (f.1 x) + scalarForm (f.2 x) := by
  filter_upwards [Lp.coeFn_add (toForm.toContinuousLinearMap.compLpL 2 T.volume f.1)
    (scalarForm.compLpL 2 T.volume f.2), toForm.toContinuousLinearMap.coeFn_compLpL f.1,
    scalarForm.coeFn_compLpL f.2] with x h1 h2 h3
  exact h1.trans (congrArg₂ (· + ·) h2 h3)

variable (T) in
/-- Pairs of square integrable one-forms with imaginary and with real values are forms with values
in the quaternions. -/
def joinLp : (Lp (ImaginaryForm 4) 2 T.volume × Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume) ≃L[ℝ]
    Lp (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 2 T.volume :=
  .equivOfInverse ((toForm.toContinuousLinearMap.compLpL 2 T.volume).coprod
      (scalarForm.compLpL 2 T.volume))
    ((imaginaryPart.compLpL 2 T.volume).prod (reForm.compLpL 2 T.volume))
    (fun f => Prod.ext
      (Lp.ext <| by
        filter_upwards [imaginaryPart.coeFn_compLpL (_ : Lp _ 2 T.volume), coeFn_toForm_add f]
          with x h1 h2
        refine h1.trans ((congrArg _ h2).trans ?_)
        rw [map_add, imaginaryPart_toForm, imaginaryPart_scalarForm, add_zero])
      (Lp.ext <| by
        filter_upwards [reForm.coeFn_compLpL (_ : Lp _ 2 T.volume), coeFn_toForm_add f]
          with x h1 h2
        refine h1.trans ((congrArg _ h2).trans ?_)
        rw [map_add, reForm_toForm, reForm_scalarForm, zero_add]))
    fun f => Lp.ext <| by
      filter_upwards [coeFn_toForm_add (imaginaryPart.compLpL 2 T.volume f,
        reForm.compLpL 2 T.volume f), imaginaryPart.coeFn_compLpL f, reForm.coeFn_compLpL f]
        with x h1 h2 h3
      exact h1.trans ((congrArg₂ (fun p q => toForm p + scalarForm q) h2 h3).trans
        (toForm_add_scalarForm (f x)))

theorem coeFn_joinLp
    (f : Lp (ImaginaryForm 4) 2 T.volume × Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume) :
    joinLp T f =ᵐ[T.volume] fun x => toForm (f.1 x) + scalarForm (f.2 x) :=
  coeFn_toForm_add f

variable {w : M → PiLp 2 fun _ : Fin 4 => ℝ} (hw : (trivial T ℝ).values.IsBounded w) {θ : M → ℝ}
  (hθ : IsBoundedCutoff T.frame θ)

theorem fieldMulL_joinLp
    (f : Lp (ImaginaryForm 4) 2 T.volume × Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume) :
    fieldMulL T.volume _ (hw.memLp (formProduct ℍ[ℝ])) (joinLp T f) =
      joinLp T ((fieldMulL T.volume _ (hw.memLp imaginaryProduct)).prodMap
        (fieldMulL T.volume _ (hw.memLp (formProduct ℝ))) f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL (hw.memLp (formProduct ℍ[ℝ])) (joinLp T f), coeFn_joinLp f,
    coeFn_joinLp ((fieldMulL T.volume _ (hw.memLp imaginaryProduct)).prodMap
      (fieldMulL T.volume _ (hw.memLp (formProduct ℝ))) f),
    coeFn_fieldMulL (hw.memLp imaginaryProduct) f.1,
    coeFn_fieldMulL (hw.memLp (formProduct ℝ)) f.2] with x h1 h2 h3 h4 h5
  refine h1.trans (Eq.trans ?_
    (h3.trans (congrArg₂ (fun p q => toForm p + scalarForm q) h4 h5)).symm)
  rw [h2]
  exact (map_add (formProduct ℍ[ℝ] (w x)) _ _).trans (congrArg₂ (· + ·)
    (toForm_imaginaryProduct (w x) (f.1 x)).symm (formProduct_scalarForm (w x) (f.2 x)))

theorem lpSmul_joinLp
    (f : Lp (ImaginaryForm 4) 2 T.volume × Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume) :
    lpSmul _ hθ (joinLp T f) = joinLp T ((lpSmul _ hθ).prodMap (lpSmul _ hθ) f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpSmul hθ (joinLp T f), coeFn_joinLp f,
    coeFn_joinLp ((lpSmul _ hθ).prodMap (lpSmul _ hθ) f), coeFn_lpSmul hθ f.1,
    coeFn_lpSmul hθ f.2] with x h1 h2 h3 h4 h5
  refine h1.trans (Eq.trans ?_
    (h3.trans (congrArg₂ (fun p q => toForm p + scalarForm q) h4 h5)).symm)
  rw [h2, smul_add, map_smul, map_smul]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

variable (F) in
private theorem exists_joinJets :
    ∃ e : (F.imaginaryForms.jets × (trivial T ℝ).forms.jets) ≃L[ℝ] F.forms.jets,
      ∀ u, e u = mapJets QuaternionBundle.isParallel_toForm u.1 + mapJets isParallel_scalarForm u.2
      := by
  let a := (mapJets (QuaternionBundle.isParallel_toForm (F := F))).coprod
    (mapJets (isParallel_scalarForm (F := F)))
  let b := (mapJets (QuaternionBundle.isParallel_imaginaryPart (F := F))).prod
    (mapJets F.isParallel_re.forms)
  have ha (u) : F.forms.jetValue (a u) =
      joinLp T (F.imaginaryForms.jetValue u.1, (trivial T ℝ).forms.jetValue u.2) :=
    (map_add F.forms.jetValue _ _).trans
      (congrArg₂ (· + ·) (jetValue_mapJets QuaternionBundle.isParallel_toForm u.1)
        (jetValue_mapJets isParallel_scalarForm u.2))
  have hb (v) : (F.imaginaryForms.jetValue (b v).1, (trivial T ℝ).forms.jetValue (b v).2) =
      (joinLp T).symm (F.forms.jetValue v) :=
    Prod.ext (jetValue_mapJets QuaternionBundle.isParallel_imaginaryPart v)
      (jetValue_mapJets F.isParallel_re.forms v)
  refine ⟨.equivOfInverse a b (fun u => ?_) fun v => ?_, fun u => rfl⟩
  · have h1 := (hb (a u)).trans ((congrArg (joinLp T).symm (ha u)).trans
      ((joinLp T).symm_apply_apply _))
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact Prod.ext (F.imaginaryForms.injective_jetValue h2)
      ((trivial T ℝ).forms.injective_jetValue h3)
  · exact F.forms.injective_jetValue ((ha (b v)).trans ((congrArg (joinLp T) (hb v)).trans
      ((joinLp T).apply_symm_apply _)))

variable (F) in
/-- Pairs of one-forms of class `L²_1` with imaginary and with real values are forms with values in
the quaternions. -/
def joinJets : (F.imaginaryForms.jets × (trivial T ℝ).forms.jets) ≃L[ℝ] F.forms.jets :=
  (exists_joinJets F).choose

private theorem joinJets_apply (u : F.imaginaryForms.jets × (trivial T ℝ).forms.jets) :
    joinJets F u = mapJets QuaternionBundle.isParallel_toForm u.1 +
      mapJets isParallel_scalarForm u.2 :=
  (exists_joinJets F).choose_spec u

theorem jetValue_joinJets (u : F.imaginaryForms.jets × (trivial T ℝ).forms.jets) :
    F.forms.jetValue (joinJets F u) =
      joinLp T (F.imaginaryForms.jetValue u.1, (trivial T ℝ).forms.jetValue u.2) :=
  (congrArg F.forms.jetValue (joinJets_apply u)).trans <| (map_add F.forms.jetValue _ _).trans <|
    congrArg₂ (· + ·) (jetValue_mapJets QuaternionBundle.isParallel_toForm u.1)
      (jetValue_mapJets isParallel_scalarForm u.2)

theorem pairJets_joinJets (u : F.imaginaryForms.jets × (trivial T ℝ).forms.jets) :
    pairJets F.toMetricBundle.isParallelPairing_formProduct hw (joinJets F u) =
      joinJets F ((pairJets F.isParallelPairing_imaginaryProduct hw).prodMap
        (pairJets (trivial T ℝ).isParallelPairing_formProduct hw) u) :=
  map_join F.forms.injective_jetValue jetValue_joinJets (jetValue_pairJets _ hw)
    (jetValue_pairJets F.isParallelPairing_imaginaryProduct hw)
    (jetValue_pairJets (trivial T ℝ).isParallelPairing_formProduct hw) (fieldMulL_joinLp hw) u

theorem jetSmul_joinJets (u : F.imaginaryForms.jets × (trivial T ℝ).forms.jets) :
    F.forms.jetSmul hθ (joinJets F u) =
      joinJets F ((F.imaginaryForms.jetSmul hθ).prodMap ((trivial T ℝ).forms.jetSmul hθ) u) :=
  map_join F.forms.injective_jetValue jetValue_joinJets (jetValue_jetSmul hθ) (jetValue_jetSmul hθ)
    (jetValue_jetSmul hθ) (lpSmul_joinLp hθ) u

theorem diracOperator_joinJets (u : F.imaginaryForms.jets × (trivial T ℝ).forms.jets) :
    F.forms.diracOperator (valueSymbol ℍ[ℝ]) 0 (joinJets F u) =
      joinLp T ((F.imaginaryForms.diracOperator imaginarySymbol 0).prodMap
        ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0) u) :=
  (congrArg (F.forms.diracOperator (valueSymbol ℍ[ℝ]) 0) (joinJets_apply u)).trans <|
    (map_add (F.forms.diracOperator (valueSymbol ℍ[ℝ]) 0) _ _).trans <| congrArg₂ (· + ·)
      (IsParallel.compLpL_diracOperator (ρ := toForm.toContinuousLinearMap)
        QuaternionBundle.isParallel_toForm toForm_imaginarySymbol
        (fun _ _ hJ => hJ.mapJet QuaternionBundle.isParallel_toForm) u.1).symm
      (IsParallel.compLpL_diracOperator (ρ := scalarForm) isParallel_scalarForm
        scalarForm_valueSymbol (fun _ _ hJ => hJ.mapJet isParallel_scalarForm) u.2).symm

/-- Sums of operators **with the principal part of the instanton equation** have this principal
part, too. -/
theorem isLocallyNear_joinJets {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {R : (trivial T ℝ).forms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume}
    (hL : F.imaginaryForms.IsLocallyNear (F.imaginaryForms.diracOperator imaginarySymbol 0) L)
    (hR : (trivial T ℝ).forms.IsLocallyNear
      ((trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0) R)
    {K : F.forms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 2 T.volume}
    (hK : ∀ u, K (joinJets F u) = joinLp T (L.prodMap R u)) :
    F.forms.IsLocallyNear (F.forms.diracOperator (valueSymbol ℍ[ℝ]) 0) K := by
  have hD (u) : (K - F.forms.diracOperator (valueSymbol ℍ[ℝ]) 0) (joinJets F u) =
      joinLp T ((L - F.imaginaryForms.diracOperator imaginarySymbol 0).prodMap
        (R - (trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0) u) :=
    (congrArg₂ (· - ·) (hK u) (diracOperator_joinJets u)).trans (map_sub (joinLp T) _ _).symm
  constructor
  · intro θ hθ hc
    exact mem_approximable_of_sum (hL.sub_comp_jetSmul hθ hc) (hR.sub_comp_jetSmul hθ hc) fun u =>
      (congrArg (K - F.forms.diracOperator (valueSymbol ℍ[ℝ]) 0) (jetSmul_joinJets hθ u)).trans
        (hD _)
  · intro θ hθ hc
    exact mem_approximable_of_sum (hL.lpSmul_comp_sub hθ hc) (hR.lpSmul_comp_sub hθ hc) fun u =>
      (congrArg (lpSmul _ hθ) (hD u)).trans (lpSmul_joinLp hθ _)

end FurtherProofs.InstantonKnot
