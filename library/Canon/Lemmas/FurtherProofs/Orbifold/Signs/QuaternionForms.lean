/-
One-forms with values in the quaternions are sums of imaginary and of real ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.QuaternionForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.JetValues
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.PathEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexEnds

/-!
# Imaginary and real parts of one-forms

One-forms with values in the quaternions are sums of one-forms with imaginary and with real values.
Products with self-dual two-forms and the principal part of the instanton equation respect this.

## Main definitions

* `FurtherProofs.Orbifold.joinLp T`: pairs of square integrable one-forms with imaginary and
  with real values are forms with values in the quaternions.
* `FurtherProofs.Orbifold.joinJets F`: the same for one-forms of class `L²_1`.

## Main result

* `FurtherProofs.Orbifold.isLocallyNear_joinJets`: operators with the principal part of the
  instanton equation.
-/

open scoped ContDiff Quaternion
open Manifold MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm formProduct formProduct_scalarForm imaginaryPart
  imaginaryPart_scalarForm imaginaryPart_toForm imaginaryProduct imaginarySymbol map_join
  mem_approximable_of_sum reForm reForm_scalarForm reForm_toForm scalarForm scalarForm_valueSymbol
  toForm toForm_add_scalarForm toForm_imaginaryProduct toForm_imaginarySymbol valueSymbol)
open FurtherProofs.PropertyP (lpSmul coeFn_lpSmul)
open FurtherProofs.Orbifold.MetricBundle (pairJets trivial mapJets jetValue_mapJets
  jetValue_pairJets jetValue_jetSmul)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

theorem isParallel_scalarForm : IsParallel (trivial T ℝ).forms F.forms scalarForm.toLinearMap :=
  InstantonKnot.isParallel_scalarForm (F := F.onCover)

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
  (hθ : T.IsBoundedCutoff θ)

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

variable [I.Boundaryless]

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

end FurtherProofs.Orbifold
