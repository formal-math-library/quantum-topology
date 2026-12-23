/-
The deformation operators for a family of Riemannian metrics on an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.OperatorFamily

/-!
# Deformation operators for the metrics of a family

Let the metrics of a smooth family on an orbifold be equal to the given one off a compact set.  The
deformation operators of a connection for these metrics depend smoothly on the parameter, as
operators from the one-forms of class `L²_1` to `L²`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.deformation_lift`: the deformation operator on the
  manifold over the orbifold.
* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.exists_contDiff_deformation`: the operators
  for the metrics of a family.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm toForm valueSymbol)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4}

/-- The deformation operator on the manifold over the orbifold. -/
theorem QuaternionBundle.deformation_lift (F : QuaternionBundle T)
    (A a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : X) :
    F.onCover.deformation (A ∘ proj) (a ∘ proj) (lift x) = F.deformation A a x := by
  rw [InstantonKnot.QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq,
    Function.comp_apply, Function.comp_apply, proj_lift]
  rfl

variable [I.Boundaryless] {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch} [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {K : Set X}

/-- The coefficients of the deformation operators. -/
private theorem exists_isFieldFamily (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (hA : F.forms.IsSmooth A) :
    ∃ (Y : Λ → X → ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
      (Z : Λ → X → (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ]),
      F.imaginaryForms.IsFieldFamily F.values K Y ∧
        F.imaginaryForms.forms.IsFieldFamily F.values K Z ∧
          ∀ l w, F.onCover.imaginaryForms.IsSmooth w → ∀ y, (F.onCover.stretch
            (G l).cover).deformation ((G l).cover.components (A ∘ proj))
              ((G l).cover.components fun z => toForm (w z)) y -
                F.onCover.deformation (A ∘ proj) (fun z => toForm (w z)) y =
                  Y l (proj y) (w y) + Z l (proj y) (F.onCover.imaginaryForms.gradient w y) := by
  choose R _ _ hR0 hR using
    fun l => MetricBundle.exists_deriv_cover_components (F := F.toMetricBundle) hK (h l)
  let ι : ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := toForm.toContinuousLinearMap
  let Y (l : Λ) (x : X) : ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
    ∑ i, valueSymbol ℍ[ℝ] i ∘L R l i x ∘L ι +
      PropertyP.formBracket ((G l).components A x) ∘L (G l).componentMap ℍ[ℝ] x ∘L ι -
        PropertyP.formBracket (A x) ∘L ι
  let Z (l : Λ) (x : X) : (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ]
      PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
    ∑ i, valueSymbol ℍ[ℝ] i ∘L (∑ j, (G l).toFun x i j • (G l).componentMap ℍ[ℝ] x ∘L ι ∘L
      PiLp.proj 2 (fun _ : Fin 4 => ImaginaryForm 4) j -
        ι ∘L PiLp.proj 2 (fun _ : Fin 4 => ImaginaryForm 4) i)
  have key (l : Λ) (w) (hw : F.onCover.imaginaryForms.IsSmooth w) (y : Cover I X) :
      (F.onCover.stretch (G l).cover).deformation ((G l).cover.components (A ∘ proj))
        ((G l).cover.components fun z => toForm (w z)) y -
          F.onCover.deformation (A ∘ proj) (fun z => toForm (w z)) y =
            Y l (proj y) (w y) + Z l (proj y) (F.onCover.imaginaryForms.gradient w y) := by
    have h1 (i : Fin 4) :
        (F.onCover.stretch (G l).cover).forms.deriv i ((G l).cover.components fun z => toForm (w z))
          y = ∑ j, (G l).toFun (proj y) i j • (G l).componentMap ℍ[ℝ] (proj y)
            (ι (F.onCover.imaginaryForms.deriv j w y)) + R l i (proj y) (ι (w y)) := by
      refine (hR l y _ ((InstantonKnot.QuaternionBundle.isConnection_toForm hw).1.isDiffAt y)
        i).trans ?_
      exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => congrArg
        (fun a => (G l).toFun (proj y) i j • (G l).componentMap ℍ[ℝ] (proj y) a)
          (InstantonKnot.QuaternionBundle.isParallel_toForm.deriv (hw.isDiffAt y) j))
    have h2 (i : Fin 4) : F.onCover.forms.deriv i (fun z => toForm (w z)) y =
        ι (F.onCover.imaginaryForms.deriv i w y) :=
      InstantonKnot.QuaternionBundle.isParallel_toForm.deriv (hw.isDiffAt y) i
    have h3 : (G l).cover.components (fun z => toForm (w z)) y =
        (G l).componentMap ℍ[ℝ] (proj y) (ι (w y)) :=
      ((G l).cover.componentMap_apply (fun z => toForm (w z)) y).symm
    have h4 : (G l).cover.components (A ∘ proj) y = (G l).components A (proj y) := rfl
    rw [InstantonKnot.QuaternionBundle.deformation_eq,
      InstantonKnot.QuaternionBundle.deformation_eq]
    simp only [h1, h2, h3, h4, Y, Z, map_add, map_sum, map_smul, Finset.sum_add_distrib,
      _root_.sub_apply, _root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, map_sub, Finset.sum_sub_distrib, PiLp.proj_apply,
      InstantonKnot.MetricBundle.gradient_apply, Function.comp_apply]
    have h5 : toForm (w y) = ι (w y) := rfl
    rw [h5]
    abel
  have h1 (l : Λ) {x : X} (hx : x ∉ K) (a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
      (G l).componentMap ℍ[ℝ] x a = a :=
    ((G l).componentMap_apply (fun _ => a) x).trans ((G l).components_of_eq_one _ (h l x hx))
  obtain ⟨hY, hZ⟩ := MetricBundle.isFieldFamily_of_operator (F := F.imaginaryForms) (F' := F.values)
    (A := Y) (Z := Z) hK
    (fun l x hx => ContinuousLinearMap.ext fun a => by
      simp [Y, hR0 l x hx, h1 l hx, (G l).components_of_eq_one A (h l x hx)])
    (fun l x hx => ContinuousLinearMap.ext fun a => by
      simp only [Z, _root_.sum_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply,
        _root_.smul_apply, PiLp.proj_apply, h1 l hx]
      simp [h l x hx, Matrix.one_apply])
    fun w hw => by
      have h2 := (InstantonKnot.QuaternionBundle.isConnection_toForm (F := F.onCover) hw).1
      have h3 : F.onCover.values.IsSmooth
          (F.onCover.deformation (A ∘ proj) fun z => toForm (w z)) :=
        InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
          InstantonKnot.QuaternionBundle.isSmoothAt_deformation
            (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hA y) (h2.isSmoothAt y)
      exact ((InstantonKnot.QuaternionBundle.isSmoothFamily_deformation (F := F.onCover) hG
        (InstantonKnot.MetricBundle.IsSmooth.isSmoothFamily hA) h2.isSmoothFamily).sub
          h3.isSmoothFamily).congr fun l _ y => (key l w hw y).symm
  exact ⟨Y, Z, hY, hZ, key⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ Λ]

/-- **The deformation operators for the metrics of a smooth family**, less that for the given one,
are a smooth map of the parameter to the operators on one-forms of class `L²_1`. -/
theorem MetricFrame.IsSmoothFamily.exists_contDiff_deformation (hG : MetricFrame.IsSmoothFamily G)
    (hK : IsCompact K) (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (hA : F.forms.IsSmooth A) :
    ∃ B : Λ → F.imaginaryForms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 2 T.volume,
      ContDiff ℝ ∞ B ∧ ∀ (l : Λ) (J : F.imaginaryForms.jets) (w : X → ImaginaryForm 4),
        F.imaginaryForms.IsJet J.1 w → ∀ᵐ x ∂T.volume, B l J x = (F.stretch (G l)).deformation
          ((G l).components A) ((G l).components fun y => toForm (w y)) x -
            F.deformation A (fun y => toForm (w y)) x := by
  obtain ⟨Y, Z, hY, hZ, key⟩ := exists_isFieldFamily hG hK h hA
  refine ⟨fun l => hY.lpMap l ∘L F.imaginaryForms.jetValue +
    hZ.lpMap l ∘L F.imaginaryForms.jetGradient,
      (hY.contDiff_lpMap.clm_comp contDiff_const).add (hZ.contDiff_lpMap.clm_comp contDiff_const),
        fun l J w hJ => ?_⟩
  filter_upwards [Lp.coeFn_add (hY.lpMap l (F.imaginaryForms.jetValue J))
      (hZ.lpMap l (F.imaginaryForms.jetGradient J)),
    hY.coeFn_lpMap l (F.imaginaryForms.jetValue J),
    hZ.coeFn_lpMap l (F.imaginaryForms.jetGradient J), hJ.fst_ae_eq, hJ.snd_ae_eq]
    with x h1 h2 h3 h4 h5
  have h6 := key l (w ∘ proj) hJ.isSmooth (lift x)
  rw [Function.comp_apply, proj_lift] at h6
  rw [← QuaternionBundle.deformation_lift F,
    ← QuaternionBundle.deformation_lift (F.stretch (G l))]
  have h7 := h1.trans (congrArg₂ (· + ·) (h2.trans (congrArg _ h4)) (h3.trans (congrArg _ h5)))
  exact h7.trans h6.symm

end FurtherProofs.Orbifold
