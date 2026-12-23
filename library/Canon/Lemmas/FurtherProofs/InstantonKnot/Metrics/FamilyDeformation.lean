/-
The deformation operators for a family of Riemannian metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilySection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.OperatorFamily

/-!
# Deformation operators for the metrics of a family

Let the metrics of a smooth family be equal to the given one off a compact set.  The deformation
operators of a connection for these metrics depend smoothly on the parameter, as operators from the
one-forms of class `L²_1` to `L²`.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.exists_contDiff_deformation`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {G : Λ → T.Stretch}

/-- The components of a smooth one-form along the frames of a smooth family. -/
private theorem isSmoothFamily_components (hG : MetricFrame.IsSmoothFamily G)
    (ha : F.forms.IsSmooth a) :
    F.forms.IsSmoothFamily univ fun l => (G l).components a := fun k => by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ((PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2
    fun i => contMDiffOn_finsetSum (t := Finset.univ) fun j _ => (hG k i j).smul
      (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) j).contMDiff.comp_contMDiffOn (ha k)).comp
        contMDiffOn_snd fun z hz => hz.2))).congr fun z _ => PiLp.ext fun i => ?_
  exact F.read_components (G z.1) k a z.2 i

/-- The deformation operators at a smooth one-form. -/
private theorem isSmoothFamily_deformation (hG : MetricFrame.IsSmoothFamily G)
    (hA : F.forms.IsSmooth A) (ha : F.forms.IsSmooth a) : F.values.IsSmoothFamily univ fun l =>
      (F.stretch (G l)).deformation ((G l).components A) ((G l).components a) := by
  have h1 := isSmoothFamily_components hG ha
  have h2 := (isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol).isSmoothFamily
    (((hG.isFamily_stretch F.toMetricBundle).forms hG).isSmoothFamily_gradient hG (F := F.forms)
      (fun _ _ _ => rfl) h1)
  have h3 := F.isParallelPairing_formBracket.isSmoothFamily (isSmoothFamily_components hG hA) h1
  refine (h2.add h3).congr fun l _ x => ?_
  rw [QuaternionBundle.deformation_eq]
  exact congrArg (· + PropertyP.formBracket _ _) (symbolMap_apply (valueSymbol ℍ[ℝ])
    ((F.stretch (G l)).forms.gradient ((G l).components a) x)).symm

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {K : Set M}

/-- The coefficients of the deformation operators. -/
private theorem exists_isFieldFamily (hG : MetricFrame.IsSmoothFamily G) (hK : IsCompact K)
    (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (hA : F.forms.IsSmooth A) :
    ∃ (Y : Λ → M → ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
      (Z : Λ → M → (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ]),
      F.imaginaryForms.IsFieldFamily F.values K Y ∧
        F.imaginaryForms.forms.IsFieldFamily F.values K Z ∧
          ∀ l w, F.imaginaryForms.IsSmooth w → ∀ x, (F.stretch (G l)).deformation
            ((G l).components A) ((G l).components fun y => toForm (w y)) x -
              F.deformation A (fun y => toForm (w y)) x =
                Y l x (w x) + Z l x (F.imaginaryForms.gradient w x) := by
  choose R _ _ hR0 hR using fun l => F.exists_deriv_components (V := ℍ[ℝ]) (G := G l) hK (h l)
  let ι : ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := toForm.toContinuousLinearMap
  let Y (l : Λ) (x : M) : ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
    ∑ i, valueSymbol ℍ[ℝ] i ∘L R l i x ∘L ι +
      PropertyP.formBracket ((G l).components A x) ∘L (G l).componentMap ℍ[ℝ] x ∘L ι -
        PropertyP.formBracket (A x) ∘L ι
  let Z (l : Λ) (x : M) : (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ]
      PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
    ∑ i, valueSymbol ℍ[ℝ] i ∘L (∑ j, (G l).toFun x i j • (G l).componentMap ℍ[ℝ] x ∘L ι ∘L
      PiLp.proj 2 (fun _ : Fin 4 => ImaginaryForm 4) j -
        ι ∘L PiLp.proj 2 (fun _ : Fin 4 => ImaginaryForm 4) i)
  have key (l : Λ) (w) (hw : F.imaginaryForms.IsSmooth w) (x : M) :
      (F.stretch (G l)).deformation ((G l).components A)
          ((G l).components fun y => toForm (w y)) x - F.deformation A (fun y => toForm (w y)) x =
          Y l x (w x) + Z l x (F.imaginaryForms.gradient w x) := by
    have h1 (i : Fin 4) :
        (F.stretch (G l)).forms.deriv i ((G l).components fun y => toForm (w y)) x =
        ∑ j, (G l).toFun x i j • (G l).componentMap ℍ[ℝ] x (ι (F.imaginaryForms.deriv j w x)) +
          R l i x (ι (w x)) := by
      refine (hR l x _ ((QuaternionBundle.isConnection_toForm (F := F) hw).1.isDiffAt x) i).trans ?_
      exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => congrArg (fun a => (G l).toFun x i j •
        (G l).componentMap ℍ[ℝ] x a) (QuaternionBundle.isParallel_toForm.deriv (hw.isDiffAt x) j))
    have h2 (i : Fin 4) : F.forms.deriv i (fun y => toForm (w y)) x =
        ι (F.imaginaryForms.deriv i w x) :=
      QuaternionBundle.isParallel_toForm.deriv (hw.isDiffAt x) i
    have h3 : (G l).components (fun y => toForm (w y)) x = (G l).componentMap ℍ[ℝ] x (ι (w x)) :=
      ((G l).componentMap_apply (fun y => toForm (w y)) x).symm
    rw [QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq]
    simp only [h1, h2, h3, Y, Z, map_add, map_sum, map_smul, Finset.sum_add_distrib,
      _root_.sub_apply, _root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, map_sub, Finset.sum_sub_distrib, PiLp.proj_apply,
      MetricBundle.gradient_apply]
    have h4 : toForm (w x) = ι (w x) := rfl
    rw [h4]
    abel
  have h1 (l : Λ) {x : M} (hx : x ∉ K) (a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
      (G l).componentMap ℍ[ℝ] x a = a := by
    refine PiLp.ext fun i => ?_
    rw [(G l).componentMap_apply fun _ => a, (G l).components_apply, h l x hx]
    simp [Matrix.one_apply]
  obtain ⟨hY, hZ⟩ := MetricBundle.isFieldFamily_of_operator (F := F.imaginaryForms) (F' := F.values)
    (A := Y) (Z := Z) hK
    (fun l x hx => ContinuousLinearMap.ext fun a => by
      have h2 : (G l).components A x = A x := ((G l).componentMap_apply A x).symm.trans (h1 l hx _)
      simp [Y, hR0 l x hx, h1 l hx, h2])
    (fun l x hx => ContinuousLinearMap.ext fun a => by
      simp only [Z, _root_.sum_apply, ContinuousLinearMap.comp_apply, _root_.sub_apply,
        _root_.smul_apply, PiLp.proj_apply, h1 l hx]
      simp [h l x hx, Matrix.one_apply])
    fun w hw => by
      have h2 := (QuaternionBundle.isConnection_toForm (F := F) hw).1
      have h3 : F.values.IsSmooth (F.deformation A fun y => toForm (w y)) :=
        MetricBundle.isSmooth_iff.2 fun x =>
          QuaternionBundle.isSmoothAt_deformation (hA.isSmoothAt x) (h2.isSmoothAt x)
      exact ((isSmoothFamily_deformation hG hA h2).sub h3.isSmoothFamily).congr fun l _ x =>
        (key l w hw x).symm
  exact ⟨Y, Z, hY, hZ, key⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ Λ]

/-- **The deformation operators for the metrics of a smooth family**, less that for the given one,
are a smooth map of the parameter to the operators on one-forms of class `L²_1`. -/
theorem MetricFrame.IsSmoothFamily.exists_contDiff_deformation (hG : MetricFrame.IsSmoothFamily G)
    (hK : IsCompact K) (h : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (hA : F.forms.IsSmooth A) :
    ∃ B : Λ → F.imaginaryForms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 2 T.volume,
      ContDiff ℝ ∞ B ∧ ∀ (l : Λ) (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4),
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
  rw [key l w hJ.isSmooth x]
  exact h1.trans (congrArg₂ (· + ·) (h2.trans (congrArg _ h4)) (h3.trans (congrArg _ h5)))

end FurtherProofs.InstantonKnot
