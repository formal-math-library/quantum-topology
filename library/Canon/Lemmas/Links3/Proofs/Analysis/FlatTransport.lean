import Canon.Lemmas.Analysis.FlatTransport.Path
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Canon.Published3.Analysis.ChenSeries
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Iterated integrals and transport of complex forms

The iterated integrals, series and transports of `FlatTransport` belong to forms on a complex normed
space. They are the official ones, of the form with its real scalars; the transport of a flat form
along a path in an open set is its official transport there.

## Main results

* `Published3.Links.coef_eq_iteratedIntegral`, `Published3.Links.series_eq_chenSeries`
* `Published3.Links.isParallelTransport_iff_eq_transport`
-/

open Set MeasureTheory
open scoped Manifold ContDiff

namespace Published3.Links

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedRing B] [NormedAlgebra ℂ B]

/-- A complex form on a complex normed space, with its real scalars. -/
noncomputable def realForm (η : E → E →L[ℂ] B) (z : E) : TangentSpace 𝓘(ℝ, E) z →L[ℝ] B :=
  (η z).restrictScalars ℝ

/-- A complex form on an open set of a complex normed space, with its real scalars. -/
noncomputable def openForm (η : E → E →L[ℂ] B) (U : TopologicalSpace.Opens E) (z : U) :
    TangentSpace 𝓘(ℝ, E) z →L[ℝ] B :=
  (η z).restrictScalars ℝ

/-- The velocity of a curve in a normed space is its derivative. -/
private theorem mfderiv_one (c : ℝ → E) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t (1 : ℝ) : E) = deriv c t := by
  rw [← fderiv_apply_one_eq_deriv]
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) mfderiv_eq_fderiv

/-- **The iterated integrals agree.** -/
theorem coef_eq_iteratedIntegral (η : E → E →L[ℂ] B) (c : ℝ → E) (a : ℝ) (k : ℕ) (t : ℝ) :
    FlatTransport.coef η c a k t = iteratedIntegral 𝓘(ℝ, E) (realForm η) c a k t := by
  induction k generalizing t with
  | zero => exact FlatTransport.coef_zero η c a t
  | succ k ih =>
    rw [FlatTransport.coef_succ, iteratedIntegral]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ih]
    exact congrArg (fun v => _ * η (c s) v) (mfderiv_one c s).symm

/-- **The series of the iterated integrals agree.** -/
theorem series_eq_chenSeries (η : E → E →L[ℂ] B) (c : ℝ → E) (a t : ℝ) :
    FlatTransport.series η c a t = chenSeries 𝓘(ℝ, E) (realForm η) c a t :=
  PowerSeries.ext fun k => by
    rw [FlatTransport.coeff_series, coef_eq_iteratedIntegral, chenSeries, PowerSeries.coeff_mk]

section Transport

variable {η : E → E →L[ℂ] B} {U : TopologicalSpace.Opens E} {β : ℝ → U}

/-- The form of an open set on the velocity of a curve. -/
private theorem openForm_mfderiv {t : ℝ} (hβ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β t) :
    openForm η U (β t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β t (1 : ℝ)) =
      η (β t) (deriv (fun s => (β s : E)) t) := by
  have hU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) (β t) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp_apply t hU hβ (1 : ℝ)
  rw [Manifold.mfderiv_opens_subtype_val] at h
  rw [← mfderiv_one]
  exact congrArg (η (β t)) h.symm

/-- Forms can be integrated along a smooth curve in an open set. -/
private theorem isCurve (hβ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ β (Icc 0 1)) :
    FlatTransport.IsCurve (fun s => (β s : E)) 0 1 := by
  have hc : ContDiffOn ℝ ∞ (fun s => (β s : E)) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_subtype_val.comp_contMDiffOn hβ)
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun s => (β s : E)) t := fun t ht =>
    (hc.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
  refine ⟨zero_le_one, hc.continuousOn, ⟨∅, countable_empty, fun t ht => hd t ht.1⟩, ?_⟩
  refine (ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    (hc.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) (by simp))).congr_uIoo fun t ht => ?_
  rw [uIoo_of_le zero_le_one] at ht
  exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

/-- The series of a smooth curve in an open set is that of the curve in the whole space. -/
theorem chenSeries_opens (hβ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ β (Icc 0 1)) :
    chenSeries 𝓘(ℝ, E) (openForm η U) β 0 1 = FlatTransport.series η (fun s => (β s : E)) 0 1 := by
  have key : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, iteratedIntegral 𝓘(ℝ, E) (openForm η U) β 0 k t =
      FlatTransport.coef η (fun s => (β s : E)) 0 k t := by
    intro k
    induction k with
    | zero => exact fun t _ => (FlatTransport.coef_zero η _ 0 t).symm
    | succ k ih =>
      intro t ht
      rw [iteratedIntegral, FlatTransport.coef_succ]
      refine intervalIntegral.integral_congr_Ioo_of_le ht.1 fun s hs => ?_
      have hs1 : Icc (0 : ℝ) 1 ∈ nhds s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
      simp only [ih s (mem_of_mem_nhds hs1)]
      exact congrArg (_ * ·)
        (openForm_mfderiv ((hβ.contMDiffAt hs1).mdifferentiableAt (by simp)))
  refine PowerSeries.ext fun k => ?_
  rw [FlatTransport.coeff_series, ← key k 1 ⟨zero_le_one, le_rfl⟩, chenSeries, PowerSeries.coeff_mk]

/-- **The transport of a flat form agrees**: along a path in an open set its official transport is
the product of the series of the segments of a fine subdivision. -/
theorem isParallelTransport_iff_eq_transport [CompleteSpace B] (h : FlatTransport.IsFlat η U)
    {x y : U} (γ : Path x y) (T : PowerSeries B) :
    IsParallelTransport 𝓘(ℝ, E) (openForm η U) γ T ↔
      T = FlatTransport.transport η U fun s => (γ.extend s : E) := by
  have key : IsParallelTransport 𝓘(ℝ, E) (openForm η U) γ
      (FlatTransport.transport η U fun s => (γ.extend s : E)) := by
    intro β ⟨F⟩ hβ
    have hp : ∀ (p : Path x y) (s : unitInterval), (∀ t, F (s, t) = p t) →
        (fun t : ℝ => (F (projIcc 0 1 zero_le_one s, projIcc 0 1 zero_le_one t) : E)) =
          fun t => (p.extend t : E) := fun p s hs => funext fun t => by
      rw [projIcc_val]
      exact congrArg Subtype.val (hs _)
    have hF := FlatTransport.transport_eq_of_homotopy h U.isOpen
      (H := fun q => (F (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2) : E))
      (by fun_prop) (fun _ _ => Subtype.coe_prop _) (fun s _ => by simp) (fun s _ => by simp)
    rw [chenSeries_opens hβ, ← (isCurve hβ).transport_eq_series h U.isOpen
      fun _ _ => Subtype.coe_prop _]
    exact (congrArg _ (hp β 0 F.apply_zero)).symm.trans (hF.trans (congrArg _ (hp γ 1 F.apply_one)))
  refine ⟨fun hT => ?_, fun hT => hT ▸ key⟩
  obtain ⟨_, β, hf, -, hβ, hγ⟩ := Manifold.exists_contMDiff_path_homotopic (I := 𝓘(ℝ, E)) γ
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ β.extend (Icc 0 1) :=
    hf.contMDiffOn.congr fun t ht => (β.extend_apply ht).trans (hβ _)
  exact (hT β hγ hs).symm.trans (key β hγ hs)

end Transport

end Published3.Links
