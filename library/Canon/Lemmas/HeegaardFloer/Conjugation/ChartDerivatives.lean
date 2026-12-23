/-
Derivatives of diffeomorphisms and of intertwined endomorphism fields in charts.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives in charts

For the linearised equation under conjugation: the derivative of a diffeomorphism read in charts,
and the derivative of the relation `A' (G z) ∘ DG z = -DG z ∘ A z` between the coefficients of two
fields that a map `G` carries to one another with the opposite sign.

## Main results

* `HeegaardFloer.Conjugation.fderiv_chartMap_extChartAt`: the derivative in arbitrary charts.
* `HeegaardFloer.Conjugation.fderiv_relation`: the derivative of the relation.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace HeegaardFloer
namespace Conjugation

open FloerAnalysis PathCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X X' : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace X'] [ChartedSpace E X'] {Φ : X → X'}
  [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ X']

/-- The derivative of a map read in two charts, after that of the first chart, is the derivative
of the second chart after that of the map. -/
theorem fderiv_chartMap_extChartAt (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) {x₀ m : X} {x₁ : X'}
    (hm : m ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (hm' : Φ m ∈ (extChartAt 𝓘(ℝ, E) x₁).source)
    (v : E) :
    fderiv ℝ (chartMap Φ x₀ x₁) (extChartAt 𝓘(ℝ, E) x₀ m)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) m v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ m)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ m v) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) 1 X' := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hy : extChartAt 𝓘(ℝ, E) x₀ m ∈ chartMapDomain (E := E) Φ x₀ x₁ := by
    refine ⟨(extChartAt 𝓘(ℝ, E) x₀).map_source hm, ?_⟩
    rw [mem_preimage, Function.comp_apply, (extChartAt 𝓘(ℝ, E) x₀).left_inv hm,
      ← extChartAt_source 𝓘(ℝ, E)]
    exact hm'
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) m :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hm)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartMap Φ x₀ x₁) (extChartAt 𝓘(ℝ, E) x₀ m) :=
    (((contDiffOn_chartMap hΦ x₀ x₁).contDiffAt
      ((isOpen_chartMapDomain hΦ.continuous x₀ x₁).mem_nhds hy)).differentiableAt
        (by simp)).mdifferentiableAt
  have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁) (Φ m) :=
    mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hm')
  have heq : chartMap Φ x₀ x₁ ∘ extChartAt 𝓘(ℝ, E) x₀ =ᶠ[𝓝 m]
      extChartAt 𝓘(ℝ, E) x₁ ∘ Φ := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hm] with q hq
    simp only [chartMap, Function.comp_apply, (extChartAt 𝓘(ℝ, E) x₀).left_inv hq]
  have h := heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp m h2 h1, mfderiv_comp m h3 ((hΦ m).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at h
  exact congrArg (fun L : E →L[ℝ] E => L v) h

/-- In the preferred charts the derivative of a map is its differential. -/
theorem fderiv_chartMap_self (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (m : X) (v : E) :
    fderiv ℝ (chartMap Φ m (Φ m)) (extChartAt 𝓘(ℝ, E) m m) v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ m v := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) 1 X' := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := fderiv_chartMap_extChartAt hΦ (mem_extChartAt_source m) (mem_extChartAt_source (Φ m)) v
  rw [mfderiv_extChartAt_self, mfderiv_extChartAt_self] at h
  exact h

/-- At the centre of the chart the coefficients of a family are the family. -/
theorem coefficients_self (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (m : X) (s : ℝ) (v : E) : coefficients J m (s, extChartAt 𝓘(ℝ, E) m m) v = J s m v := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hA := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E))
    ((extChartAt 𝓘(ℝ, E) m).map_source (mem_extChartAt_source m))
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hA
  have hm : (extChartAt 𝓘(ℝ, E) m).symm (extChartAt 𝓘(ℝ, E) m m) = m :=
    (extChartAt 𝓘(ℝ, E) m).left_inv (mem_extChartAt_source m)
  have hid : ∀ (q : X) (_ : q = m) (w : E),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) m) q w = w := by
    rintro q rfl w
    rw [mfderiv_extChartAt_self]
    rfl
  have hB : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) m).symm (extChartAt 𝓘(ℝ, E) m m) v = v :=
    (hid _ hm _).symm.trans (ContinuousLinearMap.ext_iff.1 hA v)
  have key : ∀ (q : X) (_ : q = m) (w : E), J s q w = J s m w := by
    rintro q rfl w
    rfl
  exact (hid _ hm _).trans ((key _ hm _).trans (congrArg (J s m) hB))

/-- **The derivative of the relation between fields that `G` carries to one another with the
opposite sign.** -/
theorem fderiv_relation {G : E → E} {A A' : E → E →L[ℝ] E} {c : E} (hG : ContDiffAt ℝ ∞ G c)
    (hA : DifferentiableAt ℝ A c) (hA' : DifferentiableAt ℝ A' (G c))
    (h : ∀ᶠ z in 𝓝 c, ∀ v, A' (G z) (fderiv ℝ G z v) = -fderiv ℝ G z (A z v)) (η U : E) :
    fderiv ℝ A' (G c) (fderiv ℝ G c η) (fderiv ℝ G c U) =
      -(A' (G c) (fderiv ℝ (fderiv ℝ G) c η U)) - fderiv ℝ (fderiv ℝ G) c η (A c U) -
        fderiv ℝ G c (fderiv ℝ A c η U) := by
  have hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) c) c :=
    ((hG.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      (by simp)).hasFDerivAt
  have hG1 : HasFDerivAt G (fderiv ℝ G c) c := (hG.differentiableAt (by simp)).hasFDerivAt
  have hl := (hA'.hasFDerivAt.comp c hG1).clm_apply (hD.clm_apply (hasFDerivAt_const U c))
  have hr := (hD.clm_apply (hA.hasFDerivAt.clm_apply (hasFDerivAt_const U c))).neg
  have key := congrArg (fun L : E →L[ℝ] E => L η)
    (hl.unique (hr.congr_of_eventuallyEq (h.mono fun z hz => hz U)))
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    _root_.zero_apply, map_zero, zero_add, _root_.neg_apply, neg_add] at key
  have := eq_sub_of_add_eq' key
  rw [this]
  abel

end Conjugation
end HeegaardFloer
