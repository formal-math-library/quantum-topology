/-
The gauge classes of the flat connections of the circle bundle on the torus.
-/
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.CircleTorus
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.ClassDiffeology
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.SymplecticQuotient

/-!
# Classes of flat connections of the circle bundle on the torus

At the square of the first Chern class of the circle the gauge classes of the flat connections on
the torus are a manifold, whose smooth maps are the plots and on which the form `-2 ∫ ⟨a ∧ b⟩`
induces a symplectic form.

## Main results

* `FurtherTheorems.ChernSimonsMomentMap.exists_torusClasses`
-/

open Bundle Set ChernSimons ChernSimons.CircleTorus
open FurtherTheory.ChernSimons.TorusModuli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

attribute [local instance] torusAction classDiffeology

/-- **The classes of the flat connections on the torus** are a symplectic manifold. -/
theorem exists_torusClasses {w : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm torusBundle CircleLevel.levelForm w) {T : Set torusBundle.Connection}
    (hT : ∀ A, A ∈ T ↔
      A.1 ∈ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth) :
    letI : TopologicalSpace (torusBundle.GaugeClasses T) := Diffeology.dTopology
    T2Space (torusBundle.GaugeClasses T) ∧
    SecondCountableTopology (torusBundle.GaugeClasses T) ∧
    ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (torusBundle.GaugeClasses T))
      (_ : IsManifold (𝓡 n) ∞ (torusBundle.GaugeClasses T))
      (σ : SymplecticForm (𝓡 n) (torusBundle.GaugeClasses T)),
      (∀ (k : ℕ) (p : EuclideanSpace ℝ (Fin k) → torusBundle.GaugeClasses T),
        ContMDiff (𝓡 k) (𝓡 n) ∞ p ↔ Diffeology.IsPlot p) ∧
      ∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → T),
        torusBundle.IsSmoothFamily (fun v => (γ v).1) →
        ∀ (v x y : EuclideanSpace ℝ (Fin k)) (a b : torusBundle.Variation),
          torusBundle.HasVariation (fun v => (γ v).1) v x a →
          torusBundle.HasVariation (fun v => (γ v).1) v y b →
            σ.toFun (SurfaceBundle.GaugeClasses.mk torusBundle (γ v))
              ![mfderiv (𝓡 k) (𝓡 n) (fun v => SurfaceBundle.GaugeClasses.mk torusBundle (γ v)) v x,
                mfderiv (𝓡 k) (𝓡 n)
                  (fun v => SurfaceBundle.GaugeClasses.mk torusBundle (γ v)) v y] = w a b := by
  obtain ⟨n, _, _, _, _, _, wbar, hwbar, hsec, hmk⟩ :=
    ClassicalChernSimons.exists_symplecticQuotient CircleLevel.isUniversalPrincipalBundle_circle
      torusBundle hw isNondegenerateForm_levelForm (T := T)
      (fun A hA => ⟨(hT A).1 hA, hasSmallestStabiliser A⟩)
      (fun φ A' A hφ hA => (hT A').2 (hφ.mem_flatConnections ((hT A).1 hA)))
      fun V _ _ _ γ _ hγ => by
        rw [show γ ⁻¹' T = univ from eq_univ_of_forall fun v => (hT _).2 (hγ v).1]
        exact isOpen_univ
  exact exists_symplecticForm_of_representatives hsec (fun k γ hγ => (hmk _ γ hγ).1) hwbar
    fun k γ hγ => (hmk _ γ hγ).2

end FurtherTheorems.ChernSimonsMomentMap
