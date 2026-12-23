/-
Symplectic quotients that are manifolds.
-/
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.ClassDiffeology
import Canon.FurtherTheorems.ChernSimonsMomentMap

/-!
# Symplectic quotients that are manifolds

If the smooth maps to a manifold structure on a symplectic quotient are the plots, then smooth
families of zeros of the moment map determine the smooth maps from the quotient and its tangent
vectors.  A symplectic quotient is a symplectic manifold if the classes of the zeros are a manifold
with smooth local choices of representatives and with a symplectic form that the given two-form
induces.

## Main results

* `FurtherTheorems.ChernSimonsMomentMap.SymplecticQuotient.contMDiff_iff`: the smooth maps.
* `FurtherTheorems.ChernSimonsMomentMap.SymplecticQuotient.exists_tangentFamily`: the tangent vectors.
* `FurtherTheorems.ChernSimonsMomentMap.isSymplecticManifold_of_representatives`
-/

open Bundle Set ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ} {S : Set P.Connection}

namespace SymplecticQuotient

variable {n : ℕ} [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) (SymplecticQuotient μ S)]
  [smooth : IsManifold (𝓡 n) ∞ (SymplecticQuotient μ S)]
  (hplot : ∀ (k : ℕ) (p : EuclideanSpace ℝ (Fin k) → SymplecticQuotient μ S),
    ContMDiff (𝓡 k) (𝓡 n) ∞ p ↔ Diffeology.IsPlot p)

include hplot

/-- If the smooth maps to the manifold are the plots, the smooth maps from it are those that are
smooth along smooth families of zeros of the moment map. -/
theorem contMDiff_iff {F K N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [TopologicalSpace N] [ChartedSpace K N]
    (f : SymplecticQuotient μ S → N) :
    ContMDiff (𝓡 n) J ∞ f ↔ ∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → {A ∈ S | μ A = 0}),
      P.IsSmoothFamily (fun v => (γ v).1) → ContMDiff (𝓡 k) J ∞ fun v => f (mk (γ v)) := by
  refine ⟨fun hf k γ hγ => hf.comp ((hplot k _).2 (isPlot_mk hγ)), fun hf => ?_⟩
  let _ : TopologicalSpace (P.GaugeClasses {A ∈ S | μ A = 0}) := instTopologicalSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (P.GaugeClasses {A ∈ S | μ A = 0}) := charts
  have : IsManifold (𝓡 n) ∞ (P.GaugeClasses {A ∈ S | μ A = 0}) := smooth
  exact contMDiff_of_families (exists_representatives hplot) (hf n)

/-- If the smooth maps to the manifold are the plots, every tangent vector is the derivative of the
classes of a smooth family of zeros of the moment map. -/
theorem exists_tangentFamily (m : SymplecticQuotient μ S) :
    ∃ (γ : EuclideanSpace ℝ (Fin n) → {A ∈ S | μ A = 0}) (v : EuclideanSpace ℝ (Fin n)),
      P.IsSmoothFamily (fun v => (γ v).1) ∧ mk (γ v) = m ∧
      Function.Surjective (mfderiv (𝓡 n) (𝓡 n) (fun v => mk (γ v)) v) := by
  let _ : TopologicalSpace (P.GaugeClasses {A ∈ S | μ A = 0}) := instTopologicalSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (P.GaugeClasses {A ∈ S | μ A = 0}) := charts
  have : IsManifold (𝓡 n) ∞ (P.GaugeClasses {A ∈ S | μ A = 0}) := smooth
  exact exists_tangent_family (exists_representatives hplot) m

end SymplecticQuotient

/-- **The symplectic quotient is a symplectic manifold** if the classes of the set `T` of the zeros
of the moment map are a manifold with smooth local choices of representatives and a symplectic form
that the given two-form induces. -/
theorem isSymplecticManifold_of_representatives {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    {T : Set P.Connection} (hT : T = {A ∈ S | μ A = 0}) {n : ℕ}
    [TopologicalSpace (P.GaugeClasses T)] [T2Space (P.GaugeClasses T)]
    [SecondCountableTopology (P.GaugeClasses T)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (P.GaugeClasses T)]
    [IsManifold (𝓡 n) ∞ (P.GaugeClasses T)]
    (hsec : ∀ m, ∃ (U : Set (P.GaugeClasses T)) (s : P.GaugeClasses T → T), IsOpen U ∧ m ∈ U ∧
      (∀ x ∈ U, SurfaceBundle.GaugeClasses.mk P (s x) = x) ∧
      ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : P.GaugeClasses T × TangentBundle P.IQ P.bundle.E =>
          @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ))
    (hmk : ∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → T), P.IsSmoothFamily (fun v => (γ v).1) →
      ContMDiff (𝓡 k) (𝓡 n) ∞ fun v => SurfaceBundle.GaugeClasses.mk P (γ v))
    {β : (m : P.GaugeClasses T) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 n) β ∧ Manifold.extDeriv (𝓡 n) β = 0 ∧
      ∀ m v, (∀ u, β m ![v, u] = 0) → v = 0)
    (hw : ∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → T), P.IsSmoothFamily (fun v => (γ v).1) →
      ∀ (v x y : EuclideanSpace ℝ (Fin k)) (a b : P.Variation),
        P.HasVariation (fun v => (γ v).1) v x a → P.HasVariation (fun v => (γ v).1) v y b →
          β (SurfaceBundle.GaugeClasses.mk P (γ v))
            ![mfderiv (𝓡 k) (𝓡 n) (fun v => SurfaceBundle.GaugeClasses.mk P (γ v)) v x,
              mfderiv (𝓡 k) (𝓡 n) (fun v => SurfaceBundle.GaugeClasses.mk P (γ v)) v y] = w a b) :
    IsSymplecticManifold w μ S := by
  subst hT
  exact exists_symplecticForm_of_representatives hsec hmk hβ hw

end FurtherTheorems.ChernSimonsMomentMap
