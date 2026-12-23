/-
The formula of Stokes with faces.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceInfinity
import Canon.Lemmas.Jacobi.Invariance.WallStrata

/-!
# The formula of Stokes with faces

The derivative of a weighted configuration space integral along an isotopy is minus the sum over
the sets of vertices of the integrals over the faces where they run together, each computed with
any anchor and gauge.

## Main results

* `Jacobi.Invariance.Face.setIntegral_window_eq`
* `Jacobi.Invariance.hasDerivAt_faces`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config)
open Compactification (BlowupSpace pole)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ} {V : Variation Γ u₀} {D : Diagram (Fin t) (Fin s)}
  {T : Finset (HalfEdge (Fin t) (Fin s))}

/-- A weighted form vanishes on a wall at infinity. -/
theorem Atlas.flux_eq_zero (𝔄 : Atlas V D) (hD : D.IsLoopFree) (hT : D.IsEdgeDirection T) (i : 𝔄.ι)
    (j : HalfEdge (Fin t) (Fin s)) {y : {i // i ≠ j} → ℝ} (hy : y ∈ (𝔄.chart i).wallPoints j)
    (hw : ∃ w, ((𝔄.chart i).e (insertAt j 0 y)).1 (some w) = pole) :
    (𝔄.chart i).flux hT j (u₀, insertAt j 0 y) = 0 :=
  (𝔄.chart i).flux_eq_zero_of_pole hT hD hy.2
    ((insertAt_mem_orthant j 0 y).2 ⟨le_rfl, fun k => (hy.1 k).le⟩)
    ((𝔄.chart i).card_zero_insertAt hy) (insertAt_self j 0 y) hw.choose_spec

namespace Face

variable (F : Face t s) {ρ : Config t s → ℝ} {q : (Fin s → ℝ) → ℝ} {qA : Config t s → ℝ}

/-- **The form on the window of a face is a sum over the strata of the walls of an atlas.** -/
theorem setIntegral_window (hD : D.IsLoopFree) (hT : D.IsEdgeDirection T)
    (hρ : F.IsGauge (Γ.curve u₀) ρ) (hqA : F.HasWeight (Γ.curve u₀) q qA) (𝔄 : Atlas V D)
    {v : 𝔄.ι → ℝ} (hv : ∀ i, ∀ c ∈ chartConfigs (𝔄.chart i).toCornerChart, q c.1 = v i) :
    IntegrableOn (fun c => qA c * F.density V D hT ρ c) (F.window (Γ.curve u₀) ρ) ∧
      ∫ c in F.window (Γ.curve u₀) ρ, qA c * F.density V D hT ρ c =
        ∑ i, ∑ j, (𝔄.chart i).ε * v i * ∫ y in (𝔄.chart i).stratum j F.A,
          𝔄.ρ i ((𝔄.chart i).e (insertAt j 0 y)) *
            (𝔄.chart i).flux hT j (u₀, insertAt j 0 y) := by
  have hcw := fun i => F.setIntegral_chartWindow (𝔄.chart i) hD hT hρ hqA (hv i)
    (𝔄.smooth i) (𝔄.support i) fun j _ => 𝔄.flux_eq_zero hD hT i j
  have hone : ∀ c ∈ F.window (Γ.curve u₀) ρ,
      ∑ i, 𝔄.ρ i (F.point Γ u₀ (0, c)) * (qA c * F.density V D hT ρ c) =
        qA c * F.density V D hT ρ c := fun c hc => by
    rw [← Finset.sum_mul, 𝔄.sum_eq_one _ (F.point_mem Γ u₀ hc.1), one_mul]
  have hW : MeasurableSet (F.window (Γ.curve u₀) ρ) :=
    measurableSet_window (F.isOpen_domain Γ u₀) hρ
  refine ⟨IntegrableOn.congr_fun (integrable_finsetSum _ fun i _ => (hcw i).1) hone hW, ?_⟩
  rw [← setIntegral_congr_fun hW hone, integral_finsetSum _ fun i _ => (hcw i).1]
  exact Finset.sum_congr rfl fun i _ => (hcw i).2

variable (V)

/-- The weighted form is integrable on the window. -/
theorem integrableOn_window (hD : D.IsLoopFree) (hT : D.IsEdgeDirection T)
    (hρ : F.IsGauge (Γ.curve u₀) ρ) (hq : IsSectorWeight Γ u₀ t s q)
    (hqA : F.HasWeight (Γ.curve u₀) q qA) :
    IntegrableOn (fun c => qA c * F.density V D hT ρ c) (F.window (Γ.curve u₀) ρ) := by
  obtain ⟨𝔄⟩ := exists_atlas V hD
  choose v hv using fun i => hq.exists_value (𝔄.chart i).toCornerChart
  exact (F.setIntegral_window hD hT hρ hqA 𝔄 hv).1

/-- **Faces of one set give the same integral.** -/
theorem setIntegral_window_eq (hD : D.IsLoopFree) (hT : D.IsEdgeDirection T)
    (hρ : F.IsGauge (Γ.curve u₀) ρ) (hq : IsSectorWeight Γ u₀ t s q)
    (hqA : F.HasWeight (Γ.curve u₀) q qA) {F' : Face t s} {ρ' qA' : Config t s → ℝ}
    (hA : F'.A = F.A) (hρ' : F'.IsGauge (Γ.curve u₀) ρ') (hqA' : F'.HasWeight (Γ.curve u₀) q qA') :
    ∫ c in F'.window (Γ.curve u₀) ρ', qA' c * F'.density V D hT ρ' c =
      ∫ c in F.window (Γ.curve u₀) ρ, qA c * F.density V D hT ρ c := by
  obtain ⟨𝔄⟩ := exists_atlas V hD
  choose v hv using fun i => hq.exists_value (𝔄.chart i).toCornerChart
  rw [(F.setIntegral_window hD hT hρ hqA 𝔄 hv).2, (F'.setIntegral_window hD hT hρ' hqA' 𝔄 hv).2, hA]

end Face

/-- **The formula of Stokes with faces.** -/
theorem hasDerivAt_faces (hD : D.IsLoopFree) (hT : D.IsEdgeDirection T) {q : (Fin s → ℝ) → ℝ}
    (hq : IsSectorWeight Γ u₀ t s q)
    (F : {A : Finset (Fin t ⊕ Fin s) // 2 ≤ A.card} → Face t s) (hF : ∀ A, (F A).A = A.1)
    (ρ : {A : Finset (Fin t ⊕ Fin s) // 2 ≤ A.card} → Config t s → ℝ)
    (hρ : ∀ A, (F A).IsGauge (Γ.curve u₀) (ρ A))
    (qA : {A : Finset (Fin t ⊕ Fin s) // 2 ≤ A.card} → Config t s → ℝ)
    (hqA : ∀ A, (F A).HasWeight (Γ.curve u₀) q (qA A)) :
    HasDerivAt (fun u => ∫ c in knotTupleDomain (Γ.curve u),
        q c.1 * D.knotConfigurationDensity T (Γ.curve u) c)
      (-∑ A, ∫ c in (F A).window (Γ.curve u₀) (ρ A), qA A c * (F A).density V D hT (ρ A) c) u₀ := by
  obtain ⟨𝔄⟩ := exists_atlas V hD
  choose v hv using fun i => hq.exists_value (𝔄.chart i).toCornerChart
  convert hasDerivAt_setIntegral_density hD hT 𝔄 hv using 2
  calc ∑ A, ∫ c in (F A).window (Γ.curve u₀) (ρ A), qA A c * (F A).density V D hT (ρ A) c
      = ∑ A : {A : Finset (Fin t ⊕ Fin s) // 2 ≤ A.card}, ∑ i, ∑ j, (𝔄.chart i).ε * v i *
          ∫ y in (𝔄.chart i).stratum j A.1, 𝔄.ρ i ((𝔄.chart i).e (insertAt j 0 y)) *
            (𝔄.chart i).flux hT j (u₀, insertAt j 0 y) :=
        Finset.sum_congr rfl fun A _ => by
          rw [((F A).setIntegral_window hD hT (hρ A) (hqA A) 𝔄 hv).2, hF A]
    _ = 𝔄.wallSum hT v := by
        rw [Finset.sum_comm, Atlas.wallSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [((𝔄.chart i).wallTerm_eq_sum hT (𝔄.smooth i) (𝔄.support i) j
          fun y => 𝔄.flux_eq_zero hD hT i j).2, Finset.mul_sum]

end Jacobi.Invariance
