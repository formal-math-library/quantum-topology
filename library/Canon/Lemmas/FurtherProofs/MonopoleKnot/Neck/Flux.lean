/-
The flux of the first Chern class along a parallel unit field.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.TopDegree
import Canon.Lemmas.SeibergWitten.AreaPrimitive

/-!
# The flux along a parallel field

A parallel unit field is closed as a one-form.  So the flux along it of the curvature of a
connection on the determinant line does not depend on the connection: it is the flux of the
curvature of the base connection, minus the area form of the sphere pulled back by the direction
of the field that gives the spin-c structure.

## Main definitions and results

* `FurtherProofs.MonopoleKnot.IsParallelUnit.frameCurl_eq_zero`: a parallel field is closed.
* `FurtherProofs.MonopoleKnot.chernFlux`: the flux.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.integral_starCurvature`: it is that of every
  connection.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The exterior derivative of a parallel one-form vanishes, as an identity between numbers: `c`
are the structure constants, `S` the spin connection, `q` the value and `d` the derivatives. -/
theorem curl_eq_zero_of_parallel {c : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hc : ∀ i j k, c i j k = -c j i k) {Γ : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ i j k, Γ i j k = (c i j k - c j k i + c k i j) / 2) {S : Fin 3 → ℍ[ℝ]}
    (hS : ∀ i, S i = ⟨0, Γ i 1 2, Γ i 2 0, Γ i 0 1⟩) {q : ℍ[ℝ]} (hq : q.re = 0)
    {d : Fin 3 → ℍ[ℝ]} (hd : ∀ i, d i = (1 / 2 : ℝ) • (q * S i - S i * q)) (k : Fin 3) :
    imCoord (k + 2) (d (k + 1)) - imCoord (k + 1) (d (k + 2))
      - ∑ l, c (k + 1) (k + 2) l * imCoord l q = 0 := by
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  have c0 : ∀ i k, c i i k = 0 := fun i k => by linarith [hc i i k]
  have h0 : ∀ i, (S i).re = 0 := fun i => by rw [hS]
  have h1 : ∀ i, (S i).imI = Γ i 1 2 := fun i => by rw [hS]
  have h2 : ∀ i, (S i).imJ = Γ i 2 0 := fun i => by rw [hS]
  have h3 : ∀ i, (S i).imK = Γ i 0 1 := fun i => by rw [hS]
  simp only [hd, imCoord_apply, Fin.sum_univ_three, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, h0, h1, h2, h3, hΓ, hq]
  fin_cases k <;> simp [e11, e12, e21, e22, c0, hc 1 0, hc 2 1, hc 0 2] <;> ring

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {N : M → ℍ[ℝ]}

/-- **A parallel field is closed.** -/
theorem IsParallelUnit.frameCurl_eq_zero (hN : IsParallelUnit he N) (k : Fin 3) (x : M) :
    frameCurl he (fun i y => imCoord i (N y)) k x = 0 := by
  have hd : ∀ i j, frameDeriv e i (fun y => imCoord j (N y)) x = imCoord j (frameDeriv e i N x) :=
    fun i j => frameDeriv_clm_apply e i (imCoord j) (hN.contMDiff.mdifferentiableAt (by simp))
  rw [frameCurl, hd, hd]
  exact curl_eq_zero_of_parallel (c := fun i j m => structureFunction he i j m x)
    (fun i j k => Manifold.structureFunction_swap he i j k x)
    (Γ := fun i j k => frameLeviCivitaCoeff he i j k x) (fun i j k => rfl)
    (S := fun i => spinCoeff he i x) (fun i => rfl)
    (re_eq_zero_and_norm_eq_one (hN.mul_self x)).1 (fun i => hN.frameDeriv_eq i x) k

end General

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The curvature is the exterior derivative of the one-form minus the area form of the sphere,
pulled back by the direction of the field. -/
theorem starCurvature_eq_frameCurl_sub
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (a : Y → Fin 3 → ℝ) (x : Y) (k : Fin 3) :
    starCurvature he u a x k = frameCurl he (fun i y => a y i) k x -
      areaComponent e (direction he u) (k + 1) (k + 2) x := rfl

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The flux along `N` of the curvature of the base connection of the field `u`. -/
def chernFlux (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (N : Y → ℍ[ℝ]) : ℝ :=
  -∫ x, ∑ k : Fin 3, imCoord k (N x) * areaComponent e (direction he u) (k + 1) (k + 2) x
    ∂frameVolume e

variable [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {a : Y → Fin 3 → ℝ} {N : Y → ℍ[ℝ]}

/-- **The flux of the curvature along a parallel field** does not depend on the connection. -/
theorem IsParallelUnit.integral_starCurvature (hN : IsParallelUnit he N)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    ∫ x, ∑ k, starCurvature he u a x k * imCoord k (N x) ∂frameVolume e = chernFlux he u N := by
  have hNk : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => imCoord l (N y) := fun l =>
    (imCoord l).contMDiff.comp hN.contMDiff
  obtain ⟨h1, h2⟩ := integral_sum_mul_frameCurl he hNk (contMDiff_pi_space.1 ha)
    hN.frameCurl_eq_zero
  have h3 : Continuous fun x => ∑ k, starCurvature he u a x k * imCoord k (N x) :=
    continuous_finsetSum _ fun k _ =>
      (continuous_starCurvature hdir ha k).mul (hNk k).continuous
  have := isLocallyFiniteMeasure_frameVolume he
  have h4 : Integrable (fun x => ∑ k, starCurvature he u a x k * imCoord k (N x))
      (frameVolume e) := h3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [chernFlux, eq_neg_iff_add_eq_zero, ← h2]
  have h5 : (fun x => ∑ k : Fin 3, imCoord k (N x) *
      areaComponent e (direction he u) (k + 1) (k + 2) x) = fun x =>
      ∑ k, imCoord k (N x) * frameCurl he (fun i y => a y i) k x -
        ∑ k, starCurvature he u a x k * imCoord k (N x) := funext fun x => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [starCurvature_eq_frameCurl_sub]
    ring
  rw [h5, integral_sub h1 h4]
  ring

end FurtherProofs.MonopoleKnot

end
