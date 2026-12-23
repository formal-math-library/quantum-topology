/-
Elliptic uniformly degenerate operators with square matrices as coefficients.
-/
import Canon.Gauge.NahmPole.UniformlyDegenerate
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.ExtensionChange
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Uniformly degenerate operators of square matrices

An operator `∑ A_μ (y ∂_μ u) + B u` with smooth square matrices is elliptic uniformly degenerate
exactly when its matrix polynomial is invertible, up to the boundary.
-/

noncomputable section

namespace KapustinWitten

open Set
open scoped Manifold ContDiff Matrix

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {N : Type*} [Fintype N] [DecidableEq N]
  {L : (Coord → N → ℝ) → Coord → N → ℝ}

/-- **The usual definition.** Let `L u = ∑ A_μ (y ∂_μ u) + B u` where `0 < y`, for square matrices
that are smooth on the chart, up to `y = 0`.  Then `L` is elliptic uniformly degenerate with smooth
coefficients exactly when `∑ A_μ (-i k_μ)` is invertible for all `k ≠ 0`, at all points of the
chart, those with `y = 0` included. -/
theorem isEllipticUniformlyDegenerateOn_iff_isUnit (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    {A : Fin 4 → Coord → Matrix N N ℝ} {B : Coord → Matrix N N ℝ}
    (hA : ∀ μ i j, ContDiffOn ℝ ∞ (fun z => A μ z i j) (domain φ))
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) (domain φ))
    (hL : ∀ u : Coord → N → ℝ, ∀ z ∈ domain φ, 0 < z 3 → DifferentiableAt ℝ u z →
      L u z = ∑ μ, A μ z *ᵥ (z 3 • fderiv ℝ u z (Pi.single μ 1)) + B z *ᵥ u z) :
    IsEllipticUniformlyDegenerateOn φ L ∞ ↔ ∀ z ∈ domain φ, ∀ k : Fin 4 → ℝ, k ≠ 0 →
      IsUnit (∑ μ, (-Complex.I * k μ) • (A μ z).map Complex.ofReal) := by
  have hs {M : Coord → Matrix N N ℝ} (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z => M z i j) (domain φ)) :
      ContDiffOn ℝ ∞ (fun z => (M z).mulVecLin.toContinuousLinearMap) (domain φ) :=
    contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun i => by
      simpa [Matrix.mulVec, dotProduct] using
        ContDiffOn.sum fun j _ => (hM i j).mul contDiffOn_const
  have hk (z : Coord) (k : Fin 4 → ℝ) : (Function.Bijective fun p => ∑ μ, k μ • A μ z *ᵥ p) ↔
      IsUnit (∑ μ, (-Complex.I * k μ) • (A μ z).map Complex.ofReal) := by
    have h1 : (fun p => ∑ μ, k μ • A μ z *ᵥ p) = (∑ μ, k μ • A μ z).mulVec := funext fun p => by
      simp [Matrix.sum_mulVec, Matrix.smul_mulVec]
    have h2 : ∑ μ, (-Complex.I * k μ) • (A μ z).map Complex.ofReal =
        (-Complex.I) • (∑ μ, k μ • A μ z).map Complex.ofRealHom := by
      ext i j
      simp [Finset.mul_sum, mul_assoc, Matrix.sum_apply]
    rw [h1, Function.Bijective, Matrix.mulVec_injective_iff_isUnit,
      Matrix.mulVec_surjective_iff_isUnit, and_self, Matrix.isUnit_iff_isUnit_det,
      Matrix.isUnit_iff_isUnit_det, h2, Matrix.det_smul, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    simp [Complex.I_ne_zero]
  refine ⟨fun h z hz k hk0 => (hk z k).1 ?_, fun h => ⟨hφ, _, _, fun μ => hs (hA μ), hs hB,
    (hs hB).mono inter_subset_left, fun u z hz hy hu => hL u z hz hy hu,
    fun z hz k hk0 => (hk z k).2 (h z hz k hk0)⟩⟩
  obtain ⟨-, a, b, ha, -, -, h0, hbij⟩ := h
  have e (μ : Fin 4) (v : N → ℝ) : A μ z *ᵥ v = a μ z v := by
    refine (show EqOn (fun x => A μ x *ᵥ v) (fun x => a μ x v) (domain φ ∩ {x | 0 < x 3}) from
      fun x hx => ?_).of_subset_closure (t := domain φ)
      (((hs (hA μ)).continuousOn.clm_apply continuousOn_const))
      ((ha μ).continuousOn.clm_apply continuousOn_const) inter_subset_left
      ComparisonTheorems.IteratedEdge.domain_subset_closure hz
    obtain ⟨u, hu, hu0, hu1⟩ := exists_function_jet x (0 : N → ℝ) (Pi.single μ v)
    have e := (hL u x hx.1 hx.2 hu).symm.trans (h0 u x hx.1 hx.2 hu)
    simp only [hu0, hu1, map_zero, add_zero, Matrix.mulVec_zero] at e
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp),
      Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)] at e
    exact smul_right_injective (N → ℝ) (ne_of_gt hx.2) (by simpa [Matrix.mulVec_smul] using e)
  simpa [e] using hbij z hz k hk0

end KapustinWitten
