/-
A tame perturbation of the Chern-Simons-Dirac functional is a smooth map of Sobolev spaces of paths.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.LineDerivatives
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Curves
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Extension

/-!
# Tame perturbations on spaces of paths

A tame perturbation applied at every time is a smooth map on the completion of the smooth paths of
pairs for the `L²_k` norm on `[0, 1] × Y`, for `k ≥ 2`, and the derivatives of this map are given on
smooth paths by those of the perturbation.

## Main results

* `FurtherProofs.MonopoleKnot.exists_contDiff_slicewise`: the smooth map.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open FarTopology.InstantonClosed (exists_derivatives_of_smooth_families)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The derivative of order `m` of the map that applies `q` at every time, on smooth paths. -/
def IsSmoothMap.onPaths (hq : IsSmoothMap q) {m : ℕ} (h : Fin m → smoothPaths Y)
    (z : smoothPaths Y) : smoothPaths Y :=
  ⟨slicewiseDerivative q (fun i => (h i).1) z.1,
    isSmoothFamily_fieldDerivative hq (fun i => (h i).2) z.2⟩

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  [CompactSpace Y] {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [CompleteSpace Z] {k : ℕ}

/-- Tame perturbations take smooth families of pairs to smooth families. -/
theorem _root_.MonopoleFloer.IsTame.isSmoothMap (hq : IsTame he u q) : IsSmoothMap q := hq.smooth

/-- **A tame perturbation is a smooth map** on the `L²_k` completion of the smooth paths of
pairs. -/
theorem exists_contDiff_slicewise (hq : IsTame he u q) (hk : 2 ≤ k) {ι : smoothPaths Y →ₗ[ℝ] X}
    (hd : DenseRange ι) (hι : ∀ z, ‖ι z‖ = pathNormNat e k z.1) {κ : smoothPaths Y →ₗ[ℝ] Z} {C : ℝ}
    (hκ : ∀ z, ‖κ z‖ ≤ C * pathNormNat e k z.1) : ∃ G : X → Z, ContDiff ℝ ∞ G ∧
      ∀ (m : ℕ) (z : smoothPaths Y) (h : Fin m → smoothPaths Y),
        iteratedFDeriv ℝ m G (ι z) (fun i => ι (h i)) = κ (hq.isSmoothMap.onPaths h z) := by
  set Q : ∀ {m : ℕ} (_ : Fin m → smoothPaths Y), smoothPaths Y → smoothPaths Y := fun h z =>
    hq.isSmoothMap.onPaths h z
  have hκf := isContinuousOnFamilies_of_pathNormNat_le he hκ
  obtain ⟨d, h0, hd1, -, -⟩ := exists_derivatives_of_smooth_families
    (f := fun z : smoothPaths Y => κ (Q Fin.elim0 z)) fun n a b => by
      refine contDiff_apply_family hκf (hq.isSmoothMap.isSmoothFamily_apply ?_)
      have h := isSmoothFamily_add (isSmoothFamily_comp a.2 contDiff_snd) (isSmoothFamily_sum
        Finset.univ fun k : Fin n => isSmoothFamily_smul (isSmoothFamily_comp (b k).2 contDiff_snd)
          ((contDiff_apply ℝ ℝ k).comp contDiff_fst :
            ContDiff ℝ ∞ fun p : (Fin n → ℝ) × ℝ => p.1 k))
      simpa using h
  have hdQ : ∀ m z (h : Fin m → smoothPaths Y), d m z h = κ (Q h z) := fun m => by
    induction m with
    | zero => exact fun z h => (h0 z h).trans (by rw [Subsingleton.elim h Fin.elim0])
    | succ m ih =>
      intro z h
      have h1 := hd1 m z (h 0) (Fin.tail h)
      simp only [ih, Fin.cons_self_tail] at h1
      refine h1.unique (hasDerivAt_apply_family hκf ?_ fun t => rfl)
      exact isSmoothFamily_fieldDerivative hq.isSmoothMap (P := ℝ × ℝ)
        (fun i => isSmoothFamily_comp (Fin.tail h i).2 contDiff_snd)
        (isSmoothFamily_add (isSmoothFamily_comp z.2 contDiff_snd)
          (isSmoothFamily_smul (isSmoothFamily_comp (h 0).2 contDiff_snd) contDiff_fst))
  have hκ' : ∀ z, ‖κ z‖ ≤ max C 0 * pathNormNat e k z.1 := fun z => (hκ z).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hC : 0 ≤ max C 0 := le_max_right _ _
  obtain ⟨G, hG, hGf, hGd⟩ := exists_contDiff_extension_of_cauchy ι hd _ d h0 hd1
    (fun m z => by
      obtain ⟨K, hK⟩ := (hq.smooth_sobolev k hk (m + 1)).1 z.1 z.2
      refine ⟨max C 0 * K, fun h => ?_⟩
      simp only [hdQ, hι, mul_assoc]
      exact (hκ' _).trans (mul_le_mul_of_nonneg_left (hK _ fun i => (h i).2) hC))
    (fun m z hz ε hε => by
      have hz' := cauchySeq_iff_tendsto_dist_atTop_0.1 hz
      simp only [dist_eq_norm, ← map_sub, hι] at hz'
      filter_upwards [(hq.smooth_sobolev k hk (m + 1)).2 (fun i => (z i).1) (fun i => (z i).2) hz'
        (ε / (max C 0 + 1)) (by positivity)] with p hp h
      have hP : 0 ≤ ∏ i, ‖ι (h i)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
      rw [hdQ, hdQ, ← map_sub]
      refine (hκ' _).trans ((mul_le_mul_of_nonneg_left (hp _ fun i => (h i).2) hC).trans ?_)
      simp only [← hι]
      rw [← mul_assoc, ← mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hP
      rw [div_le_iff₀ (by positivity)]
      nlinarith)
  exact ⟨G, hG, fun m z h => (hGd m z h).trans (hdQ m z h)⟩

end FurtherProofs.MonopoleKnot
