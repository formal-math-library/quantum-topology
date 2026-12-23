/-
Thinned tubes of a link.
-/
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Thinned tubes

A tube that is thinned radially preserves the orientation that the tube preserves, and tubes thin
down into any neighbourhood of the link.

## Main results

* `Export.SphereGluing.preservesOrientation_squeeze`, `Export.SphereGluing.exists_squeeze_subset`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Export.SphereGluing

open Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L L' : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {T' : Knot.Tube L'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {g : Y → M}

/-- The radial shrinking of the discs of the solid torus is smooth. -/
theorem contDiff_shrinkTorus {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, Knot.radialShrink s p.2) :=
  contDiff_fst.prodMk (Knot.contDiff_radialShrink (g := fun _ : ℝ × ℂ => s) contDiff_const
    contDiff_snd fun _ => hs)

/-- The derivative at the core of the shrinking in the disc coordinate. -/
theorem hasFDerivAt_radialShrink_snd (s : ℝ) :
    HasFDerivAt (fun p : ℝ × ℂ => Knot.radialShrink s p.2)
      ((ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
      ((0 : ℝ), (0 : ℂ)) := by
  have h : HasFDerivAt (Knot.radialShrink s) (ContinuousLinearMap.id ℝ ℂ)
      (Prod.snd ((0 : ℝ), (0 : ℂ))) := Knot.hasFDerivAt_radialShrink_zero s
  exact h.comp _ hasFDerivAt_snd

omit [T2Space Y] in
/-- A thinned tube preserves the orientation that the tube preserves. -/
theorem preservesOrientation_squeeze (hT : T.PreservesOrientation oY) (s : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) : (T.squeeze s hs).PreservesOrientation oY := fun i => by
  refine (T.squeeze s hs).preserves_of_preservesAt i (x₀ := (0, 0)) ?_
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, Knot.radialShrink (s i) p.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (0, 0) := by
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => Knot.radialShrink (s i) p.2)
        ((ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (0, 0) :=
      hasFDerivAt_radialShrink_snd (s i)
    exact (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℂ)))).prodMk h2
  have hF : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (fun p : ℝ × ℂ => (p.1, Knot.radialShrink (s i) p.2)) (0, 0) := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [hd.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact one_pos
  exact (hT i _).comp hF ((T.contMDiff_self i).mdifferentiableAt (by simp))
    ((contDiff_shrinkTorus (hs i)).contMDiff.mdifferentiableAt (by simp))

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Some thinning of a tube lies in any given open set around the link. -/
theorem exists_squeeze_subset (T : Knot.Tube L) {O : Fin n → Set Y} (hO : ∀ i, IsOpen (O i))
    (hLO : ∀ i t, L i t ∈ O i) :
    ∃ (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i), ∀ i p, T.squeeze s hs i p ∈ O i := by
  have key : ∀ i, ∃ δ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ w : ℂ, ‖w‖ < δ →
      T i (t, w) ∈ O i := fun i => by
    have hV : IsOpen (T i ⁻¹' O i) := (hO i).preimage (T.contMDiff_self i).continuous
    have hsub : Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({0} : Set ℂ) ⊆ T i ⁻¹' O i := by
      rintro ⟨t, w⟩ ⟨-, hw⟩
      obtain rfl : w = 0 := hw
      simpa [T.core] using hLO i t
    obtain ⟨u, v, -, hv, htu, h0v, huv⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hV hsub
    obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
    exact ⟨δ, hδ, fun t ht w hw => huv ⟨htu ht, hδv (mem_ball_zero_iff.2 hw)⟩⟩
  choose δ hδ h using key
  refine ⟨fun i => (δ i ^ 2)⁻¹, fun i => (inv_pos.2 (pow_pos (hδ i) 2)).le, fun i p => ?_⟩
  obtain ⟨t, w⟩ := p
  rw [Knot.Tube.squeeze_apply]
  set v := Knot.radialShrink (δ i ^ 2)⁻¹ w
  have hv : ‖v‖ < δ i := by
    have h1 : (δ i ^ 2)⁻¹ * Complex.normSq v < 1 :=
      Knot.mul_normSq_radialShrink_lt (inv_pos.2 (pow_pos (hδ i) 2)).le w
    rw [Complex.normSq_eq_norm_sq, inv_mul_lt_one₀ (pow_pos (hδ i) 2)] at h1
    exact lt_of_pow_lt_pow_left₀ 2 (hδ i).le h1
  have hper : Function.Periodic (fun a => T i (a, v)) (2 * Real.pi) := fun a => T.periodic i a v
  obtain ⟨a, ha, hav⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
  rw [show T i (t, v) = T i (a, v) from hav]
  exact h i a (Ico_subset_Icc_self ha) v hv

end Export.SphereGluing
