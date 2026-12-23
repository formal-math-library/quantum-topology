/-
Every resolution of the crossings of a folded braid word has a weight.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.SamePairs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Regular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.States
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EvenLagrangian
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Operator
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PairWeight
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlaneFamily

/-!
# The weights of resolutions

Every Lagrangian submanifold that resolves the crossings has a weight with a given Lagrangian
submanifold.  The pair is shifted, so that it is compact in the planes, and the discs with poles
live in an extension of the fibre.

## Main results

* `SymplecticKhovanov.hasWeight`: **every resolution has a weight**.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov HeegaardFloer SeidelSmith Set
open scoped ContDiff Manifold Matrix.Norms.Frobenius

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace SymplecticKhovanov

variable {F : Type} [Field F] {m N : ℕ} {T K : GradedSubmanifold m}
  {L : (Fin N → Bool) → GradedSubmanifold m} {V : Set (PlaneSpace (Slice m) N)}
  {θ : PlaneSpace (Slice m) N → ℝ} {r : ℝ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (Fin (2 * m) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (2 * m) → ℂ) ∞ M]
  [IsManifold 𝓘(ℂ, Fin (2 * m) → ℂ) ω M] {ι : M → Slice m}
  {J : EndomorphismPath 𝓘(ℝ, Fin (2 * m) → ℂ) M} {degK : M → ℤ} {degL : (Fin N → Bool) → M → ℤ}
  {deg : M × (Fin N → ℂ) → ℤ}

/-- **Every resolution has a weight.** -/
theorem hasWeight (hm : 1 ≤ m) (hr : range ι = fibre m (fun k => (symmetricPoints m k : ℂ)))
    (h : IsResolution (range ι) (fibreVolume m) K.carrier K.grading (fun S => (L S).carrier)
      (fun S => (L S).grading) V θ r) (hev : HasEvenFunction V)
    (hK : IsSpherePair m (fibreVolume m) T.carrier T.grading K.carrier K.grading ι J degK)
    (hL : ∀ S, IsSpherePair m (fibreVolume m) T.carrier T.grading (L S).carrier (L S).grading ι J
      (degL S)) (hdeg : ∀ S x, deg (x, vertex S) = degL S x + N) :
    HasWeight F ι J T.carrier (fun S => (L S).carrier) V r deg := by
  have hι := hK.isKahlerEmbedding
  have hη := hK.isVolumeFormOn
  have : FiniteDimensional ℝ (Slice m) := FiniteDimensional.complexToReal _
  have : T2Space M := hι.1.isEmbedding.t2Space
  have hT := hK.isGradedLagrangian_fst
  have hTc := T.isExactPath.isCompact
  obtain ⟨C, hC, hJ⟩ := hK.isTamedStructure
  have hs0 : 0 < 2 * r := by linarith [h.pos]
  have hκ : IsKahlerEmbedding (d := 2 * m + N) (planesEmbedding (2 * r) N ι) :=
    isKahlerEmbedding_planesEmbedding hs0 hι
  have hP := h.isShiftedPair hs0 hι hη hT hTc (isStablyFramed_of_isSpherePower T.isSpherePower)
    (fun S => (hL S).isStraightPair) (fun S => (hL S).hasDegrees) hdeg
  have hrange : range (planesEmbedding (2 * r) N ι) = overPlanes (range ι) N :=
    range_planesEmbedding hs0.ne'
  have hexV : IsExactSubset (d := 2 * m + N) (planesEmbedding (2 * r) N ι)
      (planesEmbedding (2 * r) N ι ⁻¹' V) :=
    isExactSubset_preimage hκ (hrange.symm ▸ h.isGradedLagrangian) h.isClosed
  have hV := h.isResolved hι
  obtain ⟨R, A, hR, hA, hAt, hAr, hI⟩ := hV.exists_isRegularFor hι hC hJ
    (fun S => (hL S).isStraightPair) (fun S => (hL S).isRegularFor) hP.isCompact
    (isExactSubset_preimage hι hT hTc.isClosed) hs0 hexV
  have hv (k i j) : ContMDiff 𝓘(ℝ, Fin (2 * m) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x =>
      rootValue (fun k => (symmetricPoints m k : ℂ)) (ι x) k i j :=
    ((contDiff_tuple_entry k i j).comp (contDiff_const.rootValue contDiff_id)).contMDiff.comp
      hι.1.contMDiff
  refine ⟨C, R, A, hC, hJ, fun x hx => (hR x (.inl hx)).le, hA, hAt, hAr, hI, hV, hv,
    fun S hS => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  -- the target of the discs with poles
  have hμ := injective_symmetricPoints (m + 1)
  obtain ⟨P, _, _, _, _, κ, hκP, hκr⟩ := exists_isKahlerEmbedding_poleSet (n := m + 1) (by omega) hμ
  obtain ⟨X, _, _, _, _, _, _, j, i, hX⟩ := exists_isPoleTarget (by omega) hι hκP hr hκr
  have : Nonempty M := by
    obtain ⟨f, -, -, -, hf, -⟩ := T.isSpherePower
    obtain ⟨x, hx⟩ := (univ_pi_nonempty_iff (t := fun _ : Fin (m + 1) =>
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).2 fun _ =>
        NormedSpace.sphere_nonempty.2 zero_le_one
    exact ⟨(hT.1 (hf.mapsTo hx)).choose⟩
  obtain ⟨R₀, hRR₀, hL₀, hVR⟩ : ∃ R₀, R ≤ R₀ ∧ (∀ x ∈ ι ⁻¹' T.carrier, ‖ι x‖ < R₀) ∧
      ∀ p ∈ shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V), ‖ι p.1‖ ≤ R₀ := by
    obtain ⟨C', hC', hV'⟩ := hP.exists_isCompact
    obtain ⟨R', -, hR'⟩ :=
      ((hP.isCompact.union hC').image hι.1.contMDiff.continuous).isBounded.exists_pos_norm_lt
    refine ⟨max R R', le_max_left _ _, fun x hx => ?_, fun p hp => ?_⟩
    · exact (hR' _ (mem_image_of_mem ι (.inl hx))).trans_le (le_max_right _ _)
    · exact (hR' _ (mem_image_of_mem ι (.inr (hV' p hp)))).le.trans (le_max_right _ _)
  obtain ⟨𝒥, h𝒥, h𝒥p, h𝒥A, h𝒥i⟩ := exists_planeFamily hs0 hι hJ (K := {x | ‖ι x‖ ≤ R₀})
    (fun x hx => (hR x (.inl hx)).le.trans hRR₀) hA
      (hAt.mono (prod_mono (fun x hx => hx.trans hRR₀) subset_rfl))
  -- the even functions
  obtain ⟨r₁, hVe⟩ := h.exists_isEvenLagrangian (hr ▸ isRegularFibre_fibre hm hμ)
    (finrank_slice_eq_add (m + 1)) hη hev
  have hLe : IsEvenLagrangian (range ι) (fibreVolume (m + 1))
      (planesEmbedding (2 * r) N ι '' ((ι ⁻¹' T.carrier) ×ˢ antidiagonal N)) Complex.I 0 := by
    rw [← preimage_withLines hs0.ne', image_preimage_eq_of_subset (hrange ▸ fun p hp => hT.1 hp.1)]
    exact isEvenLagrangian_withLines hT hTc T.isSpherePower
  exact hX.exists_isWeight F hμ hκP hr hκr hP (hVe.mono (le_max_left r₁ 0))
    (hLe.mono (le_max_right r₁ 0)) hL₀ hVR h𝒥 h𝒥p h𝒥i (h𝒥A 0 (by norm_num)) (h𝒥A 1 (by norm_num))
      hAr hv hS fun x => vertexOf_vertex _ _

end SymplecticKhovanov
