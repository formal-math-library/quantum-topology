/-
The target of the strips with poles has complex coordinates with simple poles.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleCoordinate
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RowBounds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TargetEmbedding

/-!
# The coordinates of the target

The target of the strips with poles is covered by a fibre of the slice and by the coordinates near
the poles.  The entries of the fibre have simple poles along the new points, and the leading
coefficient of the lower left one is the inverse of the function whose zeros are these points.

## Main results

* `SymplecticKhovanov.IsPoleTarget.hasPoleCoordinates`: the coordinates of the target.
-/

open EmbeddedKahler Filter Function HeegaardFloer FurtherProofs.SeidelSmith Polynomial SeidelSmith
open Set
open scoped ContDiff Manifold Polynomial Topology

noncomputable section

namespace SymplecticKhovanov

namespace IsPoleTarget

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace N] [ChartedSpace (Fin (2 * n) → ℂ) N] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : N → Slice n} {j : M → X} {i : N → X}
  (h : IsPoleTarget ι κ j i)

include h

/-- The fibre is the complement of the poles. -/
theorem setOf_ne_zero (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) :
    {x | x ∈ range i → extend i (fun z => poleFunction n (κ z)) 0 x ≠ 0} = range j := by
  ext x
  rw [mem_ofPred_eq, ← not_iff_not, ← h.mem_and_eq_zero_iff hn hY hZ subset_rfl fun x hx =>
    (h.range_union_range.ge (mem_univ x)).resolve_left hx]
  simp

/-- The coordinates of the fibre near the poles. -/
theorem extend_apply_eq_poleMap (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) {z : N} (hz : poleFunction n (κ z) ≠ 0) :
    extend j ι 0 (i z) = poleMap (κ z) := by
  obtain ⟨x, hx⟩ := not_not.1 fun hz' => hz ((h.poleFunction_eq_zero_iff hn hY hZ z).2 hz')
  rw [← hx, h.isChartExtension.isOpenEmbedding.injective.extend_apply]
  exact ((h.apply_eq_iff x z).1 hx).2

/-- **The coordinates of the target.** -/
theorem hasPoleCoordinates [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ N] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] (hn : n ≠ 0)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) :
    HasPoleCoordinates (d := 2 * n) (extend j ι 0)
      (-LinearMap.toContinuousLinearMap (poleFunction n)) (range i)
      (extend i (fun z => poleFunction n (κ z)) 0) (extend i κ 0) := by
  have hj := h.isChartExtension
  have hFi : ∀ z, extend i (fun z => poleFunction n (κ z)) 0 (i z) = poleFunction n (κ z) :=
    fun z => h.injective.extend_apply _ _ z
  have houter := h.setOf_ne_zero hn hY hZ
  have hιx : ∀ x, extend j ι 0 (j x) = ι x := fun x =>
    hj.isOpenEmbedding.injective.extend_apply ι 0 x
  have hκz : ∀ z, extend i κ 0 (i z) = κ z := fun z => h.injective.extend_apply κ 0 z
  have hj' := h.isProperPart_range_left hι
  have hi' := h.isProperPart_range_right hκ
  have hcoeff (y : Slice n) : (blockPolynomial y 1 0).coeff (n - 1) = -poleFunction n y := by
    rw [blockPolynomial, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ one_ne_zero, zero_sub, Polynomial.coeff_neg, poleFunction_apply]
  have hpole := fun z => h.extend_apply_eq_poleMap hn hY hZ (z := z)
  refine ⟨houter ▸ hj', hi', fun x hx v => ?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := houter.subset hx
    have h1 : differentialAt (d := 2 * n) (extend j ι 0) (j x) = differentialAt ι x :=
      (hj.mfderiv_comp (((hj'.contMDiffOn _ (mem_range_self x)).contMDiffAt
        (hj'.isOpen.mem_nhds (mem_range_self x))).mdifferentiableAt (by simp))).symm.trans (by
          rw [show extend j ι 0 ∘ j = ι from funext hιx]
          rfl)
    change differentialAt (d := 2 * n) (extend j ι 0) (j x) _ =
      Complex.I • differentialAt (d := 2 * n) (extend j ι 0) (j x) v
    rw [h1]
    exact hι.2.2 x v
  · rintro _ ⟨z, rfl⟩ v
    let e : (Fin (2 * n) → ℂ) ≃L[ℝ] (Fin (2 * n) → ℂ) :=
      (h.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)
    have h1 : ∀ v, differentialAt (d := 2 * n) (extend i κ 0) (i z) (e v) = differentialAt κ z v :=
        fun v => by
      have h2 := mfderiv_comp z (((hi'.contMDiffOn _ (mem_range_self z)).contMDiffAt
        (hi'.isOpen.mem_nhds (mem_range_self z))).mdifferentiableAt (by simp))
          ((h.isLocalDiffeomorph z).mdifferentiableAt (by simp))
      rw [show extend i κ 0 ∘ i = κ from funext hκz] at h2
      exact (congrArg (fun L => L v) h2).symm
    have h2 : ∀ v, e (Complex.I • v) = Complex.I • e v := h.intertwinesPaths 0 (by simp) z
    obtain ⟨v, rfl⟩ := e.surjective v
    change differentialAt (d := 2 * n) (extend i κ 0) (i z) _ =
      Complex.I • differentialAt (d := 2 * n) (extend i κ 0) (i z) _
    rw [← h2, h1, h1]
    exact hκ.2.2 z v
  · rintro _ ⟨z, rfl⟩ h0
    rw [hFi] at h0 ⊢
    rw [hpole z h0, ← coeff_blockPolynomial_poleMap hn, hcoeff]
    rfl
  · obtain ⟨x, rfl⟩ := (h.range_union_range.ge (mem_univ x)).resolve_right hx
    rw [hιx]
    by_contra h0
    obtain ⟨z, hz⟩ := h.exists_apply_eq hn hY hZ (x := x) (by rwa [hcoeff])
    exact hx ⟨z, hz.symm⟩
  · rintro _ ⟨z, rfl⟩ hz0
    rw [hFi] at hz0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨C, hC⟩ := exists_norm_poleFunction_mul_le (m := m) ‖poleRow (κ z)‖
    have hi : Topology.IsOpenEmbedding i := .of_continuous_injective_isOpenMap
      h.isLocalDiffeomorph.isLocalHomeomorph.continuous h.injective h.isLocalDiffeomorph.isOpenMap
    refine ⟨C, ?_⟩
    rw [← hi.map_nhds_eq, eventually_map]
    filter_upwards [(hκ.1.isEmbedding.continuous.tendsto z).eventually (hC _ hz0 le_rfl)]
      with z' hz' h0
    rw [hFi] at h0 ⊢
    rw [hpole z' h0]
    exact hz' h0

end IsPoleTarget

end SymplecticKhovanov
