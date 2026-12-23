/-
Diagrams in which the periodic domains have an even lower side.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.SphereEnds
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.EvenSystem
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FrameOfDiagram
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.WindingBetti

/-!
# Diagrams with an even lower side

Each closed oriented three-manifold has a Heegaard diagram of a genus greater than its first Betti
number.  So its intersection numbers are not all zero, and slides of the lower circles make the sum
of the lower coefficients even for each periodic domain.

## Main result

* `FloerTheory.TorsionNonvanishing.exists_diagram_even_lower`
-/

open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FloerTheory.GradingAgreement

namespace FloerTheory.TorsionNonvanishing

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **A diagram with an even lower side**: in each null combination of its circles the coefficients
of the lower ones have an even sum. -/
theorem exists_diagram_even_lower (o : Manifold.Orientation (𝓡 3) Y) :
    ∃ D : AnalyticDiagram o, 0 < D.genus ∧ intersectionMatrix D.lower D.upper ≠ 0 ∧
      ∀ (ha : ∀ i, Continuous (D.lower i)) (hb : ∀ i, Continuous (D.upper i)) (x y),
        IsNullCombination ha hb x y → Even (∑ i, x i) := by
  obtain ⟨g₀, hg₀⟩ := exists_forall_genus_diagram o
  obtain ⟨D₁, -⟩ := hg₀ g₀ le_rfl
  obtain ⟨D₀, hD₀⟩ := hg₀ (max g₀ (D₁.genus + 1)) (le_max_left _ _)
  have hlt : D₁.genus < D₀.genus := by omega
  have hM (D : AnalyticDiagram o) (hD : D.genus = D₀.genus) :
      intersectionMatrix D.lower D.upper ≠ 0 := fun h => hlt.not_ge <| by
    have h1 := bettiNumber_one_add_rank D
    rw [h, Matrix.rank_zero, Nat.cast_zero, add_zero, hD] at h1
    have h2 := le_self_add.trans_eq (bettiNumber_one_add_rank D₁)
    rwa [h1, Nat.cast_le] at h2
  obtain ⟨hS, ha, hb, hab⟩ := isAttachingFamily_diagram D₀
  have : CompactSpace D₀.Surface := hS.compactSpace
  obtain ⟨k, idx, c, hc, x, y, hj, htr, -, -, hbasis, heven, -⟩ := exists_evenSystem hS hb ha
    (isTransversePair_comm hab) (fun h => hM D₀ rfl <| Matrix.ext fun i j => by
      rw [intersectionMatrix_apply, algebraicIntersection_swap, ← intersectionMatrix_apply, h,
        Matrix.zero_apply, neg_zero, Matrix.zero_apply]) 1
  obtain ⟨D', hD'⟩ := exists_isRealisedBy_of_systemsJoined (by omega)
    (isRealisedBy_self D₀).conjugate hb ha hc htr hj
  obtain ⟨hgen, e, -, hl, hu, -⟩ := hD'.conjugate
  obtain ⟨-, ha', hb', -⟩ := isAttachingFamily_diagram (conjugateDiagram D')
  have hgen' : (conjugateDiagram D').genus = D₀.genus := by omega
  refine ⟨conjugateDiagram D', by omega, hM _ hgen', fun _ _ x' y' h => ?_⟩
  obtain ⟨m, n, hmn, hm, -⟩ :=
    IsNullCombination.exists_of_homeomorph e.toHomeomorph hc hb ha' hb' hl hu h
  rw [← hm, (hbasis n m fun u => (add_comm _ _).trans (hmn u)).2]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.even_sum _ fun q _ => by
    rw [← Finset.mul_sum]
    exact (heven q).mul_left _

end FloerTheory.TorsionNonvanishing
