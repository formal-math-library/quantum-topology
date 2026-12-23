/-
Maps of plus homology that shift the rational degrees of the generators.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.HeegaardFloer.AbsoluteGrading

/-!
# The degree of a map given by coefficients

A map of complexes given by coefficients sends `[x, i]` to a sum of the pairs `[y, i - n]` for which
the coefficient of `x`, `y` and `n` is not zero.  When `deg y - deg x = r + 2 n` for all of them,
the map that it induces on `HF⁺` raises the degrees by `r`.

## Main results

* `FloerAnalysis.levelMap_mem_supported`: the terms of the image of a combination.
* `FloerAnalysis.InducesOnHomology.mem_homologyPiece`: the pieces of the homology.
* `FloerAnalysis.HasPlusDegree.map_of_inducesOnHomology`: the degree of the induced map.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

section Algebra

variable {R : Type*} [CommRing R] {G G' : Type*} {c : G → G' → ℤ → R} {L : Set ℤ}

/-- A map given by coefficients sends the combinations of the pairs in `A` to those of the pairs in
`B` when no coefficient leads from `A` out of `B`. -/
theorem levelMap_mem_supported {A : Set (G × L)} {B : Set (G' × L)}
    (h : ∀ p ∈ A, ∀ p' : G' × L, c p.1 p'.1 ((p.2 : ℤ) - p'.2) ≠ 0 → p' ∈ B) {v : G × L →₀ R}
    (hv : v ∈ Finsupp.supported R R A) : levelMap c L v ∈ Finsupp.supported R R B := by
  rw [levelMap, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
  refine finsum_induction (· ∈ Finsupp.supported R R B) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) fun p' => ?_
  by_cases h0 : c p.1 p'.1 ((p.2 : ℤ) - p'.2) = 0
  · rw [h0, Finsupp.single_zero]
    exact Submodule.zero_mem _
  · exact Finsupp.single_mem_supported R _ (h p (hv hp) p' h0)

/-- The induced map carries the piece of degree `k` into that of degree `k'` when the coefficients
lead from the one degree to the other. -/
theorem InducesOnHomology.mem_homologyPiece {cG : G → G → ℤ → R} {cG' : G' → G' → ℤ → R}
    {m : levelHomology cG L →ₗ[R[X]] levelHomology cG' L}
    (hm : InducesOnHomology (levelMap c L) m) {gr : G × L → ℤ} {gr' : G' × L → ℤ} {k k' : ℤ}
    (h : ∀ p, gr p = k → ∀ p' : G' × L, c p.1 p'.1 ((p.2 : ℤ) - p'.2) ≠ 0 → gr' p' = k')
    {g : levelHomology cG L}
    (hg : g ∈ homologyPiece (lowerLevel R G L) (levelDifferential cG L) gr k) :
    m g ∈ homologyPiece (lowerLevel R G' L) (levelDifferential cG' L) gr' k' := by
  unfold homologyPiece at hg ⊢
  induction hg using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨⟨w, hw⟩, hv, rfl⟩ := hg
    obtain ⟨v, rfl⟩ := (Module.AEval'.of (lowerLevel R G L)).surjective w
    rw [LinearEquiv.symm_apply_apply] at hv
    obtain ⟨hfv, e⟩ := hm.2.2 v hw
    refine AddSubgroup.subset_closure ⟨⟨_, hfv⟩, ?_, e.symm⟩
    rw [LinearEquiv.symm_apply_apply]
    exact levelMap_mem_supported h hv
  | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact AddSubgroup.add_mem _ hu hv
  | neg u _ hu => exact (m.map_neg u).symm ▸ AddSubgroup.neg_mem _ hu

/-- A piece of a degree that no pair has is zero. -/
theorem eq_zero_of_mem_homologyPiece {B : Type*} {U δ : Module.End R (B →₀ R)} {gr : B → ℤ} {k : ℤ}
    (h : ∀ b, gr b ≠ k) {g : polynomialHomology U δ} (hg : g ∈ homologyPiece U δ gr k) : g = 0 := by
  unfold homologyPiece at hg
  induction hg using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨⟨w, hw⟩, hv, rfl⟩ := hg
    obtain ⟨v, rfl⟩ := (Module.AEval'.of U).surjective w
    rw [LinearEquiv.symm_apply_apply] at hv
    obtain rfl : v = 0 := Finsupp.ext fun b => by
      by_contra hb
      exact h b (hv (Finsupp.mem_support_iff.2 hb))
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _)
  | zero => rfl
  | add u v _ _ hu hv => rw [hu, hv, add_zero]
  | neg u _ hu => rw [hu, neg_zero]

end Algebra

variable {deg : DegreeFamily}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
  {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
  {J : D.StructurePath} {J' : D'.StructurePath}

/-- **The degree of an induced map.**  The non-zero coefficients raise the degrees of the generators
by `r + 2 n`, the generators of the source have an integral relative grading and those of the target
a lift.  Then a class of degree `q` goes to zero or to one of degree `q + r`. -/
theorem HasPlusDegree.map_of_inducesOnHomology
    {c : D.spinGenerators s → D'.spinGenerators s' → ℤ → ZMod 2}
    {F : D.homology J .plus (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' .plus (D'.spinGenerators s')}
    (hF : InducesOnHomology (levelMap c Flavour.plus.levels) F) {r : ℚ}
    (hc : ∀ x y n, c x y n ≠ 0 → deg D' y - deg D x = r + 2 * n)
    (h0 : D.gradingIndeterminacy (D.spinGenerators s) = 0)
    (hl : ∃ M' a', IsLiftedGrading deg D' s' M' a') {q : ℚ}
    {h : D.homology J .plus (D.spinGenerators s)} (hq : HasPlusDegree deg D s J q h)
    (hne : F h ≠ 0) : HasPlusDegree deg D' s' J' (q + r) (F h) := by
  obtain ⟨M, a, k, hM, hk, rfl⟩ := hq
  obtain ⟨M', a', hM'⟩ := hl
  rw [AnalyticDiagram.homologyDegree, h0] at hk
  have key : ∀ p : D.spinGenerators s × Flavour.plus.levels,
      levelResidue 0 (fun x : D.spinGenerators s => M x.1) p = k % (0 : ℕ) →
      ∀ p' : D'.spinGenerators s' × Flavour.plus.levels, c p.1 p'.1 ((p.2 : ℤ) - p'.2) ≠ 0 →
        ((levelDegree (fun y : D'.spinGenerators s' => M' y.1) p' : ℤ) : ℚ) =
          k + a + r - a' := fun p hp p' hp' => by
    have e := hc _ _ _ hp'
    rw [hM.2 _ p.1.2, hM'.2 _ p'.1.2] at e
    have e' : k = M p.1 + 2 * p.2 := by simpa [levelResidue, levelDegree] using hp.symm
    rw [e', levelDegree]
    push_cast at e ⊢
    linarith
  by_cases hk' : ∃ k' : ℤ, (k' : ℚ) = k + a + r - a'
  · obtain ⟨k', hk'⟩ := hk'
    refine ⟨M', a', k', hM', hF.mem_homologyPiece (fun p hp p' hp' => ?_) hk, by rw [hk']; ring⟩
    rw [levelResidue, Int.cast_injective ((key p hp p' hp').trans hk'.symm)]
  · exact absurd (eq_zero_of_mem_homologyPiece (gr := fun _ => 0) (k := 1) (fun _ => zero_ne_one)
      (hF.mem_homologyPiece (fun p hp p' hp' => (hk' ⟨_, key p hp p' hp'⟩).elim) hk)) hne

end FloerAnalysis

end
