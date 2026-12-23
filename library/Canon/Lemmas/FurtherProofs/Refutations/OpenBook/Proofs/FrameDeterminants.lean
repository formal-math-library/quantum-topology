/-
The intersection matrices of the families of a frame for the surgery triangle.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.FrameSign
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TripleRelations

/-!
# The intersection matrices of a frame

In the quadruple of a frame for the surgery triangle the determinants of the intersection matrices
of the lower circles with the other three families add up.  If the lower circles and the meridian
family have a periodic domain, the determinant of this pair is zero.  So the lower circles and the
longitude family present an integral homology sphere when the lower circles and the middle family
do.

## Main results

* `FurtherProofs.OpenBook.det_eq_zero_of_isPeriodicDomain`: pairs with a periodic domain.
* `FurtherProofs.OpenBook.isUnit_det_families`: the statement above.
-/

open scoped Manifold ContDiff
open Set Function Matrix Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily Manifold3
  FloerAnalysis FloerAnalysis.Surgery FloerTheory.AbsoluteGrading FloerTheory.NegativeDefinite
  FloerTheory.TorsionNonvanishing

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Two systems with a periodic domain** that is not zero have a singular intersection matrix. -/
theorem det_eq_zero_of_isPeriodicDomain {d : ℕ} {a b : Fin d → Circle → S} {z : S}
    (hS : _root_.Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hab : IsTransversePair a b) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P)
    (hne : ∃ p ∉ circleSet a ∪ circleSet b, P p ≠ 0) :
    (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det = 0 := by
  have := hS.compactSpace
  by_contra hdet
  obtain ⟨x, y, hxy, -, -, h0⟩ := exists_null_jumps hS ha hb hab hP
  have hsum : ∑ i, (Sum.elim (fun i => (x i : ℚ)) fun i => (y i : ℚ)) i •
      Sum.elim (fun i => circleClass ℚ (circleMap (ha.1 i)))
        (fun i => circleClass ℚ (circleMap (hb.1 i))) i = 0 := by
    refine LinearMap.ext fun u => ?_
    have h := LinearMap.congr_fun ((isNullCombination_iff _ _ x y).1 hxy) u
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply,
      sum_smul_circleClass_apply, LinearMap.zero_apply]
    exact_mod_cast h
  have h := Fintype.linearIndependent_iff.1
    (linearIndependent_circleClass_sum ha hb hab hdet) _ hsum
  obtain ⟨p, hp, hp0⟩ := hne
  exact hp0 (h0 (fun i => Int.cast_eq_zero.1 (h (Sum.inl i)))
    (fun i => Int.cast_eq_zero.1 (h (Sum.inr i))) p hp)

variable {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {Q K : Set S}
  {circ : S → Fin (t + 1)} {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}
  {q : S → ZMod 4 → S}

/-- **The determinants of a frame**: the lower circles present an integral homology sphere with the
longitude family when they do with the middle family and have a periodic domain with the meridian
family. -/
theorem isUnit_det_families (hs : F.IsSmall Q K circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet F.lower) (circleSet F.meridianSystem) {F.base} P)
    (hne : ∃ p ∉ circleSet F.lower ∪ circleSet F.meridianSystem, P p ≠ 0)
    (hdet : IsUnit (Matrix.of fun i j =>
      algebraicIntersection (F.lower i) (F.middleSystem hε hε' j)).det) {l : Fin 4} (h0 : l ≠ 0)
    (h1 : l ≠ 1) : IsUnit (Matrix.of fun i j =>
      algebraicIntersection (F.lower i) (F.families hε hε' l j)).det := by
  have := hS.compactSpace
  obtain ⟨n₀, n₁, -, -⟩ := hs.base_notMem
  have t₁ := isTransversePair_families hs (i := 0) (j := 1) (by decide)
  have t₂ := isTransversePair_families hs (i := 0) (j := 2) (by decide)
  have t₃ := isTransversePair_families hs (i := 0) (j := 3) (by decide)
  have hA := det_eq_zero_of_isPeriodicDomain hS
    ⟨F.lower_isSmoothEmbedding, F.lower_disjoint, F.lower_isPreconnected, n₀⟩
    ⟨F.isSmoothEmbedding_meridianSystem, F.disjoint_meridianSystem, hc 1 (by decide), n₁⟩ t₁ hP hne
  set A := Matrix.of fun i j => algebraicIntersection (F.lower i) (F.meridianSystem j)
  set B := Matrix.of fun i j => algebraicIntersection (F.lower i) (F.middleSystem hε hε' j)
  have hB : B = A.updateCol (Fin.last t) fun i => B i (Fin.last t) := by
    ext i j
    rcases eq_or_ne j (Fin.last t) with rfl | hj
    · rw [updateCol_self]
    · rw [updateCol_ne hj]
      exact algebraicIntersection_lower_middle hs i j hj
  have hC : (Matrix.of fun i j => algebraicIntersection (F.lower i) (F.longitudeSystem ε j)) =
      A.updateCol (Fin.last t)
        ((fun i => B i (Fin.last t)) + fun i => A i (Fin.last t)) := by
    ext i j
    rcases eq_or_ne j (Fin.last t) with rfl | hj
    · rw [updateCol_self]
      exact (algebraicIntersection_middle_last_add F hε hs.lt_half hs.le_radius
        F.lower_isSmoothEmbedding t₁ t₂ t₃ i).symm
    · rw [updateCol_ne hj]
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      exact algebraicIntersection_longitude_castSucc F hε hs.lt_half F.lower_isSmoothEmbedding t₁ t₃
        i j
  fin_cases l
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact hdet
  · show IsUnit (Matrix.of fun i j => algebraicIntersection (F.lower i) (F.longitudeSystem ε j)).det
    rwa [hC, det_updateCol_add, updateCol_eq_self, ← hB, hA, add_zero]

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
