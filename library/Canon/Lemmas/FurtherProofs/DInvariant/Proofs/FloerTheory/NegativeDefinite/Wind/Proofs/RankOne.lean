import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.TripleSignature
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Crossing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.MiddleClass

/-!
# Pairing zero means no jump across the longitude

A circle of the middle family in a band is homotopic to the core, so its intersection number
with every meridian circle is zero, as is that of a core with the longitude of the middle family.
Hence the intersection number of two triply periodic domains is a product of their coefficients
at the last circles.  A domain whose symmetrised product with one of nonzero square is zero
therefore has coefficient zero at the longitude and takes one value at all basepoints of the
pushed frame (Ozsváth and Szabó, Lemma 2.19).

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.algebraicIntersection_meridian_middle_eq_zero`:
  the numbers.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.eq_zero_at_pushPoint_of_pairing`: the
  domain vanishes there. -/

open scoped Manifold ContDiff Real

open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Winding
  FloerAnalysis.GenusDetection FurtherProofs.DInvariant.FloerAnalysis.GenusDetection
  FloerTheory.GradingAgreement FurtherProofs.DInvariant.FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {t : ℕ} {ε : ℝ}

/-- **A middle circle of a band has intersection number zero with every meridian circle.** -/
theorem algebraicIntersection_meridian_middle_castSucc (F : TriangleFrame S t) (hε : 0 < ε)
    (hε' : ε < 1 / 2) (hr : ε ≤ F.radius) (i : Fin (t + 1)) (j : Fin t) :
    algebraicIntersection (F.meridianSystem i)
      (F.middleSystem hε (by linarith) (Fin.castSucc j)) = 0 := by
  have hβe := F.isSmoothEmbedding_meridianSystem i
  have hγe := F.isSmoothEmbedding_middleSystem hε (by linarith) hr (Fin.castSucc j)
  obtain ⟨u, hu⟩ := exists_isDualMap hβe
  rw [← degree_eq_algebraicIntersection hβe hγe
    (fun s r e h0 => (F.crosses_upper hε hε' hr).1 i (Fin.castSucc j) s r e
      (not_not.1 fun hne => by
        rw [crossingSign_eq_lineSign hne] at h0; exact Units.ne_zero _ h0)) hu]
  have hβj := (F.isSmoothEmbedding_meridianSystem (Fin.castSucc j)).isEmbedding.continuous
  have hγj := hγe.isEmbedding.continuous
  have hdeg := degree_band_graph F j (h := fun s => ε * Real.sin s) (by fun_prop)
    (fun s => by simp) u (by simpa [TriangleFrame.middleSystem] using hγj)
    (by simpa [TriangleFrame.meridianSystem] using hβj)
  have hdeg' : Circle.degree (u.comp ⟨_, hγj⟩) = Circle.degree (u.comp ⟨_, hβj⟩) := by
    simpa [TriangleFrame.middleSystem, TriangleFrame.meridianSystem] using hdeg
  rw [hdeg']
  rcases eq_or_ne i (Fin.castSucc j) with rfl | hne
  · exact hu.degree_self _
  · exact hu.degree_of_disjoint _ (F.disjoint_meridianSystem hne.symm)

/-- **Of the intersection numbers of the meridian and middle families only the last survives.** -/
theorem algebraicIntersection_meridian_middle_eq_zero (F : TriangleFrame S t) (hε : 0 < ε)
    (hε' : ε < 1 / 2) (hr : ε ≤ F.radius) {i j : Fin (t + 1)}
    (hij : i ≠ Fin.last t ∨ j ≠ Fin.last t) :
    algebraicIntersection (F.meridianSystem i) (F.middleSystem hε (by linarith) j) = 0 := by
  induction j using Fin.lastCases with
  | cast j => exact algebraicIntersection_meridian_middle_castSucc F hε hε' hr i j
  | last =>
    induction i using Fin.lastCases with
    | last => simp at hij
    | cast i =>
      refine algebraicIntersection_of_disjoint (disjoint_left.2 ?_)
      rintro _ ⟨s, rfl⟩ ⟨r, hr'⟩
      simp only [TriangleFrame.meridianSystem, TriangleFrame.middleSystem, Fin.snoc_castSucc,
        Fin.snoc_last, graphCircle, circleDescent] at hr'
      exact F.band_ne_torus i _ (by simp) _ (diagonalHeight_mem_cross (by norm_num) (by norm_num)
        hε (by linarith) (by norm_num) (by norm_num) hr _) hr'.symm

omit [CompactSpace S] in
/-- The weighted sum with one nonzero number is one product. -/
theorem sum_sum_eq_last {A : Fin (t + 1) → Fin (t + 1) → ℤ}
    (hA : ∀ i j, (i ≠ Fin.last t ∨ j ≠ Fin.last t) → A i j = 0) (u v : Fin (t + 1) → ℤ) :
    ∑ i, ∑ j, u i * v j * A i j =
      u (Fin.last t) * v (Fin.last t) * A (Fin.last t) (Fin.last t) := by
  rw [Finset.sum_eq_single_of_mem (Fin.last t) (Finset.mem_univ _) fun i _ hi =>
      Finset.sum_eq_zero fun j _ => by rw [hA i j (Or.inl hi), mul_zero],
    Finset.sum_eq_single_of_mem (Fin.last t) (Finset.mem_univ _) fun j _ hj => by
      rw [hA _ j (Or.inr hj), mul_zero]]

variable [Nonempty S] {F : TriangleFrame S t} {a : ℕ} {w : ℝ} {hε : 0 < ε}

/-- **A domain that pairs to zero with one of nonzero square vanishes at every basepoint** of the
pushed frame: its coefficient at the longitude of the middle family is zero. -/
theorem eq_zero_at_pushPoint_of_pairing (h : IsPush F a w) (ha : 0 < a) {m i : ℕ} (hm : m ≤ a)
    (hi : i ≤ a) (hε' : ε < 1 / 2) (hr : ε ≤ w)
    (hg : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε
      (by linarith) (3 / 10)))
    (hT : IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε (by linarith)) (pushPoint F w a m))
    {P R : S → ℤ} {qP q q' : ℤ}
    (hqP : HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε (by linarith)) (pushPoint F w a m) P P qP) (hne : qP ≠ 0)
    (hq : HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε (by linarith)) (pushPoint F w a m) P R q)
    (hq' : HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε (by linarith)) (pushPoint F w a m) R P q')
    (hsum : q + q' = 0) : R (pushPoint F w a i) = 0 := by
  set G := h.frame ha hm
  have hS := AbsoluteGrading.hasFreeSides_of_isPointedTriple hT
  obtain ⟨pa, pb, pc, -, -, -, hP, -⟩ := id hqP
  obtain ⟨-, -, -, ra, rb, rc, -, hR, -⟩ := id hq
  have hz := sum_sum_eq_last (fun i j =>
    algebraicIntersection_meridian_middle_eq_zero G hε hε' hr (i := i) (j := j))
  have e₀ := hqP.eq_sum hS hP hP (fun _ _ => rfl) fun _ _ => rfl
  have e₁ := hq.eq_sum hS hP hR (fun _ _ => rfl) fun _ _ => rfl
  have e₂ := hq'.eq_sum hS hR hP (fun _ _ => rfl) fun _ _ => rfl
  have e₃ := (hq.symm hT).eq_sum hS hR hP (fun _ _ => rfl) fun _ _ => rfl
  rw [hz] at e₀ e₁ e₂ e₃
  have hc : rc (Fin.last t) = 0 := by
    have h₀ : q = 0 := by linarith
    rw [h₀] at e₁
    rw [e₀] at hne
    obtain ⟨⟨hb, -⟩, hA⟩ := (mul_ne_zero_iff.1 hne).imp_left mul_ne_zero_iff.1
    simpa [hb, hA] using e₁.symm
  have hother : ∀ k, ∀ x ∈ cross F.radius,
      F.torus x ∉ range (G.middleSystem hε (by linarith) (Fin.castSucc k)) := by
    rintro k x hx ⟨z, hz⟩
    simp only [G, IsPush.frame, TriangleFrame.middleSystem, Fin.snoc_castSucc, graphCircle,
      circleDescent] at hz
    exact F.band_ne_torus k _ (abs_middleGraph_lt hε (by linarith) _) x hx hz
  have e := h.domain_sub_eq ha (c := G.middleSystem hε (by linarith))
    (Diag.isCurveFamily_of_isSmoothEmbedding (G.isSmoothEmbedding_middleSystem hε (by linarith) hr)
      (G.disjoint_middleSystem hε (by linarith) hr)) hg
    (by simp [G, IsPush.frame, TriangleFrame.middleSystem]; rfl)
    hother (jc := rc) (by exact hR) hm hi
  rw [hc, hR.2.1] at e
  simpa using e

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
