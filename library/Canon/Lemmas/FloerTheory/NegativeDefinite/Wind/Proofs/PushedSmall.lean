/-
One small width for all basepoints of a pushed frame.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Coarse
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Proofs.PushedBasepoints
import Canon.Lemmas.FloerAnalysis.SURG.TriangleAdmissible

/-!
# Small widths for all basepoints at once

The frames at the basepoints of the annulus differ in the basepoint alone, so one set of far data
with all of them among the far points makes their quadruples small together, and below one width
the quadruples at the inner basepoints are admissible together.

## Main results

* `FloerTheory.NegativeDefinite.exists_isSmall_pushFrames`: all frames are small together.
* `FloerTheory.NegativeDefinite.exists_admissible_pushFrames`: and admissible inside.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Winding

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : TriangleFrame S t} {a : ℕ} {w : ℝ}

/-- The basepoints are off the pushed lower circles and the coarse picture. -/
theorem pushPoint_notMem_coarse (h : IsPush F a w) (ha : 0 < a) {k j : ℕ} (hk : k ≤ a)
    (hj : j ≤ a) :
    pushPoint F w a j ∈ univ \ (circleSet (h.frame ha hk).lower ∪
      circleSet (h.frame ha hk).coarseSystem) := by
  refine ⟨mem_univ _, fun hm => hm.elim (fun hm => ?_) fun hm => ?_⟩
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
    exact h.pushPoint_notMem hj ha i u hu
  · refine h.pushPoint_outside hj ha ?_
    rw [TriangleFrame.circleSet_coarseSystem, TriangleFrame.circleSet_meridianSystem,
      TriangleFrame.circleSet_coreLongitude] at hm
    have hw : |(0 : ℝ)| < w / 2 := by simp [h.pos]
    rcases hm with (hm | ⟨v, hv⟩) | hm | ⟨u, hu⟩
    · obtain ⟨i, s, e⟩ := mem_iUnion.1 hm
      exact Or.inl (mem_iUnion.2 ⟨i, (s, 0), by simp, e⟩)
    · exact Or.inr ⟨(0, v), mem_cross.2 (Or.inl ⟨0, by simpa using hw⟩), hv⟩
    · obtain ⟨i, s, e⟩ := mem_iUnion.1 hm
      exact Or.inl (mem_iUnion.2 ⟨i, (s, 0), by simp, e⟩)
    · exact Or.inr ⟨(u, 0), mem_cross.2 (Or.inr ⟨0, by simpa using hw⟩), hu⟩

variable {Q K' : Set S} {circ : S → Fin (t + 1)} {lo up : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

/-- A small width of the frame at one basepoint serves at every basepoint that is a far point. -/
theorem isSmall_pushFrame (h : IsPush F a w) (ha : 0 < a) {k i : ℕ} (hk : k ≤ a) (hi : i ≤ a)
    (hs : (h.frame ha hk).IsSmall Q K' circ lo up ch q hε hε') (hQ : pushPoint F w a i ∈ Q) :
    (h.frame ha hi).IsSmall Q K' circ lo up ch q hε hε' :=
  ⟨hs.isFarData, hQ, hs.lt_half, hs.le_radius, ⟨hs.isThin.middle_disjoint,
    hs.isThin.longitude_disjoint, hs.isThin.middle_once, hs.isThin.longitude_once,
    hs.isThin.longitude_never, hs.isThin.outside⟩, hs.same_index, hs.phases⟩

/-- **All frames are small together**, with the basepoints among the far points and the thin
families inside the thinner cross. -/
theorem exists_isSmall_pushFrames [CompactSpace S] (h : IsPush F a w) (ha : 0 < a) :
    ∃ (Q K' : Set S) (circ : S → Fin (t + 1)) (lo up : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      (∀ i ≤ a, pushPoint F w a i ∈ Q) ∧
      HS.IsFarData (h.frame ha le_rfl).lower (h.frame ha le_rfl).coarseSystem
        Q K' circ lo up ch q ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
        4 * ε ≤ w ∧ ∀ i (hi : i ≤ a), (h.frame ha hi).IsSmall Q K' circ lo up ch q hε hε' := by
  obtain ⟨Q, K', circ, lo, up, ch, q, hEQ, hfar, ε₁, hε₁, hsm⟩ :=
    (h.frame ha le_rfl).exists_isSmall (E := pushPoint F w a '' Iic a)
      ((finite_Iic a).image _) ⟨a, mem_Iic.2 le_rfl, rfl⟩
      (image_subset_iff.2 fun j hj => pushPoint_notMem_coarse h ha le_rfl hj)
  refine ⟨Q, K', circ, lo, up, ch, q, fun i hi => hEQ ⟨i, hi, rfl⟩, hfar, min ε₁ (w / 4),
    lt_min hε₁ (by linarith [h.pos]), fun ε hε hε' hlt => ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.1 hlt
  exact ⟨by linarith, fun i hi =>
    isSmall_pushFrame h ha le_rfl hi (hsm ε hε hε' h₁) (hEQ ⟨i, hi, rfl⟩)⟩

/-- **The quadruples at the inner basepoints are admissible together**, when the pushed lower
circles and the meridian system have no periodic domain but zero. -/
theorem exists_admissible_pushFrames [Nonempty S] [CompactSpace S] (h : IsPush F a w) (ha : 0 < a)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hfar : HS.IsFarData (h.frame ha le_rfl).lower (h.frame ha le_rfl).coarseSystem
      Q K' circ lo up ch q)
    (hzero : ∀ i (_ : 0 < i) (hia : i < a), ∀ ψ, IsPeriodicDomain univ
        (circleSet (h.frame ha hia.le).lower) (circleSet (h.frame ha hia.le).meridianSystem)
        {(h.frame ha hia.le).base} ψ →
      ∀ v ∈ univ \ (circleSet (h.frame ha hia.le).lower ∪
        circleSet (h.frame ha hia.le).meridianSystem), ψ v = 0) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → ∀ i (_ : 0 < i) (hia : i < a)
      (hs : (h.frame ha hia.le).IsSmall Q K' circ lo up ch q hε hε')
      (hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hia.le).families hε hε' k))ᶜ),
      ((h.frame ha hia.le).quadruple hs hS hc).IsAdmissible ∧
        ∀ z : Finset S, ↑z ⊆ Q →
          (∀ φ, IsPeriodicDomain univ (circleSet (h.frame ha hia.le).lower)
            (circleSet (h.frame ha hia.le).coarseSystem) {(h.frame ha hia.le).base} φ →
            ∑ p ∈ z, φ p = 0) →
          ∀ φ, ((h.frame ha hia.le).quadruple hs hS hc).IsMultiPeriodicDomain φ →
            ∑ p ∈ z, φ p = 0 := by
  have hone : ∀ j : {j : Fin a // 0 < (j : ℕ)}, _ := fun j =>
    (h.frame ha j.1.2.le).exists_admissible (hS := hS) hfar
      (coarse_eq_zero_pushFrame h ha j.2 j.1.2 (hzero _ j.2 j.1.2))
  choose ε₁ hε₁ hadm using hone
  obtain ⟨ε₀, hle, hε₀⟩ : ∃ ε₀, (∀ j, ε₀ ≤ ε₁ j) ∧ (0 : ℝ) < ε₀ := by
    rcases isEmpty_or_nonempty {j : Fin a // 0 < (j : ℕ)} with hj | hj
    · exact ⟨1, isEmptyElim, one_pos⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min ε₁
      exact ⟨ε₁ j₀, hj₀, hε₁ j₀⟩
  exact ⟨ε₀, hε₀, fun ε hε hε' hlt i hi hia hs hc =>
    hadm ⟨⟨i, hia⟩, hi⟩ ε hε hε' (hlt.trans_le (hle _)) hs hc⟩

end FloerTheory.NegativeDefinite

end
