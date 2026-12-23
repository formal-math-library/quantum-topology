import Canon.Lemmas.Links2.Proofs.Covering.Deck
import Canon.Published2.Covering.DeckClass
import Canon.Surface.ConjugacyProblem.Proofs.Bands.AxisClass

/-!
# Deck transformations along a class of curves

A marked surface has classes of closed curves without a direction. The proofs say that such a class
is the axis class of a deck transformation when the transformation moves, by one period, a lift of a
simple closed curve of the class, run one way or the other. Officially a deck transformation belongs
to a free homotopy class of closed curves with a direction. The first holds exactly if the second
does for the transformation or for its inverse.

* `Published2.Links.Covering.isAxisClass_iff`: the comparison.
-/

open NormalSurfaces.Conjugacy Surface
open scoped Manifold

namespace Published2.Links.Covering

/-- A deck transformation that belongs to the free homotopy class of a closed curve moves a lift of
this very curve by one period. -/
theorem exists_lift_of_mem_deckClass {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) {c : C(Circle, X)} {k : _root_.deckTransformations p}
    (hk : k ∈ Covering.deckClass p (.mk c)) :
    ∃ L : C(ℝ, E), (∀ t : ℝ, p (L t) = c (Circle.exp (2 * Real.pi * t))) ∧
      ∀ t, L (t + 1) = (k : E ≃ₜ E) (L t) := by
  obtain ⟨c', δ, e, hδ, hδk⟩ := hk
  obtain ⟨H⟩ : ContinuousMap.Homotopic c' c := Quotient.exact e
  have hh : LoopHomotopic (fun t : ℝ => c' (Circle.exp (2 * Real.pi * t)))
      fun t => c (Circle.exp (2 * Real.pi * (1 * t))) := by
    refine ⟨fun q => H (Set.projIcc 0 1 zero_le_one q.1, Circle.exp (2 * Real.pi * q.2)),
      by fun_prop, fun t => ?_, fun t => ?_, fun u t => ?_⟩
    · simp
    · simp
    · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  obtain ⟨L, hL, hLk⟩ := exists_lift_of_loopHomotopic hp hδ
    (k := (MulEquiv.subgroupCongr (deckTransformations_eq p)).symm k) hδk
    (γ := fun t => c (Circle.exp (2 * Real.pi * t))) (ε := 1) hh
  exact ⟨L, fun t => by rw [hL, one_mul], hLk⟩

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] {p : E → M.carrier}

/-- **Axis classes.** Let `p` be a covering of a marked surface and `z` a class of curves on the
surface. Let `s` be a simple closed curve of the class `z`, and `c` the same curve as a map of the
circle. Then `z` is the axis class of a deck transformation `k`, as the proofs understand it,
exactly if `k` or its inverse belongs, in the official sense, to the free homotopy class of `c`. -/
theorem isAxisClass_iff (hp : IsCoveringMap p) {z : M.Curve}
    {s : Canon.SimpleClosedCurve (𝓡 2) M.carrier} (hs : M.Carries s z.1) {c : C(Circle, M.carrier)}
    (hc : ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = s t) (k : _root_.deckTransformations p) :
    M.IsAxisClass p ((MulEquiv.subgroupCongr (deckTransformations_eq p)).symm k) z ↔
      k ∈ Covering.deckClass p (.mk c) ∨ k⁻¹ ∈ Covering.deckClass p (.mk c) := by
  constructor
  · rintro ⟨s', L, ε, hε, hL, hLk, hs'⟩
    obtain ⟨ε', hε', hh⟩ := hs'.isHomotopicTo hs
    obtain ⟨L', hL', hLk'⟩ := exists_lift_of_loopHomotopic hp hL hLk (γ := s.toFun) (ε := ε' * ε)
      (by simpa only [mul_assoc] using hh.comp_mul hε)
    have h1 : ε' * ε = 1 ∨ ε' * ε = -1 := by
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
    rcases h1 with h1 | h1
    · exact .inl ⟨c, L', rfl, fun t => by rw [hL', hc, h1, one_mul], hLk'⟩
    · refine .inr ⟨c, ⟨fun t => L' (-t), by fun_prop⟩, rfl, fun t => ?_, fun t => ?_⟩
      · change p (L' (-t)) = _
        rw [hL', hc, h1, neg_one_mul, neg_neg]
      · change L' (-(t + 1)) = (k : E ≃ₜ E).symm (L' (-t))
        rw [← Homeomorph.symm_apply_apply (k : E ≃ₜ E) (L' (-(t + 1)))]
        congr 1
        refine (hLk' _).symm.trans (congrArg L' (by ring))
  · rintro (h | h)
    · obtain ⟨L, hL, hLk⟩ := exists_lift_of_mem_deckClass hp h
      exact ⟨s, L, 1, .inl rfl, fun t => by rw [hL, hc, one_mul], hLk, hs⟩
    · obtain ⟨L, hL, hLk⟩ := exists_lift_of_mem_deckClass hp h
      refine ⟨s, ⟨fun t => L (-t), by fun_prop⟩, -1, .inr rfl, fun t => ?_, fun t => ?_, hs⟩
      · change p (L (-t)) = _
        rw [hL, hc, neg_one_mul]
      · change L (-(t + 1)) = (k : E ≃ₜ E) (L (-t))
        have h1 := hLk (-(t + 1))
        rw [show -(t + 1) + 1 = -t by ring] at h1
        rw [h1]
        exact ((k : E ≃ₜ E).apply_symm_apply _).symm

end Published2.Links.Covering
