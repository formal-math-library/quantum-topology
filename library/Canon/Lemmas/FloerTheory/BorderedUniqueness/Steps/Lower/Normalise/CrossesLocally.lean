/-
Crossing is local in the points of the curves.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Matches

/-!
# Crossing is local

Curves with the points of curves that cross given circles, in an open set that holds the circles,
cross them as well.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.crosses_of_inter_eq`: the crossing.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves puncture_mem_endDisc)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {r : ℝ}

/-- The curves of a system, circles and arcs, meet at most in the puncture. -/
theorem inter_subset_puncture (A : AlphaCurves H r) {i i' : Fin H.alphaCount ⊕ Fin (2 * k)}
    (h : i ≠ i') :
    range (Sum.elim A.alpha A.arc i) ∩ range (Sum.elim A.alpha A.arc i') ⊆ {H.puncture} := by
  rcases i with i | i <;> rcases i' with i' | i'
  · exact fun x hx => (disjoint_left.1 (A.circle_spec.2 fun e => h (by rw [e])) hx.1 hx.2).elim
  · exact fun x hx => (disjoint_left.1 ((A.arc_spec.1 i').2.2.2 i) hx.2 hx.1).elim
  · exact fun x hx => (disjoint_left.1 ((A.arc_spec.1 i).2.2.2 i') hx.1 hx.2).elim
  · exact (A.arc_spec.2 i i' fun e => h (by rw [e])).le

/-- Away from the puncture a curve of a system is regular. -/
theorem regular_of_ne_puncture (A : AlphaCurves H r) {i : Fin H.alphaCount ⊕ Fin (2 * k)}
    {u : Circle} (h : Sum.elim A.alpha A.arc i u ≠ H.puncture) :
    Topology.IsEmbedding (Sum.elim A.alpha A.arc i) ∧
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Sum.elim A.alpha A.arc i) u ∧
      velocity (Sum.elim A.alpha A.arc i) u ≠ 0 := by
  rcases i with i | i
  · exact ⟨(A.circle_spec.1 i).1.isEmbedding, (A.circle_spec.1 i).1.contMDiff u,
      DomainFiniteness.velocity_ne_zero (A.circle_spec.1 i).1 u⟩
  · exact ⟨(A.arc_spec.1 i).1,
      (A.arc_spec.1 i).2.2.1 u fun hu => h (hu ▸ (A.arc_spec.1 i).2.1)⟩

/-- A point of a system other than the puncture is on one of the curves. -/
theorem exists_curve_of_mem_points (A : AlphaCurves H r) {x : H.Surface} (hx : x ∈ A.points)
    (hp : x ≠ H.puncture) : ∃ i u, Sum.elim A.alpha A.arc i u = x := by
  rcases hx with (h | h) | h
  · exact absurd h hp
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
    exact ⟨.inl i, u, hu⟩
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
    exact ⟨.inr i, u, hu⟩

/-- The points of a curve of a system are points of the system. -/
theorem curve_mem_points (A : AlphaCurves H r) (i : Fin H.alphaCount ⊕ Fin (2 * k)) (u : Circle) :
    Sum.elim A.alpha A.arc i u ∈ A.points := by
  rcases i with i | i
  · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩))
  · exact Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)

/-- **Crossing is local.** -/
theorem crosses_of_inter_eq {A A₀ : AlphaCurves H r} {B : BetaCurves H r} (hr : 0 < r)
    (hx : A₀.Crosses B) {N : Set H.Surface} (hN : IsOpen N) (hB : ∀ j, range (B.beta j) ⊆ N)
    (h : A.points ∩ N = A₀.points ∩ N) : A.Crosses B := by
  have hx₀ : ∀ i j u t, Sum.elim A₀.alpha A₀.arc i u = B.beta j t →
      (starRingEnd ℂ (velocity (Sum.elim A₀.alpha A₀.arc i) u) * velocity (B.beta j) t).im ≠ 0 := by
    rintro (i | i)
    exacts [hx.1 i, hx.2 i]
  suffices key : ∀ i j u t, Sum.elim A.alpha A.arc i u = B.beta j t →
      (starRingEnd ℂ (velocity (Sum.elim A.alpha A.arc i) u) * velocity (B.beta j) t).im ≠ 0 from
    ⟨fun i => key (.inl i), fun i => key (.inr i)⟩
  intro i j u t he
  set c := Sum.elim A.alpha A.arc i
  have hbN : B.beta j t ∈ N := hB j (mem_range_self t)
  have hp : B.beta j t ≠ H.puncture := fun hp => disjoint_left.1 (B.circle_spec.1 j).2
    (mem_range_self t) (hp ▸ puncture_mem_endDisc hr)
  obtain ⟨i₀, u₀, he₀⟩ := exists_curve_of_mem_points A₀
    (h.le ⟨he ▸ curve_mem_points A i u, hbN⟩).1 hp
  obtain ⟨-, hc, hv⟩ := regular_of_ne_puncture A (i := i) (u := u) (fun h0 => hp (he.symm.trans h0))
  obtain ⟨hemb, hc₀, hv₀⟩ := regular_of_ne_puncture A₀ (i := i₀) (u := u₀) (by rw [he₀]; exact hp)
  -- near the point only that curve
  set N' := N \ ({H.puncture} ∪ ⋃ l, ⋃ _ : l ≠ i₀, range (Sum.elim A₀.alpha A₀.arc l))
  have hN' : IsOpen N' := hN.sdiff (isClosed_singleton.union
    (isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => by
      rcases l with l | l
      · exact (isCompact_range (A₀.circle_spec.1 l).1.contMDiff.continuous).isClosed
      · exact (isCompact_range (A₀.arc_spec.1 l).1.continuous).isClosed))
  have hmem : c u ∈ N' := by
    refine ⟨he ▸ hbN, ?_⟩
    rw [he]
    rintro (hq | hq)
    · exact hp hq
    · simp only [mem_iUnion] at hq
      obtain ⟨l, hl, hq⟩ := hq
      exact hp (inter_subset_puncture A₀ hl ⟨hq, ⟨u₀, he₀⟩⟩)
  have hsub : ∀ᶠ z in 𝓝 u, c z ∈ range (Sum.elim A₀.alpha A₀.arc i₀) := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hN'.mem_nhds hmem)] with z ⟨hzN, hz⟩
    obtain ⟨l, w, hw⟩ := exists_curve_of_mem_points A₀
      (h.le ⟨curve_mem_points A i z, hzN⟩).1 fun hq => hz (Or.inl hq)
    refine ⟨w, ?_⟩
    by_cases hl : l = i₀
    · exact hl ▸ hw
    · exact (hz (Or.inr (mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨hl, w, hw⟩⟩))).elim
  obtain ⟨m, hm⟩ := exists_real_mul_velocity hemb hc₀ hv₀ hc (he.trans he₀.symm) hsub
  have hm0 : m ≠ 0 := fun h0 => hv (by rw [hm, h0, Complex.ofReal_zero, zero_mul])
  rw [hm, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul]
  exact mul_ne_zero hm0 (hx₀ i₀ j u₀ t he₀)

end FloerTheory.BorderedUniqueness.Lower

end
