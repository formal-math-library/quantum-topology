/-
The data of the clearing of a band path.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.ArcExit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.ClearedBetas
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# Clearing a band path

A band path in a set off the fixed side and a witness can be cleared: there is an angle past its
foot from which on, up to a second angle, the middle circle of the slid band is already off the
upper circles, and up to which it is off the fixed side.  For an arc the second angle is `2π`.
A property that follows the β-isotopies passes from the diagram of the cleared circles back.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_clearingAngles`: the two angles.
* `FloerTheory.BorderedUniqueness.Lower.isNeckBands_curves`: neck bands of other β-circles.
* `FloerTheory.BorderedUniqueness.Lower.of_betaIsotopy`: the way back from the cleared circles.
-/

open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBand IsCircleWitness)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- The upper circles miss the points of the fixed side off the open left side. -/
theorem notMem_upper_of_mem_fixedSide
    (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source)) {p : GluedSurface L H}
    (hp : p ∈ fixedSide L H) (hl : p ∉ leftPart L H) :
    p ∉ circleSet (gluedBased L H).upper := by
  intro h
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
  change upperCircle L H (upperIndex L H i) t = p at ht
  generalize upperIndex L H i = a at ht
  subst ht
  rcases a with b | b
  · exact hl ⟨L.beta b t, notMem_disc L (beta_notMem L b t)
      (Metric.closedBall_subset_ball (by norm_num)), rfl⟩
  · exact hp ⟨H.beta b t, disjoint_left.1 (hβ b) (mem_range_self t), rfl⟩

/-- An interval of angles of a middle circle holds one off the upper circles. -/
theorem exists_notMem_upper {Q : Set (GluedSurface L H)}
    {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H} (hG : IsNeckBands L H Q G)
    (k : Fin (L.genus + H.genus)) {a b : ℝ} (hab : a < b) :
    ∃ u ∈ Ioo a b, G k (u, 0) ∉ circleSet (gluedBased L H).upper := by
  set b' := min b (a + π)
  have hb' : a < b' := lt_min hab (by linarith [Real.pi_pos])
  by_contra! hall
  have hinj : InjOn (fun u => G k (u, 0)) (Ioo a b') := by
    intro x hx y hy he
    obtain ⟨-, n, hn⟩ := (hG.bands.isBand k).injective (x, 0) (y, 0) (by simp) (by simp) he
    have hlt : |(n : ℝ) * (2 * π)| < 2 * π := by
      rw [← hn]
      refine abs_lt.2 ⟨?_, ?_⟩ <;>
        linarith [hx.1, hx.2, hy.1, hy.2, min_le_right b (a + π), Real.pi_pos]
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
    obtain rfl : n = 0 := by rw [← Int.abs_lt_one_iff]; exact_mod_cast hlt
    simpa [sub_eq_zero] using hn
  refine Ioo_infinite hb' (Finite.of_finite_image ?_ hinj)
  refine (FloerAnalysis.finite_curves_inter (gluedBased L H).isCurveFamily_lower
    (gluedBased L H).isCurveFamily_upper (gluedBased L H).crosses).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨mem_iUnion.2 ⟨k, (hG.core k).le ⟨u, rfl⟩⟩,
    hall u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩⟩

/-- **The angles of the clearing.** -/
theorem exists_clearingAngles
    (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source))
    (harc : ∀ i, IsPreconnected (range (H.arc i) ∩ closure H.endChart.source))
    {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
    (hG : IsNeckBands L H Q G) {s j : Fin (L.genus + H.genus)}
    {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ} (hψ : IsBandPath G ∅ s j ψ u₀ w₀ δ)
    (hrect : Disjoint (pathRect ψ δ 1) (fixedSide L H ∪ Q)) :
    ∃ δ₀ u₁ u₂ : ℝ, 0 < δ₀ ∧ δ₀ ≤ δ ∧ u₀ + δ₀ ≤ u₁ ∧ u₁ ≤ u₂ ∧ u₂ - u₀ < π ∧
      (∀ l, s = arcPlace L H l → u₂ = 2 * π) ∧
      (∀ u ∈ Icc (u₀ - δ₀) u₁, G s (u, 0) ∉ fixedSide L H ∪ Q) ∧
      ∀ u ∈ Icc u₁ u₂, G s (u, 0) ∉ circleSet (gluedBased L H).upper := by
  have hδ := hψ.pos
  have hQ : ∀ u, G s (u, 0) ∉ Q := fun u h =>
    hG.bands.notMem s (u, 0) (by simp) (Or.inr h)
  have hfoot : ∀ x, |x| ≤ δ → G s (u₀ + x, 0) ∉ fixedSide L H := fun x hx h => by
    rw [← hψ.apply_start x 0 hx (by simp [hδ.le])] at h
    exact disjoint_left.1 hrect ⟨(x, 0), ⟨abs_le.1 hx, le_rfl, zero_le_one⟩, rfl⟩ (Or.inl h)
  by_cases hs : ∃ l, s = arcPlace L H l
  · obtain ⟨l, rfl⟩ := hs
    obtain ⟨u₁, hu₁, hoff, hon⟩ := exists_arc_exit hG l (harc l) (u₀ := u₀ + δ)
      ⟨by linarith [hψ.start.1], hψ.start.2⟩ (hfoot δ (abs_of_pos hδ).le)
    set g : ℝ → GluedSurface L H := fun u => G (arcPlace L H l) (u, 0)
    have hgc : Continuous g := (hG.bands.isBand _).contMDiff.continuous.comp (by fun_prop)
    have hupc : IsClosed (circleSet (gluedBased L H).upper) := isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((gluedBased L H).upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed
    have hfree : ∀ u ∈ Icc u₁ (2 * π), g u ∉ circleSet (gluedBased L H).upper := fun u hu => by
      refine notMem_upper_of_mem_fixedSide hβ (hon u hu) ?_
      rcases hu.2.lt_or_eq with h | rfl
      · exact fun hleft => disjoint_left.1 (disjoint_leftPart_rightPart L H) hleft
          (hG.mem_rightPart l u ⟨by linarith [hψ.start.1, hu₁.1, hu.1], h⟩)
      · obtain ⟨q, -, h0, -⟩ := hG.crossing l
        have hp : g (2 * π) = g 0 := by simpa using (hG.bands.isBand _).periodic 0 0
        rw [hp, show g 0 = _ from h0]
        exact (neckPoint_notMem_parts L H q).1
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
      (hgc.continuousAt.preimage_mem_nhds (hupc.isOpen_compl.mem_nhds (hfree u₁ ⟨le_rfl, hu₁.2⟩)))
    set v := max (u₀ + δ) (u₁ - η / 2)
    have hv : u₀ + δ ≤ v ∧ v < u₁ := ⟨le_max_left _ _, max_lt hu₁.1 (by linarith)⟩
    refine ⟨δ, v, 2 * π, hδ, le_rfl, hv.1, hv.2.le.trans hu₁.2,
      by linarith [hψ.start.1], fun _ _ => rfl, fun u hu => ?_, fun u hu => ?_⟩
    · refine fun h => h.elim ?_ (hQ u)
      rcases le_or_gt u (u₀ + δ) with h' | h'
      · simpa using hfoot (u - u₀) (abs_le.2 ⟨by linarith [hu.1], by linarith⟩)
      · exact hoff u ⟨h'.le, hu.2.trans_lt hv.2⟩
    · rcases le_or_gt u₁ u with h' | h'
      · exact hfree u ⟨h', hu.2⟩
      · refine hball (show u ∈ Metric.ball u₁ η from ?_)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, le_max_right (u₀ + δ) (u₁ - η / 2)]
  · obtain ⟨u₁, hu₁, hfree⟩ := exists_notMem_upper hG s (show u₀ < u₀ + δ by linarith)
    refine ⟨u₁ - u₀, u₁, u₁, by linarith [hu₁.1], by linarith [hu₁.2], by linarith,
      le_rfl, by linarith [hu₁.2, hψ.lt, Real.two_le_pi],
      fun l hl => absurd ⟨l, hl⟩ hs, fun u hu => ?_, fun u hu => ?_⟩
    · refine fun h => h.elim ?_ (hQ u)
      simpa using hfoot (u - u₀) (abs_le.2 ⟨by linarith [hu.1, hu₁.2], by linarith [hu.2, hu₁.2]⟩)
    · obtain rfl : u = u₁ := le_antisymm hu.2 hu.1
      exact hfree

/-- Neck bands are neck bands of the diagram with other β-circles. -/
theorem isNeckBands_curves {B : BetaCurves H 1} (hB : (AlphaCurves.self H).Crosses B)
    {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
    (hG : IsNeckBands L H Q G) :
    IsNeckBands L (curvesDiagram (AlphaCurves.self H) B hB) Q G :=
  ⟨⟨hG.bands.isBand, hG.bands.eq_of_apply_eq, hG.bands.notMem⟩, hG.core, hG.crossing,
    hG.mem_leftPart, hG.mem_rightPart⟩

variable {P : AnalyticBorderedDiagram W → Prop}

/-- **The way back** from isotopic β-circles with the witness. -/
theorem of_betaIsotopy (hm : IsRangeInvariant L P) (htr : IsTranslateInvariant L P)
    (hfi : IsFingerInvariant L P) {Q : Set (GluedSurface L H)} (hQ : Q.Finite)
    (hwit : IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
      (gluedBased L H).upper)
    (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source)) {B : BetaCurves H 1}
    (hB : (AlphaCurves.self H).Crosses B)
    (hβB : ∀ j, Disjoint (range (B.beta j)) (closure H.endChart.source))
    (hiso : IsSmoothCircleIsotopy (fixedSide L H ∪ Q) (fun j => right L H ∘ H.beta j)
      (fun j => right L H ∘ B.beta j))
    (h : P (curvesDiagram (AlphaCurves.self H) B hB)) : P H := by
  set D := curvesDiagram (AlphaCurves.self H) B hB
  have u : IsRightNode L H Q fun j => right L H ∘ H.beta j :=
    ⟨isRightSystem_self L H hβ, crossesLower_self L H, hwit⟩
  have v := u.move hQ hiso (isRightSystem_self L D hβB).isSmoothEmbedding
    (isRightSystem_self L D hβB).disjoint (crossesLower_self L D)
  have h' := iff_of_isotopy hm htr hfi hQ u v hiso
  have e : u.diagram = H := rightDiagram_eq_self u.system u.crosses fun j => rfl
  rw [e] at h'
  refine h'.2 ?_
  have e' : v.diagram = D := rightDiagram_eq_self (H := D) (isRightSystem_self L D hβB)
    (crossesLower_self L D) fun j => rfl
  rwa [e']

end FloerTheory.BorderedUniqueness.Lower

end
