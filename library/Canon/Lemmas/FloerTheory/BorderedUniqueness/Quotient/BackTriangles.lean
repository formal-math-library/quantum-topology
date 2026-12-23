/-
Triangles back from a middle diagram that end over a chord-free generator of the left piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Triangles

/-!
# Triangles back to a shielded generator

The second map of an upper move starts at generators of the lower circles and a middle family, a
small translate of the upper circles on the left, and ends at the generators of the glued diagram
itself.  If the last vertex has a shielded left part, the windows that the first vertex meets are
those of a shielded generator, and the domain vanishes at given neck points.

## Main results

* `FloerTheory.BorderedUniqueness.IsShielded.exists_back_triangle_threshold`: the threshold.
-/

open scoped Manifold Topology
open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis BorderedFloer
open BorderedFloer.Gluing Manifold3 FloerTheory.BorderedPairing
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {A : Type*} {eL : A → L.Generator}

/-- **Triangles back to a shielded generator.**  The triangle has first the lower circles, then
the middle family, which misses the compact set, then the upper circles; the generator `x₀` is
read in the windows at its first vertex. -/
theorem IsShielded.exists_back_triangle_threshold (hL : IsShielded L eL) {M : Set (ℝ × ℝ)}
    (hM : M.Finite) (hMem : ∀ m ∈ M, m.1 ∈ Ioo (1 / 16 : ℝ) 1 ∧
      ∃ j, InSector (neckAngle L H · m.1) j m.2) :
    ∃ (K : Set (GluedSurface L H)) (V : L.Surface → Set (GluedSurface L H)), IsCompact K ∧
      K ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        {q | ∃ r ∈ Ioo (1 / 16 : ℝ) 1, ∃ θ, q = neckAt L H r θ} ∧
      Disjoint K (circleSet (gluedBased L H).upper) ∧
      (∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (V p) ∧ left L H p ∈ V p ∧
        V p ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
        ∀ p' ∈ L.alphaSet ∩ L.betaSet, left L H p' ∈ closure (V p) → p' = p) ∧
      ∀ c : Fin (gluedBased L H).d → Circle → GluedSurface L H, IsClosed (circleSet c) →
        Disjoint (circleSet c) K → ∀ (z : (gluedBased L H).Generator) (a' : A) (y' : H.Generator),
        IsGluedPair L H z (eL a') y' → ∀ x (f : GluedSurface L H → ℤ),
        (∀ u ∈ (univ \ (circleSet (gluedBased L H).lower ∪ circleSet c)) \
            circleSet (gluedBased L H).upper, ∀ u' ∈ connectedComponentIn ((univ \
              (circleSet (gluedBased L H).lower ∪ circleSet c)) \
                circleSet (gluedBased L H).upper) u, f u' = f u) →
        HS.HasEdgeJumps (S := (gluedBased L H).Surface) f (gluedBased L H).lower
          (circleSet c ∪ circleSet (gluedBased L H).upper) x z.1 →
        (∀ q ∉ circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper ∪ circleSet c,
          0 ≤ f q) →
        f (gluedBasepoint L H) = 0 → (∀ q ∈ points x, q ∈ circleSet c) → ∀ x₀ : L.Generator,
        (∀ p ∈ L.alphaSet ∩ L.betaSet, (∃ q ∈ points x, q ∈ V p) ↔ p ∈ x₀.1) →
          x₀ ∈ range eL ∧ ∀ m ∈ M, f (neckAt L H m.1 m.2) = 0 := by
  classical
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  let D := gluedDiagram L H hd
  have hl : circleSet D.lower = circleSet (lowerCircle L H) := circleSet_lower_eq L H hd
  have hu : circleSet D.upper = circleSet (upperCircle L H) := circleSet_upper_eq L H hd
  have he : IsPieceOf L (left L H) (circleSet D.lower) (circleSet D.upper) :=
    hl ▸ hu ▸ isPieceOf_left L H
  obtain ⟨K, V, hKc, hKsub, hKb, hV, hthr⟩ := exists_threshold (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (congrArg₂ (· ∪ ·) hl hu)
    he.mem_lower he.mem_upper rfl rfl hM hMem
  refine ⟨K, V, hKc, hKsub, hKb, hV,
    fun c hc hcK z a' y' hz x f hconst hedge hpos hbp hxc x₀ hwin => ?_⟩
  have hzb : ∀ q ∈ points z.1, q ∈ circleSet D.upper := by
    obtain ⟨t, ht, htz⟩ := z.2.2
    intro q hq
    rw [← htz, SymmetricProductSpace.mem_points_mk] at hq
    obtain ⟨i, rfl⟩ := hq
    exact mem_iUnion.2 ⟨i, ht i⟩
  -- the edge along the lower circles ends at the pair, so the negated domain starts there
  obtain ⟨s, t, hs, ht, hjump⟩ := hedge
  have hj : HS.HasEdgeJumps (S := D.Surface) (fun q => -f q) D.lower
      (circleSet D.upper ∪ circleSet c) z.1 x :=
    ⟨t, s, ht, hs, fun k φ hk => by
      filter_upwards [hjump k φ fun h => hk h.symm] with ε hε
      rw [crossCount_swap, ← hε]
      ring⟩
  have e : (circleSet D.lower ∪ circleSet D.upper ∪ circleSet c)ᶜ =
      (univ \ (circleSet D.lower ∪ circleSet c)) \ circleSet D.upper := Set.ext fun q =>
    ⟨fun h => ⟨⟨mem_univ _, fun h' => h (h'.imp_left .inl)⟩, fun hq => h (.inl (.inr hq))⟩,
    fun h h' => h'.elim (fun h' => h'.elim (fun hq => h.1.2 (.inl hq)) h.2)
      fun hq => h.1.2 (.inr hq)⟩
  obtain ⟨n, hn, hval, hbase, hneck, hnP⟩ := hthr _ hc hcK (fun q => -f q)
    (fun q hq q' hq' => congrArg Neg.neg (hconst q (e.le hq) q'
      ((congrArg (connectedComponentIn · q) e).le hq')))
    z.1 x hj hzb hxc
  have h0 : n (L.sectorPoint 0) = 0 := by rw [← hbase, hbp, neg_zero]
  have hpd : Boundedness.IsPositiveDomain L x₀ (eL a') fun p => -n p :=
    { eq_on_regions := fun p hp p' hp' => congrArg Neg.neg (hn p hp p' hp')
      nonneg := fun p hp => by
        obtain ⟨q, hq, hnq⟩ := hval p hp
        rw [hnq, neg_neg]
        exact hpos q hq
      baseRay := fun q hq => by rw [apply_baseRay L hn hq, h0, neg_zero]
      corners := fun p hp => by
        obtain ⟨Ψ, hΨ, hax, hsum⟩ := hnP p hp
        refine ⟨Ψ, hΨ, hax, ?_⟩
        rw [show CornerChart.alternatingSum (fun p => -n p) (CornerChart.onUniv Ψ) =
          -CornerChart.alternatingSum n (CornerChart.onUniv Ψ) by
            simp only [CornerChart.alternatingSum]; ring, hsum, neg_sub,
          Set.indicator_apply, Set.indicator_apply, Pi.one_apply]
        congr 1
        · exact if_congr (hwin p hp) rfl rfl
        · exact if_congr (left_mem_points_iff L H hd z hz hp) rfl rfl }
  obtain ⟨hx, hzero⟩ := hL x₀ a' _ hpd
  refine ⟨hx, fun m hm => ?_⟩
  obtain ⟨j, hj'⟩ := hneck m hm
  have := hzero j
  linarith

end FloerTheory.BorderedUniqueness

end
