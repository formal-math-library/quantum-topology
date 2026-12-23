/-
Triangles back from translated lower circles that end over a chord-free generator of the left piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Triangles

/-!
# Triangles back along a lower move

The map back to the lower circles of a glued diagram from a middle family that is a translate of
them on the left takes the triangles of the lower circles, the middle family and the upper circles
through a point of the first two families.  If such a triangle ends over a shielded generator, its
middle generator meets the windows of one, and the domain is zero at given points of the neck.

## Main results

* `FloerTheory.BorderedUniqueness.IsShielded.exists_lower_back_triangle_threshold`: the threshold.
-/

open scoped Manifold Topology
open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis BorderedFloer
open BorderedFloer.Gluing Manifold3 FloerTheory.BorderedPairing
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {A : Type*} {eL : A → L.Generator}

/-- **Triangles back to a shielded generator along a lower move.**  The triangle has first the
lower circles, then the middle family, which misses the compact set, then the upper circles.  The
left generator `x₀` is read in the windows at its second vertex. -/
theorem IsShielded.exists_lower_back_triangle_threshold (hL : IsShielded L eL) {M : Set (ℝ × ℝ)}
    (hM : M.Finite) (hMem : ∀ m ∈ M, m.1 ∈ Ioo (1 / 16 : ℝ) 1 ∧
      ∃ j, InSector (neckAngle L H · m.1) j m.2) :
    ∃ (K : Set (GluedSurface L H)) (V : L.Surface → Set (GluedSurface L H)), IsCompact K ∧
      K ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        {q | ∃ r ∈ Ioo (1 / 16 : ℝ) 1, ∃ θ, q = neckAt L H r θ} ∧
      Disjoint K (circleSet (gluedBased L H).lower) ∧
      (∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (V p) ∧ left L H p ∈ V p ∧
        V p ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
        ∀ p' ∈ L.alphaSet ∩ L.betaSet, left L H p' ∈ closure (V p) → p' = p) ∧
      ∀ c : Fin (gluedBased L H).d → Circle → GluedSurface L H, IsClosed (circleSet c) →
        Disjoint (circleSet c) K → ∀ (z : (gluedBased L H).Generator) (a' : A) (y' : H.Generator),
        IsGluedPair L H z (eL a') y' → ∀ θ x (f : GluedSurface L H → ℤ),
        HS.IsTriangleDomain (S := (gluedBased L H).Surface) (gluedBased L H).lower c
          (gluedBased L H).upper θ x z.1 f →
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
  obtain ⟨K, V, hKc, hKsub, hKb, hV, hthr⟩ := exists_threshold (a := D.upper) (b := D.lower)
    D.isCurveFamily_upper D.isCurveFamily_lower (Duality.crosses_symm D.crosses)
    ((union_comm _ _).trans (congrArg₂ (· ∪ ·) hl hu))
    he.mem_upper he.mem_lower (union_comm _ _) (inter_comm _ _) hM hMem
  refine ⟨K, V, hKc, hKsub, hKb, hV,
    fun c hc hcK z a' y' hz θ x f hf hpos hbp hxc x₀ hwin => ?_⟩
  have hzb : ∀ q ∈ points z.1, q ∈ circleSet D.lower := by
    obtain ⟨t, ht, htz⟩ := z.2.1
    intro q hq
    rw [← htz, SymmetricProductSpace.mem_points_mk] at hq
    obtain ⟨i, rfl⟩ := hq
    exact mem_iUnion.2 ⟨i, ht i⟩
  -- the edge along the upper circles starts at the target, so the domain itself has it forwards
  have hj : HS.HasEdgeJumps (S := D.Surface) f D.upper (circleSet D.lower ∪ circleSet c) z.1 x :=
    hf.third
  have e : (circleSet D.upper ∪ circleSet D.lower ∪ circleSet c)ᶜ =
      (univ \ (circleSet D.lower ∪ circleSet c)) \ circleSet D.upper := Set.ext fun q =>
    ⟨fun h => ⟨⟨mem_univ _, fun h' => h (h'.imp_left .inr)⟩, fun hu => h (.inl (.inl hu))⟩,
      fun h h' => h'.elim (fun h' => h'.elim h.2 fun hl => h.1.2 (.inl hl))
        fun hc => h.1.2 (.inr hc)⟩
  obtain ⟨n, hn, hval, hbase, hneck, hnP⟩ := hthr _ hc hcK f
    (fun q hq q' hq' => hf.const q (e.le hq) q'
      ((congrArg (connectedComponentIn · q) e).le hq'))
    z.1 x hj hzb hxc
  have hpd : Boundedness.IsPositiveDomain L x₀ (eL a') n :=
    { eq_on_regions := hn
      nonneg := fun p hp => by
        obtain ⟨q, hq, hnq⟩ := hval p hp
        exact hnq ▸ hpos q fun h => hq (h.imp_left Or.symm)
      baseRay := fun q hq => (apply_baseRay L hn hq).trans (hbase.symm.trans hbp)
      corners := hasCornerJumps_of_swap fun p hp => by
        obtain ⟨Ψ, hΨ, hax, hsum⟩ := hnP p hp
        refine ⟨Ψ, hΨ, hax, ?_⟩
        rw [hsum]
        congr 1
        · exact if_congr (left_mem_points_iff L H hd z hz hp) rfl rfl
        · exact if_congr (hwin p hp) rfl rfl }
  obtain ⟨hx, hzero⟩ := hL x₀ a' n hpd
  exact ⟨hx, fun m hm => (hneck m hm).elim fun j hj' => hj'.trans (hzero j)⟩

end FloerTheory.BorderedUniqueness

end
