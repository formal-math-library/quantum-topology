/-
Two families of banded points of a surface put together.
-/
import Canon.Lemmas.FurtherNotions.PointAction.MarkedIntervals
import Canon.Lemmas.FurtherNotions.PointAction.WideTangle
import Canon.Lemmas.FurtherNotions.TransverseEnds.DirectedLinks
import Canon.Lemmas.WRT.PointStateSpace.Cables

/-!
# Two families of banded points

Two families of banded points whose intervals are disjoint are put together.  The strands of the new
family are those of the two.  Tangles depend on the strands alone, so the strands of two neighbours
may also be regarded as those of one wide interval.

## Main definitions

* `FurtherNotions.PointAction.joinPoints P Q h`

## Main results

* `FurtherNotions.PointAction.isJoin_joinPoints`: its strands.
* `FurtherNotions.PointAction.IsJoin.isTangle_iff`: two families with the same strands have the same
  tangles.
* `FurtherNotions.PointAction.disjoint_intervalSet_segmentPoints`: the further strands in wide intervals
  are disjoint from the banded points.
-/

open Set Function Manifold Skein BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PointAction

variable {S : ExtendedSurface} {P Q : WRT.BandedPoints S}

/-- **Two families of banded points with disjoint intervals**, put together: first the points of
`P`, then those of `Q`. -/
def joinPoints (P Q : WRT.BandedPoints S) (h : Disjoint (intervalSet P) (intervalSet Q)) :
    WRT.BandedPoints S where
  count := P.count + Q.count
  interval := Fin.append P.interval Q.interval
  colour := Fin.append P.colour Q.colour
  contMDiffOn_interval := Fin.addCases (fun i => by
    rw [Fin.append_left]
    exact P.contMDiffOn_interval i) fun i => by
      rw [Fin.append_right]
      exact Q.contMDiffOn_interval i
  mfderivWithin_interval_ne_zero := Fin.addCases (fun i => by
    rw [Fin.append_left]
    exact P.mfderivWithin_interval_ne_zero i) fun i => by
      rw [Fin.append_right]
      exact Q.mfderivWithin_interval_ne_zero i
  interval_injective i j t ht s hs e := by
    have hPQ : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
        P.interval i t ≠ Q.interval j s := fun i j t ht s hs e =>
      disjoint_left.1 h ((mem_intervalSet P).2 ⟨i, t, ht, rfl⟩)
        ((mem_intervalSet Q).2 ⟨j, s, hs, e.symm⟩)
    induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_left] at e
        exact (P.interval_injective i j t ht s hs e).imp_left (congrArg _)
      | right j =>
        rw [Fin.append_left, Fin.append_right] at e
        exact (hPQ i j t ht s hs e).elim
    | right i => induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left, Fin.append_right] at e
        exact (hPQ j i s hs t ht e.symm).elim
      | right j =>
        rw [Fin.append_right, Fin.append_right] at e
        exact (Q.interval_injective i j t ht s hs e).imp_left (congrArg _)

variable (h : Disjoint (intervalSet P) (intervalSet Q))

/-- The first intervals are those of `P`. -/
theorem interval_joinPoints_castAdd (i : Fin P.count) :
    (joinPoints P Q h).interval (i.castAdd Q.count) = P.interval i :=
  Fin.append_left _ _ i

/-- The last intervals are those of `Q`. -/
theorem interval_joinPoints_natAdd (i : Fin Q.count) :
    (joinPoints P Q h).interval (i.natAdd P.count) = Q.interval i :=
  Fin.append_right _ _ i

/-- The intervals are those of the two families. -/
theorem intervalSet_joinPoints :
    intervalSet (joinPoints P Q h) = intervalSet P ∪ intervalSet Q := by
  ext x
  rw [mem_union, mem_intervalSet, mem_intervalSet, mem_intervalSet]
  constructor
  · rintro ⟨i, t, ht, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, t, ht, by rw [interval_joinPoints_castAdd]⟩
    | right i => exact .inr ⟨i, t, ht, by rw [interval_joinPoints_natAdd]⟩
  · rintro (⟨i, t, ht, rfl⟩ | ⟨i, t, ht, rfl⟩)
    · exact ⟨Fin.castAdd _ i, t, ht, by rw [interval_joinPoints_castAdd]⟩
    · exact ⟨Fin.natAdd _ i, t, ht, by rw [interval_joinPoints_natAdd]⟩

/-- The centres are those of the two families. -/
theorem markedPoints_joinPoints :
    markedPoints (joinPoints P Q h) = markedPoints P ∪ markedPoints Q := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, congrFun (interval_joinPoints_castAdd h i).symm 0⟩
    | right i => exact .inr ⟨i, congrFun (interval_joinPoints_natAdd h i).symm 0⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd _ i, congrFun (interval_joinPoints_castAdd h i) 0⟩
    · exact ⟨Fin.natAdd _ i, congrFun (interval_joinPoints_natAdd h i) 0⟩

/-- Any colours of the points are colours of the two families. -/
theorem joinPoints_colour (c : Fin (P.count + Q.count) → ℕ) :
    { joinPoints P Q h with colour := c } =
      joinPoints { P with colour := fun i => c (i.castAdd _) }
        { Q with colour := fun i => c (i.natAdd _) } h := by
  simp only [joinPoints]
  congr
  exact Fin.append_castAdd_natAdd.symm

/-- **The strands are those of the two families.** -/
theorem isJoin_joinPoints : IsJoin P Q (joinPoints P Q h) := by
  have hW : ∀ (W : WRT.BandedPoints S) (i : Fin W.count) {N : ℕ}, W.colour i = N → ∀ k : Fin N,
      ∃ j, ∀ t, W.cable j t = W.interval i (cableStrand N k t) := by
    rintro W i _ rfl k
    exact exists_cable_eq W i k
  refine ⟨fun k => ?_, fun k => ?_, fun j => ?_⟩
  · obtain ⟨j, hj⟩ := hW (joinPoints P Q h) ((finSigmaFinEquiv.symm k).1.castAdd _)
      (Fin.append_left _ _ _) (finSigmaFinEquiv.symm k).2
    exact ⟨j, fun t _ => by rw [hj, interval_joinPoints_castAdd]; rfl⟩
  · obtain ⟨j, hj⟩ := hW (joinPoints P Q h) ((finSigmaFinEquiv.symm k).1.natAdd _)
      (Fin.append_right _ _ _) (finSigmaFinEquiv.symm k).2
    exact ⟨j, fun t _ => by rw [hj, interval_joinPoints_natAdd]; rfl⟩
  · have hc : ∀ {N N' : ℕ} (e : N = N') (k : Fin N),
        cableStrand N k = cableStrand N' (k.cast e) := by
      rintro _ _ rfl k
      rfl
    have hj : ∀ t, (joinPoints P Q h).cable j t = (joinPoints P Q h).interval
      (finSigmaFinEquiv.symm j).1 (cableStrand _ (finSigmaFinEquiv.symm j).2 t) := fun _ => rfl
    generalize finSigmaFinEquiv.symm j = x at hj
    obtain ⟨i, k⟩ := x
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨l, hl⟩ := exists_cable_eq P i (k.cast (Fin.append_left _ _ _))
      exact .inl ⟨l, fun t _ => (hj t).trans ((congrFun (interval_joinPoints_castAdd h i) _).trans
        ((congrArg (P.interval i) (congrFun (hc _ k) t)).trans (hl t).symm))⟩
    | right i =>
      obtain ⟨l, hl⟩ := exists_cable_eq Q i (k.cast (Fin.append_right _ _ _))
      exact .inr ⟨l, fun t _ => (hj t).trans ((congrFun (interval_joinPoints_natAdd h i) _).trans
        ((congrArg (Q.interval i) (congrFun (hc _ k) t)).trans (hl t).symm))⟩

/-- **Tangles depend on the strands alone.** -/
theorem IsJoin.isTangle_iff {W W' : WRT.BandedPoints S} (h : IsJoin P Q W) (h' : IsJoin P Q W')
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    [IsManifold (𝓡∂ (2 + 1)) ∞ X] {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {L : Set X} :
    W.IsTangle c L ↔ W'.IsTangle c L := by
  have hs : ∀ {V V' : WRT.BandedPoints S}, IsJoin P Q V → IsJoin P Q V' →
      ∀ j, ∃ l, ∀ t ∈ Icc (-1 : ℝ) 1, V'.cable l t = V.cable j t := fun h h' j => by
    rcases h.cases j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact (h'.left k).imp fun l hl t ht => (hl t ht).trans (hk t ht).symm
    · exact (h'.right k).imp fun l hl t ht => (hl t ht).trans (hk t ht).symm
  have key : ∀ {V V' : WRT.BandedPoints S}, IsJoin P Q V → IsJoin P Q V' → V.IsTangle c L →
      V'.IsTangle c L := by
    rintro V V' h h' ⟨hL, hε⟩
    choose f hf using hs h h'
    choose g hg using hs h' h
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    refine ⟨IsDirectedRelLink.reindex hL ⟨g, f, fun l => (WRT.BandedPoints.cable_eq_cable h0 h0
      ((hf _ 0 h0).trans (hg l 0 h0))).1, fun j => (WRT.BandedPoints.cable_eq_cable h0 h0
        ((hg _ 0 h0).trans (hf j 0 h0))).1⟩ fun l t ht => ?_, ?_⟩
    · exact congrArg (fun x => c (halfLineMk 0, x)) (hg l t ht).symm
    · rwa [h'.cableSet_eq, ← h.cableSet_eq]
  exact ⟨key h h', key h' h⟩

/-- The further strands in wide intervals are disjoint from the banded points. -/
theorem disjoint_intervalSet_segmentPoints {E : Fin P.count → ℂ → S.surface.carrier}
    (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (hEt : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (1 / 4 * t : ℝ) = P.interval i t) {v : ℂ}
    (hv : v = (1 / 8 : ℝ)) (hv0 : v ≠ 0) (m : Fin P.count → ℕ) :
    Disjoint (intervalSet P) (intervalSet (segmentPoints hE hEi hEd (5 / 8 : ℝ) hv0 m)) := by
  subst hv
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨i, t, ht, rfl⟩ := (mem_intervalSet P).1 hx
  obtain ⟨j, s, hs, h⟩ : ∃ (j : Fin P.count) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 ∧
      E j ((5 / 8 : ℝ) + s • ((1 / 8 : ℝ) : ℂ)) = P.interval i t := (mem_intervalSet _).1 hx'
  rw [← hEt i t ht] at h
  obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hEd hij) ⟨_, rfl⟩ ⟨_, h⟩
  have h1 := congrArg Complex.re (hEi i h)
  rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re,
    Complex.ofReal_re] at h1
  linarith [ht.2, hs.1]

end FurtherNotions.PointAction
