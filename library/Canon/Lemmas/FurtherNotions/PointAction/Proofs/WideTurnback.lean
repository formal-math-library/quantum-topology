/-
Turnbacks among the first strands of wide intervals.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.RowBrackets
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SplitZero

/-!
# Turnbacks among the first strands of wide intervals

A wide interval carries the strands of a banded point and to their right as many further strands.
All planar matchings of these strands but one join two neighbours of the banded point.

## Main results

* `FurtherNotions.PointAction.eq_of_forall_rowMap_ne`: the matchings.
* `FurtherNotions.PointAction.cylinderBox_segmentPoints`: the box over two neighbours.
-/

noncomputable section

open BordismB Function Manifold Set Skein
open Canon (PlanarMatching)
open Canon.PlanarMatching
open WRT (BandedPoints)
open WRT.PointStateSpace (cylinderBox)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

/-- Under an arc between two points of a row there are neighbours which are joined. -/
theorem exists_neighbours {N : ℕ} (m : PlanarMatching 0 N) {x : Fin N} (hx : x < rowMap m x) :
    ∃ k k' : Fin N, (k : ℕ) + 1 = k' ∧ k' ≤ rowMap m x ∧ rowMap m k = k' := by
  induction hd : (rowMap m x : ℕ) - x using Nat.strong_induction_on generalizing x with
  | _ d ih =>
    subst hd
    have hx' : (x : ℕ) < rowMap m x := hx
    rcases (Nat.succ_le_of_lt hx').eq_or_lt with h | h
    · exact ⟨x, rowMap m x, h, le_rfl, rfl⟩
    · let z : Fin N := ⟨x + 1, h.trans (rowMap m x).2⟩
      have hz : x < z := Fin.lt_def.2 (Nat.lt_succ_self _)
      obtain ⟨h1, h2⟩ := rowMap_mem_of_mem m hz (Fin.lt_def.2 h)
      have h3 : z < rowMap m z := lt_of_le_of_ne (Fin.le_def.2 h1) (rowMap_ne m z).symm
      obtain ⟨k, k', hk, hk', hm⟩ := ih _ (by
        have h4 : (rowMap m z : ℕ) < rowMap m x := h2
        have h5 : (z : ℕ) < rowMap m z := h3
        have h6 : (z : ℕ) = x + 1 := rfl
        omega) h3 rfl
      exact ⟨k, k', hk, hk'.trans h2.le, hm⟩

/-- **The planar matchings without turnbacks in the first half** of a row are all equal. -/
theorem eq_of_forall_rowMap_ne {n : ℕ} {m m' : PlanarMatching 0 (n + n)}
    (h : ∀ k k' : Fin n, (k : ℕ) + 1 = k' → rowMap m (k.castAdd n) ≠ k'.castAdd n)
    (h' : ∀ k k' : Fin n, (k : ℕ) + 1 = k' → rowMap m' (k.castAdd n) ≠ k'.castAdd n) : m = m' := by
  have key : ∀ m : PlanarMatching 0 (n + n),
      (∀ k k' : Fin n, (k : ℕ) + 1 = k' → rowMap m (k.castAdd n) ≠ k'.castAdd n) →
      leftEnds m = Finset.univ.filter fun x : Fin (n + n) => (x : ℕ) < n := by
    intro m h
    have h1 : ∀ x : Fin (n + n), (x : ℕ) < n → n ≤ rowMap m x := by
      have h2 : ∀ x : Fin (n + n), x < rowMap m x → n ≤ rowMap m x := fun x hx => by
        obtain ⟨k, k', hk, hk', hm⟩ := exists_neighbours m hx
        by_contra hlt
        have h3 : (k' : ℕ) ≤ rowMap m x := hk'
        exact h ⟨k, by omega⟩ ⟨k', by omega⟩ hk hm
      intro x hx
      rcases lt_rowMap_or_rowMap_lt m x with h3 | h3
      · exact h2 x h3
      · have h4 := h2 (rowMap m x) (by rwa [rowMap_rowMap])
        rw [rowMap_rowMap] at h4
        omega
    have hinj : Injective fun k : Fin n => (⟨rowMap m (k.castAdd n) - n, by
        have := (rowMap m (k.castAdd n)).2
        omega⟩ : Fin n) := fun k k' hk => by
      have h2 := h1 (k.castAdd n) k.2
      have h3 := h1 (k'.castAdd n) k'.2
      have h4 := congrArg Fin.val hk
      exact Fin.castAdd_injective n n ((rowMap_involutive m).injective
        (Fin.ext (by dsimp only at h4; omega)))
    ext x
    rw [mem_leftEnds, Finset.mem_filter_univ]
    refine ⟨fun hx => ?_, fun hx => Fin.lt_def.2 (hx.trans_le (h1 x hx))⟩
    by_contra hlt
    obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj ⟨x - n, by omega⟩
    have h2 := h1 (k.castAdd n) k.2
    have h3 := congrArg Fin.val hk
    have h4 : rowMap m (k.castAdd n) = x := Fin.ext (by dsimp only at h3; omega)
    rw [← h4, rowMap_rowMap, h4] at hx
    exact hlt (lt_trans (Fin.lt_def.1 hx) k.2)
  exact eq_of_leftEnds_eq ((key m h).trans (key m' h').symm)

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- Over neighbouring strands of `P` the boxes of the wide intervals of `exists_wideCharts` are
those of `P`. -/
theorem cylinderBox_segmentPoints {n m : Fin P.count → ℕ}
    {F : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (hF : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (F i)) (hFi : ∀ i, Injective (F i))
    (hFd : Pairwise fun i j => Disjoint (range (F i)) (range (F j)))
    (hFP : ∀ i (k k' : Fin (n i)), ∀ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
      F i !₂[(1 + u) * (n i / (n i + m i : ℕ)) - 1, 0] = P.interval i u)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w = !₂[1, 0]) (hw0 : w ≠ 0) (i : Fin P.count)
    (k k' : Fin (n i)) (a : ℝ) :
    cylinderBox (segmentPoints hF hFi hFd 0 hw0 fun i => n i + m i) i (k.castAdd (m i))
      (k'.castAdd (m i)) a = cylinderBox { P with colour := n } i k k' a := by
  subst hw
  have hn : (0 : ℝ) < n i := by exact_mod_cast k.pos
  have hnm : (0 : ℝ) < (n i + m i : ℕ) := by exact_mod_cast Nat.add_pos_left k.pos _
  have h := image_Icc_affine (f := (segmentPoints hF hFi hFd 0 hw0 fun i => n i + m i).interval i)
    (g := P.interval i) (div_pos hn hnm)
    (d := n i / (n i + m i : ℕ) - 1) fun u hu => by
      refine Eq.trans (congrArg (F i) ?_) (hFP i k k' u hu)
      ext j
      fin_cases j
      · simp
        ring
      · simp
  refine Set.ext fun w => and_congr_right fun _ => iff_of_eq (congrArg (_ ∈ ·) (Eq.trans
    (congrArg (_ '' ·) (congrArg₂ Icc ?_ ?_)) h))
  all_goals
    refine (cableStrand_castAdd _ _ _).trans ?_
    ring

end FurtherNotions.PointAction

end
