/-
Banded points with their intervals run backwards.
-/
import Canon.Lemmas.Skein.Relative.Reparam
import Canon.Lemmas.WRT.PointStateSpace.Relabel

/-!
# Banded points run backwards

Banded points whose intervals are run through in the other direction have the same tangles, as the
strands of a cable lie symmetrically in its interval.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.backwardPoints`

## Main results

* `FurtherTheorems.GraphLikeBasis.isTangle_backwardPoints_iff`: the tangles are the same.
-/

noncomputable section

open BordismB Set WRT
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

/-- A strand of a cable, run backwards from the other end of the interval, is the strand which has
its number from that end. -/
theorem neg_cableStrand {n : ℕ} (k : Fin n) (t : ℝ) :
    -Skein.cableStrand n k t = Skein.cableStrand n k.rev (-t) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.2).ne'
  have hk : ((k.rev : ℕ) : ℝ) = n - (k + 1) := by
    rw [Fin.val_rev, Nat.cast_sub k.2]
    push_cast
    ring
  simp only [Skein.cableStrand, Skein.cableCentre, hk]
  field_simp
  ring

variable {S : ExtendedSurface}

/-- The banded points with all their intervals run backwards. -/
def backwardPoints (P : BandedPoints S) : BandedPoints S where
  count := P.count
  interval i t := P.interval i (-t)
  colour := P.colour
  contMDiffOn_interval i := (P.contMDiffOn_interval i).comp contDiff_neg.contMDiff.contMDiffOn
    fun t ht => ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  mfderivWithin_interval_ne_zero i t ht h := by
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
    have h1 := ((P.contMDiffOn_interval i _ ht').mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp t
      (hasDerivWithinAt_neg t (Icc (-1) 1)).hasFDerivWithinAt.hasMFDerivWithinAt
      fun s hs => ⟨neg_le_neg hs.2, neg_le.1 hs.1⟩
    have h2 := (h1.mfderivWithin
      (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt).symm.trans h
    refine P.mfderivWithin_interval_ne_zero i _ ht' (ContinuousLinearMap.ext fun (v : ℝ) => ?_)
    have h3 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A (-v)) h2
    exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (P.interval i) (Icc (-1) 1) (-t))
      (show v = (-v : ℝ) * -1 by ring)).trans h3
  interval_injective i j t ht s hs h := by
    obtain ⟨hi, he⟩ := P.interval_injective i j (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩ (-s)
      ⟨neg_le_neg hs.2, neg_le.1 hs.1⟩ h
    exact ⟨hi, neg_injective he⟩

/-- The strands of the cables, run backwards. -/
theorem exists_cable_backwardPoints (P : BandedPoints S) :
    ∃ π : Fin (backwardPoints P).strandCount ≃ Fin P.strandCount,
      ∀ j t, (backwardPoints P).cable j t = P.cable (π j) (-t) := by
  refine ⟨finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongrRight fun i => (Fin.revPerm : Equiv.Perm (Fin (P.colour i)))).trans
      finSigmaFinEquiv), fun j t => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := (finSigmaFinEquiv (n := P.colour)).surjective j
  have key : ∀ (R : BandedPoints S) (x : Σ i, Fin (R.colour i)) (t : ℝ),
      R.cable (finSigmaFinEquiv x) t = R.interval x.1 (Skein.cableStrand _ x.2 t) := fun R x t =>
    congrArg (fun y : Σ i, Fin (R.colour i) => R.interval y.1 (Skein.cableStrand _ y.2 t))
      (finSigmaFinEquiv.symm_apply_apply x)
  refine (key (backwardPoints P) ⟨i, k⟩ t).trans ((congrArg (P.interval i)
    (neg_cableStrand k t)).trans ((key P ⟨i, k.rev⟩ (-t)).symm.trans ?_))
  exact congrArg (fun x : Σ i, Fin (P.colour i) => P.cable (finSigmaFinEquiv ⟨x.1, x.2.rev⟩) (-t))
    (finSigmaFinEquiv.symm_apply_apply (⟨i, k⟩ : Σ i, Fin (P.colour i))).symm

/-- **Banded points run backwards have the same tangles.** -/
theorem isTangle_backwardPoints_iff (P : BandedPoints S) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {L : Set X} :
    (backwardPoints P).IsTangle c L ↔ P.IsTangle c L := by
  obtain ⟨π, hπ⟩ := exists_cable_backwardPoints P
  have hset : (backwardPoints P).cableSet = P.cableSet := by
    ext x
    constructor
    · rintro ⟨j, t, ht, rfl⟩
      exact ⟨π j, -t, ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩, (hπ j t).symm⟩
    · rintro ⟨j, t, ht, rfl⟩
      exact ⟨π.symm j, -t, ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩, by
        rw [hπ, π.apply_symm_apply, neg_neg]⟩
  unfold BandedPoints.IsTangle
  rw [hset]
  refine and_congr_left fun _ =>
    ⟨fun h => (Skein.IsDirectedRelLink.comp_neg h).reindex π.symm fun j t _ => ?_,
      fun h => (Skein.IsDirectedRelLink.comp_neg h).reindex π fun j t _ => ?_⟩
  · rw [hπ, π.apply_symm_apply, neg_neg]
  · rw [hπ]

end FurtherTheorems.GraphLikeBasis

end
