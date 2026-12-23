/-
Unions of connected halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedSpace
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FilledPart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionMap

/-!
# Unions of connected halves

The union of two connected halves is connected, and it has a torus end if one of them has one.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.isConnected_of_card_pos`
-/

open Set

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ}
  {c : N → Quaternion ℝ} {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

/-- **The union of two connected halves is connected** if one of them has a torus end. -/
theorem IsUnion.isConnected_of_card_pos [Nonempty N] [PreconnectedSpace L.toPiece]
    [PreconnectedSpace R.toPiece] (h : L.IsUnion R X i k T) (hL : 0 < L.card) : X.IsConnected := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  refine ⟨X.card_pos_iff.2 fun hX => ?_, fun U hU _ hne => ?_⟩
  · have h1 : i '' {x | L.neckTime x ≤ 0} = {z | σ z ≤ -T} := by
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨x, hx, rfl⟩
        have hx : L.neckTime x ≤ 0 := hx
        show σ (i x) ≤ -T
        rw [hσ.left.apply_eq x (by linarith)]
        linarith
      · have hz : σ z ≤ -T := hz
        have h2 : z ∈ i.target := hσ.left.target_eq.superset (show σ z < T by linarith)
        have h3 := hσ.left.source_eq.subset (i.map_target h2)
        refine ⟨i.symm z, ?_, i.right_inv h2⟩
        have h4 := hσ.left.apply_eq (i.symm z) h3
        rw [i.right_inv h2] at h4
        show L.neckTime (i.symm z) ≤ 0
        linarith
    have h2 : IsCompact {x | L.neckTime x ≤ 0} := by
      have h3 : {x | L.neckTime x ≤ 0} ⊆ i.source := fun x hx =>
        hσ.left.source_eq.superset (lt_of_le_of_lt (show L.neckTime x ≤ 0 from hx) (by linarith))
      have h4 : IsClosed {z | σ z ≤ -T} := isClosed_le hσ.time.contMDiff.continuous continuous_const
      have h5 := h4.isCompact.image_of_continuousOn (f := i.symm) (i.continuousOn_symm.mono
        fun z hz => hσ.left.target_eq.superset
          (lt_of_le_of_lt (show σ z ≤ -T from hz) (by linarith)))
      rw [← h1] at h5
      exact (i.toPartialEquiv.symm_image_image_of_subset_source h3).subst h5
    obtain ⟨r, hr⟩ := (h2.image L.contMDiff_time.continuous).bddAbove
    have h3 : 0 < max r 0 + 1 := by positivity
    have h4 := L.time_toFun ⟨0, hL⟩ _ 0 h3
    have h5 := hr ⟨_, (L.neckTime_eq_of_time _ (h3.trans_eq h4.symm)).trans_le (by norm_num), rfl⟩
    rw [h4] at h5
    linarith [le_max_left r 0]
  · obtain ⟨y⟩ := ‹Nonempty N›
    have hi : IsPreconnected (i '' {x | L.neckTime x < 2 * T}) :=
      (L.isPreconnected_lt (by linarith)).image i (i.continuousOn.mono hσ.left.source_eq.superset)
    have hk : IsPreconnected (k '' {x | R.neckTime x < 2 * T}) :=
      (R.isPreconnected_lt (by linarith)).image k (k.continuousOn.mono hσ.right.source_eq.superset)
    have h1 : i (L.neck (T, y)) = k (R.neck (T, y)) := by
      rw [h.apply_neck T y (by linarith) (by linarith)]
      congr 3
      ring
    have hT' : (0 : ℝ) < T := by linarith
    have h2 : IsPreconnected (i '' {x | L.neckTime x < 2 * T} ∪ k '' {x | R.neckTime x < 2 * T}) :=
      IsPreconnected.union (k (R.neck (T, y)))
        ⟨_, (L.isProductEnd.height (T, y) hT').trans_lt (by linarith), h1⟩
        ⟨_, (R.isProductEnd.height (T, y) hT').trans_lt (by linarith), rfl⟩ hi hk
    refine eq_univ_of_univ_subset (IsPreconnected.subset_isClopen ?_ hU (by rwa [univ_inter]))
    convert h2 using 1
    refine (eq_univ_of_forall fun z => ?_).symm
    exact (h.exists_eq_or z).imp (fun h => h) fun h => h

end FurtherProofs.PropertyP.TwistedHalf
