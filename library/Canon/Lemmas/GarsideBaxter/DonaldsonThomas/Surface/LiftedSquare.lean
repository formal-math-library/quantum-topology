/-
The lifted square of two glued sides of faces without self-folding.
-/
import Canon.Lemmas.FareySet.FlipSurface
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.LiftedChart

/-!
# Lifted squares of glued sides

Two glued sides of faces with three different edges lift to a square of the lifted triangulation
that can be flipped.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_isFlippableSquare_of_isMate`: the square.
-/

open Surface FareySet FareySet.IdealTriangulation

namespace GarsideBaxter.DonaldsonThomas

variable {M : Type*} [TopologicalSpace M] {P : Finset M} {X : Type*} [TopologicalSpace X]
  [SimplyConnectedSpace X] {p : X → ↥((P : Set M)ᶜ)} {C : Type*} [CircularOrder C] {G : Type*}
  [Group G] [MulAction G C] [MulAction G X] {cusp : C → Filter X} {ι : Type*} {n : ℕ}

/-- **The square of two glued sides.**  If the faces at two glued sides have three different edges
each, the sides lift to the diagonal of a square that can be flipped. -/
theorem exists_isFlippableSquare_of_isMate (U : FareySet.IdealTriangulation G p cusp ι)
    {μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (hπ : IsCornerMap G U.label μ.side π) {q q' : Fin n × Fin 3}
    (hq : μ.IsMate q q') (hμ : Function.Injective (μ.side q.1))
    (hμ' : Function.Injective (μ.side q'.1)) :
    ∃ i a b c d, U.IsFlippableSquare i a b c d ∧ π (b, d, a) = q ∧ π (d, b, c) = q' := by
  obtain ⟨v, a, b, c, h, h', rfl, rfl⟩ := exists_adjacent_corners hπ U.label_smul U.exists_smul_eq
    U.not_crosses U.isFareyAction.btw_smul hq
  -- the other sides of the two faces
  have hbv : IsCorner U.label b v a := h.rotate.rotate
  have hvc : IsCorner U.label v c a := h'.rotate
  have hab : IsCorner U.label a b v := h.rotate
  have hca : IsCorner U.label c a v := h'.rotate.rotate
  have hne : ∀ {r : Fin n × Fin 3}, Function.Injective (μ.side r.1) → ∀ {s : Sym2 C} {j : Fin 3},
      j ≠ 0 → U.label s = some (μ.side r.1 (r.2 + j)) → U.label s ≠ some (μ.side r.1 r.2) :=
    fun {r} hr {s j} hj hs he => hj (by simpa using hr (Option.some.inj (hs.symm.trans he)))
  have hk : U.label s(v, a) = some (μ.side (π (v, a, b)).1 (π (v, a, b)).2) := hπ.label_eq _ _ _ h
  refine ⟨_, b, v, c, a, ⟨⟨?_, ?_, hbv.2.1, hvc.2.1, hca.2.1, hab.2.1, h.2.1⟩, hk, ?_, ?_, ?_, ?_⟩,
    rfl, rfl⟩
  · exact (hca.1.trans_left hab.1).cyclic_left
  · exact (hbv.1.trans_left hvc.1).cyclic_left
  all_goals rw [hq.2] at hk
  · have e := hπ.label_eq _ _ _ hbv
    rw [hπ.rotate _ _ _ h.rotate, hπ.rotate _ _ _ h] at e
    exact hne hμ (j := 1 + 1) (by decide) (e.trans (by rw [add_assoc]))
  · rw [hq.2]
    have e := hπ.label_eq _ _ _ hvc
    rw [hπ.rotate _ _ _ h'] at e
    exact hne hμ' (by decide) e
  · rw [hq.2]
    have e := hπ.label_eq _ _ _ hca
    rw [hπ.rotate _ _ _ h'.rotate, hπ.rotate _ _ _ h'] at e
    exact hne hμ' (j := 1 + 1) (by decide) (e.trans (by rw [add_assoc]))
  · have e := hπ.label_eq _ _ _ hab
    rw [hπ.rotate _ _ _ h] at e
    exact hne hμ (by decide) e

end GarsideBaxter.DonaldsonThomas
