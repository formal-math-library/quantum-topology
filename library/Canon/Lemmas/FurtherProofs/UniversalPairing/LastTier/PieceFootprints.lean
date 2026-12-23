/-
The footprints of the groups of pieces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Footprints

/-!
# The footprints of pieces

A piece of a part of a manifold is known by its group.  If the group has a fibre, then the mark of
the piece consists of its fibres and their roots.  If it has none, the group itself is the mark.

## Main definitions

* `UniversalPairing.pieceFootprint`: the footprint of the group of a piece.

## Main results

* `UniversalPairing.pieceFootprint_stabilizer_smul`: it is equivariant.
-/

open Function MulAction

noncomputable section

namespace UniversalPairing

variable {X : Type} [Group X]

open Classical in
/-- **The footprint of a piece with the group `K`**: the fibres of `K`, or `K` if there are none. -/
def pieceFootprint (K : Subgroup X) : Footprint X :=
  if ∃ t, t ≠ 1 ∧ IsFibreOf t K then
    ⟨0, {x | ∃ t, t ≠ 1 ∧ IsFibreOf t K ∧ PowerClass.mk x = .mk t}, K⟩
  else ⟨1, K, K⟩

@[simp]
theorem keeper_pieceFootprint (K : Subgroup X) : (pieceFootprint K).keeper = K := by
  rw [pieceFootprint]
  split <;> rfl

/-- The footprint of a piece with a unique fibre up to powers. -/
theorem pieceFootprint_of_isFibreOf {K : Subgroup X} {t : X} (ht : t ≠ 1) (h : IsFibreOf t K)
    (huniq : ∀ s, s ≠ 1 → IsFibreOf s K → PowerClass.mk s = .mk t) :
    pieceFootprint K = ⟨0, {x | PowerClass.mk x = .mk t}, K⟩ := by
  rw [pieceFootprint, if_pos ⟨t, ht, h⟩]
  refine Footprint.ext rfl (Set.ext fun x => ?_) rfl
  exact ⟨fun ⟨s, hs, hsK, hx⟩ => hx.trans (huniq s hs hsK), fun hx => ⟨t, ht, h, hx⟩⟩

/-- The footprint of a piece without fibres. -/
theorem pieceFootprint_of_eq_one {K : Subgroup X} (h : ∀ t, IsFibreOf t K → t = 1) :
    pieceFootprint K = ⟨1, K, K⟩ :=
  if_neg fun ⟨t, ht, htK⟩ => ht (h t htK)

/-- Isomorphisms keep the footprints of pieces. -/
theorem comap_pieceFootprint_map {Y : Type} [Group Y] (e : X ≃* Y) (K : Subgroup X) :
    (pieceFootprint (K.map e.toMonoidHom)).comap e.toMonoidHom = pieceFootprint K := by
  have hfib : ∀ t, IsFibreOf (e t) (K.map e.toMonoidHom) ↔ IsFibreOf t K := fun t =>
    isFibreOf_map_iff (f := e.toMonoidHom) e.injective
  have hK : (K.map e.toMonoidHom).comap e.toMonoidHom = K :=
    Subgroup.comap_map_eq_self_of_injective e.injective K
  by_cases h : ∃ t, t ≠ 1 ∧ IsFibreOf t K
  · have h' : ∃ t, t ≠ 1 ∧ IsFibreOf t (K.map e.toMonoidHom) := by
      obtain ⟨t, ht, htK⟩ := h
      exact ⟨e t, (map_ne_one_iff e e.injective).2 ht, (hfib t).2 htK⟩
    rw [pieceFootprint, pieceFootprint, if_pos h, if_pos h']
    refine Footprint.ext rfl (Set.ext fun x => ?_) hK
    refine e.surjective.exists.trans (exists_congr fun t => ?_)
    rw [hfib, map_ne_one_iff e e.injective]
    exact and_congr_right' (and_congr_right' ((PowerClass.map_injective (f := e.toMonoidHom)
      e.injective).eq_iff (a := .mk x) (b := .mk t)))
  · have h' : ¬ ∃ t, t ≠ 1 ∧ IsFibreOf t (K.map e.toMonoidHom) := by
      rintro ⟨t, ht, htK⟩
      obtain ⟨t, rfl⟩ := e.surjective t
      exact h ⟨t, (map_ne_one_iff e e.injective).1 ht, (hfib t).1 htK⟩
    rw [pieceFootprint, pieceFootprint, if_neg h, if_neg h']
    exact Footprint.ext rfl (congrArg SetLike.coe hK) hK

/-- **The footprints of pieces are equivariant.** -/
theorem pieceFootprint_stabilizer_smul {V : Type*} [MulAction X V] (x : X) (v : V) :
    pieceFootprint (stabilizer X (x • v)) = x • pieceFootprint (stabilizer X v) := by
  have h := comap_pieceFootprint_map (MulAut.conj x⁻¹) (stabilizer X (x • v))
  rw [← stabilizer_smul_eq_stabilizer_map_conj, inv_smul_smul] at h
  exact h.symm

end UniversalPairing
