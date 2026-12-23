/-
The 2–3 move as a replacement of patches.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.BipyramidLinks

/-!
# The 2–3 move as a replacement of patches

The lemmas on moves of gluings keep the 2–3 move as a replacement of two tetrahedra with a common
face by three tetrahedra around an axis, together with the correspondence of the vertices and
oriented edges before and after it.  The gluings that this replacement relates, in all surroundings,
are those related by the official 2–3 move, and the correspondence is the one that comes from the
faces which the move keeps.

## Main results

* `Published2.Links.GluingPatch.isTwoThreeMove_iff_assemble`: the gluings before and after.
* `Published2.Links.GluingPatch.transfer_endPair`, `Published2.Links.GluingPatch.transfer_axis`,
  `Published2.Links.GluingPatch.bijective_transfer`: the vertices and oriented edges.
-/

open Equiv TetrahedralGluing TetrahedralGluing.Patch

namespace Published2.Links.GluingPatch

/-- **The 2–3 move.**  One gluing arises from another by the official 2–3 move exactly when, up to
isomorphisms of gluings, they are the two sides of `bipyramidReplacement` in some surroundings: the
two tetrahedra with a common face, and the three tetrahedra around an axis. -/
theorem isTwoThreeMove_iff_assemble {σ σ' : Type} (K : TetrahedralGluing σ)
    (L : TetrahedralGluing σ') :
    K.IsTwoThreeMove L ↔ ∃ (τ : Type) (C : Context τ (Fin 2 × Fin 3)),
      K.IsIso (twoBipyramid.assemble C) ∧ L.IsIso (threeBipyramid.assemble C) := by
  constructor
  · rintro ⟨τ, K₀, L₀, h, hK, hL⟩
    obtain ⟨C, rfl, rfl⟩ := h.exists_eq_bipyramid
    exact ⟨τ, C, hK, hL⟩
  · rintro ⟨τ, C, hK, hL⟩
    exact ⟨τ, _, _, isMove23_bipyramid C, hK, hL⟩

variable {τ : Type} (C : Context τ (Fin 2 × Fin 3))

/-- The replacement carries the vertices and oriented edges of a face which the 2–3 move keeps to
the corresponding ones of this face after the move.  Every vertex and every edge before the move
lies in such a face. -/
theorem transfer_endPair (f : (τ ⊕ Fin 2) × Fin 4) (hf : f.1.isRight → f.2 ≠ 3) {i j : Fin 4}
    (hi : i ≠ f.2) (hj : j ≠ f.2) :
    bipyramidReplacement.transfer C (.inl ((twoBipyramid.assemble C).endPair (f.1, i, j))) =
      (threeBipyramid.assemble C).endPair
        ((move23Face f).1.1, (move23Face f).2 i, (move23Face f).2 j) := by
  obtain ⟨t | s, k⟩ := f
  · rfl
  · have key : ∀ (s : Fin 2) (k i j : Fin 4), k ≠ 3 → i ≠ k → j ≠ k →
        threeBipyramid.InnerNear 3 (bipyramidReplacement.fwd (s, i, j))
          (⟨(k : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩,
            (if s = 0 then (1 : Perm (Fin 4)) else swap k 3) i,
            (if s = 0 then (1 : Perm (Fin 4)) else swap k 3) j) := by
      decide +kernel
    refine ((key s k i j (hf rfl) hi hj).innerPair_eq C).trans ?_
    rw [innerPair, move23Face]
    split_ifs <;> rfl

/-- The two new oriented edges are those of the axis, which joins the two vertices opposite the
common face. -/
theorem transfer_axis :
    bipyramidReplacement.transfer C (.inr 0) =
        (threeBipyramid.assemble C).endPair (.inr 0, 3, 0) ∧
      bipyramidReplacement.transfer C (.inr 1) =
        (threeBipyramid.assemble C).endPair (.inr 0, 0, 3) :=
  ⟨rfl, rfl⟩

/-- The vertices and oriented edges after the move are those before it and the two orientations of
the axis. -/
theorem bijective_transfer : Function.Bijective (bipyramidReplacement.transfer C) := by
  refine ⟨fun u v h => ?_, bipyramidReplacement.transfer_surjective C⟩
  have hg := bipyramidReplacement.eqvGen_of_transfer_eq C h
  clear h
  induction hg with
  | rel u v h =>
    obtain ⟨m, hm, -⟩ := h
    exact absurd hm List.not_mem_nil
  | refl u => rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih ih' => exact ih.trans ih'

end Published2.Links.GluingPatch
