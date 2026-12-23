import Canon.Bridge.Proofs.ChordDiagram.Series

/-!
# Unframed chord diagrams on circles

The space of unframed chord diagrams with `d` chords on `k` circles that the proofs on finite type
invariants use, `Canon.FiniteType.ChordSpace`, is the part of degree `d` of the official space
`ChordDiagram.ReducedSpace`. The diagrams set to zero are the same ones, and the class of a diagram
is the class of that diagram.

## Main definitions and results

* `Published2.Links.ChordDiagram.hasIsolatedChord_ofOther_iff`: the isolated chords agree.
* `Published2.Links.ChordDiagram.unframedEquiv`: the two spaces are the same in each degree.
* `Published2.Links.ChordDiagram.unframedSeriesEquiv`: so are the series.
-/

noncomputable section

open Finsupp
open Canon.FiniteType (Skeleton ChordWord FramedChordSpace ChordSpace)

namespace Published2.Links.ChordDiagram

open _root_.ChordDiagram

attribute [local instance 2000] instBEqOfDecidableEq

variable {k d : ℕ}

/-- For every chord diagram on circles, having an isolated chord means the same as for the official
diagram with the same chords. -/
theorem hasIsolatedChord_ofOther_iff
    (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d) :
    (OnCircles.ofOther D).HasIsolatedChord ↔ D.HasIsolatedChord := by
  refine ⟨fun h ↦ ?_, OnCircles.hasIsolatedChord_ofOther⟩
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  obtain ⟨S, hS, c, a, -, u, -, s, -, hc, hu⟩ := h
  obtain ⟨V, hV, rfl⟩ := mem_codes.1 hS
  obtain ⟨n, hn⟩ := hV c
  let g : Fin d → ℕ := fun j ↦ (flat V).idxOf (j : ℕ)
  have hg : Function.Injective g := fun i j h ↦ by
    have hmem : ∀ x : Fin d, (x : ℕ) ∈ flat V := fun x ↦ by
      obtain ⟨e, he⟩ := mem_flat.1 ((mem_flat_otherWords v).2 x.isLt)
      exact mem_flat.2 ⟨e, (hV e).mem_iff.1 he⟩
    exact Fin.val_injective ((List.idxOf_inj (hmem i)).1 h)
  have hl : ((v.word (Sum.inl c)).rotate n).map g = a :: (u ++ a :: s) := by
    rw [← hc, standardize_apply, ← hn, otherWords, ← List.map_rotate, List.map_map]
    rfl
  obtain ⟨x, l, hxl, hx, hl⟩ := List.map_eq_cons_iff.1 hl
  obtain ⟨p, q, rfl, hp, hq⟩ := List.map_eq_append_iff.1 hl
  obtain ⟨y, t, rfl, hy, -⟩ := List.map_eq_cons_iff.1 hq
  obtain rfl : y = x := hg (hy.trans hx.symm)
  refine Canon.FiniteType.ChordDiagram.hasIsolatedChord_mk.2
    ⟨y, Sum.inl c, [], p, t, ⟨n, by simpa using hxl⟩, fun b hb ↦ ?_⟩
  rw [← List.count_map_of_injective _ _ hg, hp]
  exact hu _ (hp ▸ List.mem_map_of_mem hb)

variable (k d) (R : Type*) [CommRing R]

/-- The relations of the official space hold for the terms with `d` chords in the space of the
proofs. -/
theorem relations_le_ker :
    fourTerm R k ⊔ oneTerm R k ≤
      LinearMap.ker (linearCombination R fun D ↦ ChordSpace.ofFramed R (Space.framedOf k d R D)) := by
  have h : (linearCombination R fun D ↦ ChordSpace.ofFramed R (Space.framedOf k d R D)) =
      ChordSpace.ofFramed R ∘ₗ linearCombination R (Space.framedOf k d R) :=
    Finsupp.lhom_ext' fun D ↦ LinearMap.ext_ring (by simp)
  refine sup_le (fun x hx ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [h, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.mem_ker.1 (Space.fourTerm_le_ker_framedOf k d R hx), map_zero]
  · rintro x ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, linearCombination_single, one_smul]
    by_cases ho : D.order = d
    · obtain ⟨D', rfl⟩ := OnCircles.exists_ofOther_eq D ho
      rw [Space.framedOf_ofOther, ChordSpace.ofFramed_ofDiagram]
      exact ChordSpace.satisfiesOneTerm_ofDiagram R D' ((hasIsolatedChord_ofOther_iff D').1 hD)
    · rw [Space.framedOf, dif_neg ho, map_zero]

/-- The terms with `d` chords of an official combination of unframed diagrams, in the space of the
proofs. -/
def toUnframed : ReducedSpace R k →ₗ[R] ChordSpace R (Skeleton.circles k) d :=
  Submodule.liftQ _ _ (relations_le_ker k d R)

/-- Reading a combination of diagrams in the official space and back changes nothing. -/
theorem toUnframed_ofUnframed (x : ChordSpace R (Skeleton.circles k) d) :
    toUnframed k d R (Space.ofUnframed k d R x) = x := by
  refine LinearMap.congr_fun (f := toUnframed k d R ∘ₗ Space.ofUnframed k d R) (g := LinearMap.id)
    (ChordSpace.linearMap_ext fun D ↦ ?_) x
  rw [LinearMap.comp_apply, Space.ofUnframed_ofDiagram, LinearMap.id_apply]
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [linearCombination_single, one_smul, Space.framedOf_ofOther, ChordSpace.ofFramed_ofDiagram]

/-- The classes of the diagrams with `d` chords span the official part of degree `d`. -/
theorem range_ofUnframed :
    LinearMap.range (Space.ofUnframed k d R) = ReducedSpace.degree R k d := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    exact Space.ofUnframed_mem_degree k d R x
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨D', rfl⟩ := OnCircles.exists_ofOther_eq D hD
    exact ⟨_, Space.ofUnframed_ofDiagram k d R D'⟩

/-- The space of unframed chord diagrams with `d` chords on `k` circles of the proofs is the
official part of degree `d`, for all `k` and `d` and every commutative ring. -/
def unframedEquiv : ChordSpace R (Skeleton.circles k) d ≃ₗ[R] ReducedSpace.degree R k d :=
  (LinearEquiv.ofLeftInverse (f := Space.ofUnframed k d R) (g := toUnframed k d R)
    (toUnframed_ofUnframed k d R)).trans (LinearEquiv.ofEq _ _ (range_ofUnframed k d R))

/-- The class of a diagram goes to the official class of that diagram. -/
theorem coe_unframedEquiv_ofDiagram (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d) :
    (unframedEquiv k d R (ChordSpace.ofDiagram R D) : ReducedSpace R k) =
      ReducedSpace.of R (OnCircles.ofOther D) :=
  Space.ofUnframed_ofDiagram k d R D

variable {k R}

/-- A series of unframed chord diagrams on circles, given by its terms, is an official series of
unframed chord diagrams. -/
def unframedSeriesEquiv : (∀ m, ChordSpace R (Skeleton.circles k) m) ≃ₗ[R] Completed R k :=
  LinearEquiv.piCongrRight fun m ↦ unframedEquiv k m R

/-- The official series of a family of terms is the one that the bridge to the official Kontsevich
integral uses. -/
theorem unframedSeriesEquiv_apply (Y : ∀ m, ChordSpace R (Skeleton.circles k) m) :
    unframedSeriesEquiv Y = Completed.ofUnframedTerms Y :=
  rfl

end Published2.Links.ChordDiagram

end
