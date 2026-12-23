/-
Orbifolds which are quotients of manifolds by one involution.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Double

/-!
# Quotients by one involution

## Main definition

* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution s m`: the orbifold is the quotient of the
  manifold over it by the involution `m`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The orbifold is the quotient of the manifold over it by the involution `m`: the moves `s` are
this involution and the identity. -/
structure IsInvolution (s : Finset (Move I X)) (m : Move I X) : Prop where
  isUniformized : IsUniformized (univ : Set (Cover I X)) s
  mem : m ∈ s
  move_eq {a : Move I X} : a ∈ s → a ≠ m → ∀ y, move a y = y
  move_ne {y : Cover I X} : y ∈ regular → move m y ≠ y

namespace IsInvolution

variable {s : Finset (Move I X)} {m : Move I X} (h : IsInvolution s m) {y z : Cover I X}
include h

theorem source_eq : (move m).source = univ :=
  univ_subset_iff.1 (h.isUniformized.subset_source h.mem)

theorem proj_move (y : Cover I X) : proj (move m y) = proj y :=
  OrbifoldSpace.proj_move m (h.source_eq ▸ mem_univ y)

/-- The fibres have at most two points. -/
theorem eq_or_eq_move (hyz : proj y = proj z) : z = y ∨ z = move m y := by
  obtain ⟨a, ha, rfl⟩ := h.isUniformized.surjOn (mem_univ y) ⟨mem_univ z, hyz.symm⟩
  by_cases ham : a = m
  · exact .inr (by rw [ham])
  · exact .inl (h.move_eq ha ham y)

/-- The move is an involution. -/
theorem move_move [I.Boundaryless] (y : Cover I X) : move m (move m y) = y := by
  have hc : Continuous (move m : Cover I X → Cover I X) :=
    continuousOn_univ.1 (h.source_eq ▸ (move m).continuousOn)
  refine congrFun (Continuous.ext_on dense_regular (hc.comp hc) continuous_id fun y hy => ?_) y
  exact ((h.eq_or_eq_move (h.proj_move y)).resolve_left fun h1 => h.move_ne hy h1.symm).symm

theorem card_eq_two [I.Boundaryless] [Nonempty X] : s.card = 2 := by
  obtain ⟨y, hy⟩ := (dense_regular (I := I) (X := X)).nonempty_iff.2
    ⟨lift (Classical.arbitrary X)⟩
  have h1 := h.isUniformized.encard_eq (mem_univ y) hy
  have h2 : univ ∩ proj ⁻¹' {proj y} = ({y, move m y} : Set (Cover I X)) := by
    ext z
    rw [univ_inter, mem_preimage, mem_singleton_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hz => h.eq_or_eq_move hz.symm, ?_⟩
    rintro (rfl | rfl)
    exacts [rfl, h.proj_move y]
  rw [h2, encard_pair (h.move_ne hy).symm] at h1
  exact_mod_cast h1.symm

theorem isLocallyDouble [I.Boundaryless] : IsLocallyDouble I X := fun y => by
  refine ⟨univ, Filter.univ_mem, fun u _ => ?_⟩
  refine (encard_le_encard (t := {u, move m u}) fun z hz => ?_).trans
    ((encard_insert_le _ _).trans ?_)
  · exact h.eq_or_eq_move (mem_singleton_iff.1 hz.2).symm
  · rw [encard_singleton, one_add_one_eq_two]

end IsInvolution

end FurtherProofs.Orbifold.OrbifoldSpace
