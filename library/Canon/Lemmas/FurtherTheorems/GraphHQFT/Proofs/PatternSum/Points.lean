/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Exists

/-!
# Where triangles of a region meet

A common point of two triangles has the same coordinates in both of them, up to a permutation.  So
vertices, middles of sides and barycentres are only met by vertices, middles of sides and
barycentres.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsRegular.exists_perm`: the coordinates of a common point.
-/

open Set HQFT FieldTheoryResults.DeltaSurface

universe v'

namespace FurtherTheorems.GraphHQFT

section Perm

variable {σ : Equiv.Perm (Fin 3)} {q q' : stdSimplex ℝ (Fin 3)} (h : ∀ l, q (σ l) = q' l)

include h

theorem eq_of_perm {p : stdSimplex ℝ (Fin 3)} (hp : ∀ l, p (σ l) = q' l) : q = p :=
  stdSimplex.ext (funext fun r => by
    obtain ⟨r, rfl⟩ := σ.surjective r
    exact (h r).trans (hp r).symm)

/-- A point with the coordinates of a vertex. -/
theorem eq_vertex_of_perm {l : Fin 3} (hq : q' = stdSimplex.vertex l) :
    q = stdSimplex.vertex (σ l) :=
  eq_of_perm h fun r => by simp [hq, Pi.single_apply]

/-- A point with the coordinates of the middle of a side. -/
theorem eq_sideMiddlePoint_of_perm {m : Fin 3} (hq : q' = sideMiddlePoint m) :
    q = sideMiddlePoint (σ m) :=
  eq_of_perm h fun r => by simp [hq]

/-- A point with the coordinates of the barycentre. -/
theorem eq_barycenter_of_perm (hq : q' = stdSimplex.barycenter) : q = stdSimplex.barycenter :=
  eq_of_perm h fun r => by rw [hq]; rfl

end Perm

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}

/-- **A common point of two triangles** has the same coordinates, up to a permutation. -/
theorem IsRegular.exists_perm (hP : P.IsRegular) {i i' : P.Index} {q q' : stdSimplex ℝ (Fin 3)}
    (h : P.face i q = P.face i' q') : ∃ σ : Equiv.Perm (Fin 3), ∀ l, q (σ l) = q' l := by
  obtain ⟨n, e, positive, mate, hc⟩ := hP.isClosedPattern
  have key : ∀ {z z' : Fin n × stdSimplex ℝ (Fin 3)}, Relation.EqvGen (EdgeStep mate) z z' →
      ∃ σ : Equiv.Perm (Fin 3), ∀ l, z.2 (σ l) = z'.2 l := fun {z z'} hz => by
    induction hz with
    | rel z z' hz =>
      obtain ⟨m, u, hu, rfl⟩ := hz
      refine ⟨(finSuccEquiv' (mate (z.1, m)).2).trans (finSuccEquiv' m).symm, fun l => ?_⟩
      rw [hu, Equiv.trans_apply]
      obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove (mate (z.1, m)).2 l
      · rw [finSuccEquiv'_at, finSuccEquiv'_symm_none]
        exact (stdSimplex.map_succAbove_apply_self _ _).trans
          (stdSimplex.map_succAbove_apply_self _ _).symm
      · rw [finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
        exact (stdSimplex.map_succAbove_apply _ _ _).trans
          (stdSimplex.map_succAbove_apply _ _ _).symm
    | refl z => exact ⟨.refl _, fun _ => rfl⟩
    | symm z z' _ ih =>
      obtain ⟨σ, h⟩ := ih
      exact ⟨σ.symm, fun l => by rw [← h, σ.apply_symm_apply]⟩
    | trans z z' z'' _ _ ih ih' =>
      obtain ⟨σ, h⟩ := ih
      obtain ⟨τ, h'⟩ := ih'
      exact ⟨τ.trans σ, fun l => (h _).trans (h' l)⟩
  exact key (hc.glued (e.symm i, q) (e.symm i', q') (Subtype.ext (by simp [rimFace, h])))

end Region

end FurtherTheorems.GraphHQFT
