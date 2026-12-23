/-
Numbered gluings of tetrahedra and the glued spaces of triangulations.
-/
import Canon.Lemmas.FurtherTheory.MarkedGluing.Basic
import Canon.TuraevViro.GluedTetrahedra

/-!
# Numbered gluings and glued spaces

When the tetrahedra of a triangulation without ideal vertices are numbered and a numbered gluing
has the same neighbours across all sides, the two glued spaces are homeomorphic.

## Main definitions

* `FurtherTheory.MarkedGluing.IsModel`: the numbered gluing has the gluings of a triangulation.
* `FurtherTheory.MarkedGluing.IsModel.homeomorph`: the homeomorphism of the glued spaces.
-/

noncomputable section

open TuraevViro

namespace FurtherTheory.MarkedGluing

variable {n : ℕ} {Tet Face : Type}

/-- The numbered gluing `G` has the gluings of the faces with the sides `side` and the maps `perm`,
the tetrahedra being numbered by `ν`. -/
def IsModel (G : MarkedGluing n) (side : Face × Bool ≃ Tet × Fin 4)
    (perm : Face → Equiv.Perm (Fin 4)) (ν : Tet ≃ Fin n) : Prop :=
  ∀ (f : Face) (s : Bool),
    G.next (ν (side (f, s)).1) (side (f, s)).2 = ν (side (f, !s)).1 ∧
      ∀ c, G.perm (ν (side (f, s)).1) (side (f, s)).2 c = bif s then (perm f).symm c else perm f c

/-- The points of the tetrahedra, numbered or not. -/
def pointsHomeomorph (ν : Tet ≃ Fin n) :
    (Σ _ : Tet, truncatedTetrahedron fun _ => False) ≃ₜ Fin n × stdSimplex ℝ (Fin 4) where
  toFun p := (ν p.1, ⟨p.2.1, p.2.2.1⟩)
  invFun q := ⟨ν.symm q.1, ⟨q.2.1, q.2.2, fun _ => False.elim⟩⟩
  left_inv := by
    rintro ⟨t, x⟩
    exact Sigma.ext (ν.symm_apply_apply t) HEq.rfl
  right_inv := by
    rintro ⟨k, x⟩
    exact Prod.ext (ν.apply_symm_apply k) rfl
  continuous_toFun := by
    refine continuous_sigma fun t => ?_
    have h : Continuous fun x : (truncatedTetrahedron fun _ => False) =>
        (⟨x.1, x.2.1⟩ : stdSimplex ℝ (Fin 4)) := continuous_subtype_val.subtype_mk _
    exact (continuous_const (y := ν t)).prodMk h
  continuous_invFun := by
    refine continuous_prod_of_discrete_left.2 fun k => ?_
    have h : Continuous fun x : stdSimplex ℝ (Fin 4) =>
        (⟨x.1, x.2, fun _ => False.elim⟩ : (truncatedTetrahedron fun _ => False)) :=
      continuous_subtype_val.subtype_mk _
    exact (continuous_sigmaMk (i := ν.symm k)).comp h

namespace IsModel

variable {G : MarkedGluing n} {side : Face × Bool ≃ Tet × Fin 4}
  {perm : Face → Equiv.Perm (Fin 4)} {ν : Tet ≃ Fin n}

/-- Points that are glued in the triangulation are glued in the numbered gluing. -/
theorem glue (h : G.IsModel side perm ν) {p q : Σ _ : Tet, truncatedTetrahedron fun _ => False}
    (hpq : GlueStep side perm (fun _ _ => False) p q) :
    G.Glue (pointsHomeomorph ν p) (pointsHomeomorph ν q) := by
  obtain ⟨f, h1, h2, h3, h4⟩ := hpq
  obtain ⟨g1, g2⟩ := h f false
  refine ⟨(side (f, false)).2, h2, ?_, fun c => ?_⟩
  · show ν q.1 = G.next (ν p.1) _
    rw [h1, g1, h3]
    rfl
  · show (q.2 : Fin 4 → ℝ) (G.perm (ν p.1) _ c) = (p.2 : Fin 4 → ℝ) c
    rw [h1, g2, h4]
    simp

/-- Points that are glued in the numbered gluing are one point of the triangulation. -/
theorem mk_eq (h : G.IsModel side perm ν)
    (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
    {p q : Fin n × stdSimplex ℝ (Fin 4)} (hpq : G.Glue p q) :
    (Quot.mk _ ((pointsHomeomorph ν).symm p) : GluedSpace side perm fun _ _ => False) =
      Quot.mk _ ((pointsHomeomorph ν).symm q) := by
  obtain ⟨a, h0, h1, h2⟩ := hpq
  obtain ⟨⟨f, s⟩, hf⟩ := side.surjective (ν.symm p.1, a)
  obtain ⟨g1, g2⟩ := h f s
  have e1 : (side (f, s)).1 = ν.symm p.1 := congrArg Prod.fst hf
  have e2 : (side (f, s)).2 = a := congrArg Prod.snd hf
  rw [e1, e2, ν.apply_symm_apply] at g1 g2
  have hq : ν.symm q.1 = (side (f, !s)).1 := by rw [h1, g1, ν.symm_apply_apply]
  cases s
  · refine Quot.sound ⟨f, e1.symm, ?_, hq, ?_⟩
    · rw [e2]
      exact h0
    · funext c
      show q.2.1 c = p.2.1 ((perm f).symm c)
      rw [← h2, g2]
      simp
  · refine (Quot.sound ⟨f, hq, ?_, e1.symm, ?_⟩).symm
    · show q.2.1 (side (f, false)).2 = 0
      rw [← h0, ← h2, g2, ← e2, ← hperm]
      simp
    · funext c
      show p.2.1 c = q.2.1 ((perm f).symm c)
      rw [← h2, g2]
      simp

/-- **The glued spaces are homeomorphic**, points with the same coordinates corresponding. -/
def homeomorph (h : G.IsModel side perm ν)
    (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2) :
    GluedSpace side perm (fun _ _ => False) ≃ₜ G.Space where
  toFun := Quot.lift (fun p => Quot.mk _ (pointsHomeomorph ν p)) fun _ _ hpq =>
    Quot.sound (h.glue hpq)
  invFun := Quot.lift (fun p => Quot.mk _ ((pointsHomeomorph ν).symm p)) fun _ _ hpq =>
    h.mk_eq hperm hpq
  left_inv := by
    rintro ⟨p⟩
    exact congrArg (Quot.mk _) ((pointsHomeomorph ν).symm_apply_apply p)
  right_inv := by
    rintro ⟨p⟩
    exact congrArg (Quot.mk _) ((pointsHomeomorph ν).apply_symm_apply p)
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (pointsHomeomorph ν).continuous)
  continuous_invFun := continuous_quot_lift _
    (continuous_quot_mk.comp (pointsHomeomorph ν).symm.continuous)

/-- The homeomorphism on a point of a tetrahedron. -/
theorem homeomorph_mk (h : G.IsModel side perm ν)
    (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2) (t : Tet)
    (x : truncatedTetrahedron fun _ => False) :
    h.homeomorph hperm (Quot.mk _ ⟨t, x⟩) = Quot.mk _ (ν t, ⟨x.1, x.2.1⟩) := rfl

end IsModel

end FurtherTheory.MarkedGluing

end
