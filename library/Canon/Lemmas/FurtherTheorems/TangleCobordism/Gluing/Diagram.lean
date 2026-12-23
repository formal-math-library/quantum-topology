/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.ClaspLink
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Gluing.Link

/-!
# Plane diagrams made of pieces

A link made of pieces projects to a plane diagram when the pieces do so together: the projected
pieces have no cusps, no tangencies and no triple points.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsGenericWeave`: the pieces are in general position over the plane.
* `FurtherTheorems.TangleCobordism.glueDiagram`: the plane diagram of the link.

## Main result

* `FurtherTheorems.TangleCobordism.mem_crossings_glueDiagram`: its crossings.
-/

open Set
open scoped ContDiff Topology Manifold

namespace FurtherTheorems.TangleCobordism

open Diagram (vertProj planeDet SameParam PlaneDiagram)

/-- The pieces are in general position over the plane: the projected velocities vanish nowhere, and
over a point of the plane lie at most two points of the pieces, with transversal projections. -/
structure IsGenericWeave {J : Type*} (c : J → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  immersed : ∀ j, ∀ s ∈ Ico (0 : ℝ) 1, vertProj (deriv (c j) s) ≠ 0
  transversal : ∀ j j', ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1,
    vertProj (c j s) = vertProj (c j' s') → c j s ≠ c j' s' →
      planeDet (vertProj (deriv (c j) s)) (vertProj (deriv (c j') s')) ≠ 0
  no_triple : ∀ j j' j'', ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, ∀ s'' ∈ Ico (0 : ℝ) 1,
    vertProj (c j s) = vertProj (c j' s') → vertProj (c j' s') = vertProj (c j'' s'') →
      c j s = c j' s' ∨ c j' s' = c j'' s'' ∨ c j s = c j'' s''

variable {J : Type*} [Finite J] {σ : Equiv.Perm J} {c : J → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The velocity of the link at a point of a piece. -/
theorem deriv_glueLink_par_of_mem (h : IsWeave σ c) (j : J) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    deriv (glueLink h (cyc σ j)) (par σ j s) =
      (len σ (cyc σ j) / (2 * Real.pi) : ℝ) • deriv (c j) s := by
  have h1 : ⌊s⌋ = 0 := Int.floor_eq_iff.2 ⟨by exact_mod_cast hs.1, by simpa using hs.2⟩
  rw [deriv_glueLink_par, h.deriv_concat, h1, zpow_zero, Equiv.Perm.one_apply, Int.cast_zero,
    sub_zero]

/-- The link at a point of a piece. -/
theorem glueLink_par_of_mem (h : IsWeave σ c) (j : J) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    glueLink h (cyc σ j) (par σ j s) = c j s := by
  rw [glueLink_par, concat_of_mem_Ico σ c j hs]

/-- Every point of the link is a point of a piece. -/
theorem exists_piece (h : IsWeave σ c) (i : Fin (numCyc σ)) (θ : ℝ) :
    ∃ j, ∃ s ∈ Ico (0 : ℝ) 1, SameParam (cyc σ j) i (par σ j s) θ ∧ glueLink h i θ = c j s ∧
      ∃ r : ℝ, 0 < r ∧ deriv (glueLink h i) θ = r • deriv (c j) s := by
  obtain ⟨j, s, hs, h1, h2⟩ := exists_par_eq (V := EuclideanSpace ℝ (Fin 3)) σ i θ
  refine ⟨j, s, hs, h1, h2 c, len σ (cyc σ j) / (2 * Real.pi), ?_, ?_⟩
  · have := len_pos σ (cyc σ j)
    positivity
  · rw [← Diagram.deriv_link_eq_of_sameParam (glueLink h) h1, deriv_glueLink_par_of_mem h j hs]

theorem sameParam_of_glueLink_eq (h : IsWeave σ c) {i i' : Fin (numCyc σ)} {θ θ' : ℝ}
    (he : glueLink h i θ = glueLink h i' θ') : SameParam i i' θ θ' := (glueLink h).injective he

/-- The plane diagram of a link made of pieces in general position. -/
noncomputable def glueDiagram (h : IsWeave σ c) (hc : IsGenericWeave c) :
    PlaneDiagram (numCyc σ) :=
  PlaneDiagram.ofLink (glueLink h)
    (fun i t => by
      obtain ⟨j, s, hs, -, -, r, hr, h1⟩ := exists_piece h i t
      rw [h1, ← Diagram.vertProjL_apply, map_smul]
      exact smul_ne_zero hr.ne' (hc.immersed j s hs))
    (fun i i' t t' he hne => by
      obtain ⟨j, s, hs, h0, h1, r, hr, h2⟩ := exists_piece h i t
      obtain ⟨j', s', hs', h0', h1', r', hr', h2'⟩ := exists_piece h i' t'
      rw [h1, h1'] at he
      have h3 := hc.transversal j j' s hs s' hs' he fun e =>
        hne (sameParam_of_glueLink_eq h (h1.trans (e.trans h1'.symm)))
      refine Diagram.linearIndependent_of_planeDet_ne_zero ?_
      rw [h2, h2', ← Diagram.vertProjL_apply, ← Diagram.vertProjL_apply, map_smul, map_smul]
      refine ne_of_eq_of_ne ?_ (mul_ne_zero (mul_pos hr hr').ne' h3)
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul, Diagram.vertProjL_apply]
      ring)
    (fun i i' i'' t t' t'' he he' => by
      obtain ⟨j, s, hs, -, h1, -⟩ := exists_piece h i t
      obtain ⟨j', s', hs', -, h1', -⟩ := exists_piece h i' t'
      obtain ⟨j'', s'', hs'', -, h1'', -⟩ := exists_piece h i'' t''
      rw [h1, h1'] at he
      rw [h1', h1''] at he'
      rcases hc.no_triple j j' j'' s hs s' hs' s'' hs'' he he' with e | e | e
      · exact Or.inl (sameParam_of_glueLink_eq h (h1.trans (e.trans h1'.symm)))
      · exact Or.inr (Or.inl (sameParam_of_glueLink_eq h (h1'.trans (e.trans h1''.symm))))
      · exact Or.inr (Or.inr (sameParam_of_glueLink_eq h (h1.trans (e.trans h1''.symm)))))

/-- The diagram is the projection of the link. -/
theorem isProjectionOf_glueDiagram (h : IsWeave σ c) (hc : IsGenericWeave c) :
    (glueDiagram h hc).IsProjectionOf (glueLink h) :=
  PlaneDiagram.isProjectionOf_ofLink (glueLink h) _ _ _

/-- The curves of the diagram are the projections of the pieces. -/
theorem glueDiagram_par (h : IsWeave σ c) (hc : IsGenericWeave c) (j : J) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : glueDiagram h hc (cyc σ j) (par σ j s) = vertProj (c j s) := by
  rw [← glueLink_par_of_mem h j hs]
  rfl

/-- The velocity of the diagram at a point of a piece. -/
theorem deriv_glueDiagram_par (h : IsWeave σ c) (hc : IsGenericWeave c) (j : J) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : deriv (glueDiagram h hc (cyc σ j)) (par σ j s) =
      (len σ (cyc σ j) / (2 * Real.pi) : ℝ) • vertProj (deriv (c j) s) := by
  have h1 : deriv (fun t => vertProj (glueLink h (cyc σ j) t)) (par σ j s) = _ :=
    Diagram.deriv_vertProj_comp
      (((glueLink h).contDiff (cyc σ j)).differentiable (by simp) (par σ j s))
  rw [deriv_glueLink_par_of_mem h j hs, ← Diagram.vertProjL_apply, map_smul] at h1
  exact h1

/-- The crossings of the diagram are the points of the plane over which lie two points of the
pieces. -/
theorem mem_crossings_glueDiagram (h : IsWeave σ c) (hc : IsGenericWeave c)
    {x : EuclideanSpace ℝ (Fin 2)} : x ∈ (glueDiagram h hc).crossings ↔
      ∃ j, ∃ s ∈ Ico (0 : ℝ) 1, ∃ j', ∃ s' ∈ Ico (0 : ℝ) 1, vertProj (c j s) = x ∧
        vertProj (c j' s') = x ∧ c j s ≠ c j' s' := by
  constructor
  · rintro ⟨i, i', θ, θ', h1, h2, hne⟩
    obtain ⟨j, s, hs, -, e, -⟩ := exists_piece h i θ
    obtain ⟨j', s', hs', -, e', -⟩ := exists_piece h i' θ'
    refine ⟨j, s, hs, j', s', hs', ?_, ?_, fun h3 =>
      hne (sameParam_of_glueLink_eq h (e.trans (h3.trans e'.symm)))⟩
    · rw [← e]
      exact h1
    · rw [← e']
      exact h2
  · rintro ⟨j, s, hs, j', s', hs', h1, h2, hne⟩
    refine ⟨cyc σ j, cyc σ j', par σ j s, par σ j' s', (glueDiagram_par h hc j hs).trans h1,
      (glueDiagram_par h hc j' hs').trans h2, fun h3 => hne ?_⟩
    rw [← glueLink_par_of_mem h j hs, ← glueLink_par_of_mem h j' hs',
      PlaneDiagram.link_apply_eq_of_sameParam (glueLink h) h3]

end FurtherTheorems.TangleCobordism
