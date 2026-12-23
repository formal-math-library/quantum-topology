/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Knot.Movie.Circle
import Canon.Bridge.Proofs.Knot.Movie.StillDirection
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.AgreeingLinks

/-!
# Links joined by a cobordism at rest

Where a link cobordism between two frames is at rest, over the outside of a closed region of the
plane, the two links are the same oriented curves.

## Main results

* `FurtherTheorems.TangleCobordism.linksAgreeOff_of_rest`
-/

open Set Filter Diagram
open scoped Topology

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {U : Set (EuclideanSpace ℝ (Fin 2))}

/-- If a cobordism between two frames is the product of the first link with the interval over the
outside of a closed region, the two links agree there. -/
theorem linksAgreeOff_of_rest (hU : IsClosed U) (hE : ∀ t ∈ Icc (0 : ℝ) 1,
    ∀ x ∉ Knot.vertCylinder U, (x, t) ∈ E.carrier ↔ x ∈ F.link.carrier) :
    LinksAgreeOff F G U := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hπ : (2 : ℝ) * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hG : ∀ x, x ∈ G.link.carrier ↔ (x, (1 : ℝ)) ∈ E.carrier := fun x => by
    rw [← Knot.mem_image_one_iff E, G.link.image_toPeriodOne]
  constructor
  · intro i s hs
    rw [F.isProjectionOf.1] at hs
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 ((hG _).2 ((hE 1 h1 _ hs).2 (mem_iUnion.2 ⟨i, s, rfl⟩)))
    refine ⟨j, t, ht, ?_⟩
    have hc : ∀ {n : ℕ} (L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace ℝ (Fin 3)) n) (k : Fin n) (u : ℝ), L k (2 * Real.pi * (u / (2 * Real.pi))) =
          L k u ∧ deriv (fun v => L k (2 * Real.pi * v)) (u / (2 * Real.pi)) =
            (2 * Real.pi) • deriv (L k) u := fun L k u => by
      rw [deriv_comp_mul_left, mul_div_cancel₀ _ hπ]
      exact ⟨rfl, rfl⟩
    have h2 : SameRay ℝ (deriv (fun v => F.link i (2 * Real.pi * v)) (s / (2 * Real.pi)))
        (deriv (fun v => G.link j (2 * Real.pi * v)) (t / (2 * Real.pi))) := by
      refine E.toSlab.sameRay_deriv_of_still (i := i) (j := j)
        ((hc _ _ _).1.trans (ht.trans (hc _ _ _).1.symm)) ?_
      have hV : IsClosed (Knot.vertCylinder U) := hU.preimage vertProjL.continuous
      have h3 : F.link i (2 * Real.pi * (s / (2 * Real.pi))) ∈ (Knot.vertCylinder U)ᶜ := by
        rwa [(hc _ _ _).1]
      filter_upwards [hV.isOpen_compl.mem_nhds h3] with y hy u hu
      rw [Knot.mem_toSlab_iff E hu, F.link.image_toPeriodOne]
      exact hE u hu y hy
    rw [(hc _ _ _).2, (hc _ _ _).2] at h2
    have h3 := (h2.pos_smul_left (inv_pos.2 Real.two_pi_pos)).pos_smul_right
      (inv_pos.2 Real.two_pi_pos)
    rwa [inv_smul_smul₀ hπ, inv_smul_smul₀ hπ] at h3
  · intro j t ht
    rw [G.isProjectionOf.1] at ht
    exact mem_iUnion.1 ((hE 1 h1 _ ht).1 ((hG _).1 (mem_iUnion.2 ⟨j, t, rfl⟩)))

end FurtherTheorems.TangleCobordism
