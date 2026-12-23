/-
Cocycles of triangulated surfaces with values in groups.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.ShortEdges
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Complex
import Canon.Published2.SimplicialCocycle

/-!
# Cocycles of triangulated surfaces with values in groups

The proofs give values in a group to all pairs of points, so that they multiply round every triangle
of a surface.  On the edges of the surface they are an official 1-cocycle of the complex that the
triangles generate; the other values play no part there.

## Main results

* `Published2.Links.TriangleSurface.isCocycle_iff`: the cocycles agree.
-/

open Finset

namespace Published2.Links.TriangleSurface

variable {α G : Type*} [DecidableEq α] [Group G]

/-- Values `φ` on the pairs of points are a cocycle of a finite set `T` of triangles in the sense of
`LowDimensionalTopology.Tower.IsCocycle` exactly when they are `1` on equal points, inverse on reversed pairs
and agree on the edges of the triangles with an official 1-cocycle of the complex that `T`
generates.  There is only one such 1-cocycle. -/
theorem isCocycle_iff (T : Finset (Finset α)) (φ : α → α → G) :
    LowDimensionalTopology.Tower.IsCocycle T φ ↔ (∀ x, φ x x = 1) ∧ (∀ x y, φ y x = (φ x y)⁻¹) ∧
      ∃! c : SimplicialCocycle (complex T).addSingletons G,
        ∀ x y, {x, y} ∈ complex T → φ x y = c x y := by
  classical
  have hpair : ∀ {s : Finset α} {x y : α}, s ∈ complex T → x ∈ s → y ∈ s → {x, y} ∈ complex T :=
    fun hs hx hy => ((complex T).isRelLowerSet_faces hs).2
      (insert_subset hx (singleton_subset_iff.2 hy)) (insert_nonempty _ _)
  constructor
  · intro h
    let g : α → α → G := fun x y => if {x, y} ∈ complex T then φ x y else 1
    have hg : ∀ {x y}, {x, y} ∈ complex T → g x y = φ x y := fun h => if_pos h
    have hself : ∀ x, g x x = 1 := fun x => by simp only [g, h.self, ite_self]
    refine ⟨h.self, h.inv, ⟨⟨⟨g, hself, fun x y => ?_, fun x y hxy => if_neg fun hxy' =>
      hxy (Or.inl hxy')⟩, fun x y z hxyz => ?_⟩, fun x y hxy => (hg hxy).symm, fun c hc => ?_⟩⟩
    · simp only [g, pair_comm y x, h.inv x y]
      split_ifs <;> simp
    · change g x y * g y z * g z x = 1
      rcases hxyz with hxyz | ⟨v, hv⟩
      · obtain ⟨-, t, ht, hsub⟩ := id hxyz
        rw [hg (hpair hxyz (by simp) (by simp)), hg (hpair hxyz (by simp) (by simp)),
          hg (hpair hxyz (by simp) (by simp)), h.mul t ht x (hsub (by simp)) y
            (hsub (by simp)) z (hsub (by simp)), h.inv x z, mul_inv_cancel]
      · have hx : x = v := mem_singleton.1 (hv ▸ by simp)
        have hy : y = v := mem_singleton.1 (hv ▸ by simp)
        have hz : z = v := mem_singleton.1 (hv ▸ by simp)
        simp [hx, hy, hz, hself]
    · refine SimplicialCocycle.ext (funext fun x => funext fun y => ?_)
      change c x y = g x y
      by_cases hxy : {x, y} ∈ complex T
      · exact (hc x y hxy).symm.trans (hg hxy).symm
      · refine Eq.trans ?_ (if_neg hxy).symm
        by_cases hne : x = y
        · rw [hne, c.map_self]
        · refine c.map_of_notMem x y fun hxy' => hxy (hxy'.resolve_right fun ⟨v, hv⟩ => ?_)
          have := card_pair hne
          rw [hv, card_singleton] at this
          omega
  · rintro ⟨h1, h2, c, hc, -⟩
    refine ⟨h1, h2, fun t ht x hx y hy z hz => ?_⟩
    have hT : t ∈ complex T := ⟨⟨x, hx⟩, t, ht, subset_rfl⟩
    have h3 : c x y * c y z * c z x = 1 := c.isFlat x y z
      (Or.inl (((complex T).isRelLowerSet_faces hT).2 (by simp [insert_subset_iff, hx, hy, hz])
        (insert_nonempty _ _)))
    rw [← hc x y (hpair hT hx hy), ← hc y z (hpair hT hy hz), ← hc z x (hpair hT hz hx)] at h3
    rw [h2 z x]
    exact eq_inv_of_mul_eq_one_left h3

end Published2.Links.TriangleSurface
