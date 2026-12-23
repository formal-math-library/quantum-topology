/-
The folded edges of an ideal triangulation are the loops of its dual graph.
-/
import Canon.FareySet.SignedAdjacency
import Canon.Lemmas.FareySet.FlipUnique

/-!
# Folded edges and the dual graph

The dual graph of an ideal triangulation has the faces as vertices and joins the two faces along
each inner edge.  It has a loop at an edge exactly when that edge is the inner edge of a self-folded
triangle.

## Main statements

* `FurtherTheory.isFoldedEdge_iff_exists_smul_face`: an edge is folded exactly when the two faces
  along it are one face of the surface.
-/

open FareySet FareySet.IdealTriangulation

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}

/-- **Folded edges are the loops of the dual graph.**  Let `v₂v₄` be a lift of the edge `i`, with
the faces `v₂v₃v₄` and `v₄v₁v₂` on its two sides.  The edge is the inner edge of a self-folded
triangle exactly when a deck transformation carries one of these faces onto the other, so that they
lie over one face of the surface. -/
theorem isFoldedEdge_iff_exists_smul_face {v₁ v₂ v₃ v₄ : C} {i : ι}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i) :
    T.IsFoldedEdge i ↔ ∃ g : G, (fun x => g • x) '' {v₂, v₃, v₄} = ({v₄, v₁, v₂} : Set C) := by
  have := T.isFareyAction
  obtain ⟨f1, f2⟩ := hq.sbtw_faces
  obtain ⟨-, -, e12, e23, e34, e41, e24⟩ := id hq
  have hi' : T.label s(v₄, v₂) = some i := by rw [Sym2.eq_swap]; exact hi
  constructor
  · rintro ⟨⟨v, x, y⟩, h⟩
    have key : ∀ a b c : C, sbtw a b c → T.label s(a, b) = some i → T.IsEdge s(b, c) →
        T.IsEdge s(c, a) → ∃ g : G, (fun z => g • z) '' {v, x, y} = ({a, b, c} : Set C) := by
      intro a b c h1 h2 h3 h4
      obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ :=
        T.exists_smul_of_mem_cornerSet_self h h1 h2 h3 h4
      · exact ⟨g, by simp only [Set.image_insert_eq, Set.image_singleton, g1, g2, g3]⟩
      · refine ⟨g, ?_⟩
        simp only [Set.image_insert_eq, Set.image_singleton, g1, g2, g3]
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
    obtain ⟨g, hg⟩ := key v₄ v₂ v₃ f1.cyclic_right hi' e23 e34
    obtain ⟨k, hk⟩ := key v₂ v₄ v₁ f2.cyclic_right hi e41 e12
    refine ⟨k * g⁻¹, ?_⟩
    have e1 : ({v₂, v₃, v₄} : Set C) = (fun z => g • z) '' {v, x, y} := by
      rw [hg]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have e2 : ({v₄, v₁, v₂} : Set C) = (fun z => k • z) '' {v, x, y} := by
      rw [hk]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [e1, e2, Set.image_image]
    simp only [mul_smul, inv_smul_smul]
  · rintro ⟨g, hg⟩
    by_contra hf
    have hn : ∀ v x y : C, (v, x, y) ∉ T.cornerSet i i := fun v x y h => hf ⟨_, h⟩
    refine (hq.isQuadrilateral hi (fun h => hn v₂ v₄ v₁ ?_) fun h => hn v₄ v₁ v₂ ?_).2 g hg
    · exact ⟨f2.cyclic_right, hi, by rw [Sym2.eq_swap]; exact h, e41⟩
    · exact ⟨f2, h, hi', e12⟩

end FurtherTheory
