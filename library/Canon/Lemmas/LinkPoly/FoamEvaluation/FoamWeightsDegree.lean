/-
The degree of a coloured foam between webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsSquare
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackDegree

/-!
# The degree of a coloured foam between webs

In a closed stack every edge and every vertex of the lower foam sees the pigments that it sees in
that foam alone, and has the same weight.  So the degree of a coloured foam between webs is minus
the sum of the Euler characteristics of its bichrome surfaces, when its ends can be filled.

* `GlFoam.FoamBetween.sum_eulerChar_bichrome_lower`: the lower half of a closed stack.
* `GlFoam.FoamBetween.sum_eulerChar_bichrome_of_fillable`: a foam between fillable colourings.
-/

namespace GlFoam

open Triangulation

namespace FoamBetween

variable {Γ Γ' : PlaneWeb} {N : ℕ}

/-- In the lower half of a closed stack the Euler characteristics of the bichrome surfaces add up
to minus the degree. -/
theorem sum_eulerChar_bichrome_lower (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) (c : Colouring N (F.stack G).toFoam) :
    ∑ p ∈ pigmentPairs N, eulerChar F.vertex ((F.lowerColouring G c).bichrome p.1 p.2) =
      -F.toFoam.degree N := by
  classical
  have hcl := isClosed_stack F G
  have hpig : ∀ u, c.pigments (Fin.castAdd G.numTriangles u) =
      (F.lowerColouring G c).pigments u := fun u => pigments_castAdd F G c u
  have hmid : ∀ e, c.pigments (Fin.natAdd F.numTriangles (G.bottomSide e).1) =
      (F.lowerColouring G c).pigments (F.topSide e).1 := fun e =>
    (congrFun (F.topPigments_lowerColouring G c) e).symm
  have hsep : ∀ (A : Finset (Fin F.numTriangles)) (B : Finset (Fin (F.stack G).numTriangles)),
      (∀ u ∈ A, Fin.castAdd G.numTriangles u ∈ B) →
      (∀ t ∈ B, ∃ u ∈ A, c.pigments t = (F.lowerColouring G c).pigments u) →
      (F.lowerColouring G c).separatedPairs A = c.separatedPairs B := by
    intro A B h₁ h₂
    ext p
    simp only [Colouring.separatedPairs, Finset.mem_filter, and_congr_right_iff]
    refine fun _ => ⟨fun ⟨u, hu, h⟩ => ⟨_, h₁ u hu, by rwa [hpig]⟩, fun ⟨t, ht, h⟩ => ?_⟩
    obtain ⟨u, hu, e⟩ := h₂ t ht
    exact ⟨u, hu, e ▸ h⟩
  refine (F.lowerColouring G c).sum_eulerChar_bichrome_of_weights (fun r => ?_) (fun v hv => ?_)
  · rw [← F.edgeWeight_lowerSide G N r, ← c.card_separatedPairs_edge hcl (F.lowerSide G r)]
    congr 2
    refine hsep _ _ (fun u hu => ?_) fun t ht => ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      refine Finset.mem_image.2 ⟨F.lowerSide G x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      show edge (F.stackVertex G) (F.lowerSide G x) = edge (F.stackVertex G) (F.lowerSide G r)
      rw [edge_lowerSide, edge_lowerSide, (Finset.mem_filter.1 hx).2]
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
      have hy' : edge (F.stackVertex G) y = edge (F.stackVertex G) (F.lowerSide G r) :=
        (Finset.mem_filter.1 hy).2
      rcases F.stackSide_cases G y with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · refine ⟨x.1, Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩,
          hpig x.1⟩
        rw [edge_lowerSide, edge_lowerSide] at hy'
        exact Sym2.map.injective lowerHalf_injective hy'
      · obtain ⟨e, rfl, rfl⟩ := (F.edge_lowerSide_eq_upperSide_iff G r x).1 hy'.symm
        exact ⟨_, Finset.mem_image.2 ⟨F.topSide e, Finset.mem_filter.2
          ⟨Finset.mem_univ _, rfl⟩, rfl⟩, hmid e⟩
  · have hv' : lowerHalf v ∈ points (F.stack G).vertex := by
      obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_image.2 ⟨(Fin.castAdd G.numTriangles t, k), Finset.mem_univ _,
        (F.isTransport_lower G).vertex_eq t k⟩
    have hw : (F.stack G).toFoam.vertexWeight N (lowerHalf v) = F.toFoam.vertexWeight N v := by
      rcases (F.mem_slab v hv).2.lt_or_eq with h | h
      · exact Foam.vertexWeight_map (F.isTransport_lower G) (F.stack_thickness_castAdd G)
          (F.isBinding_lowerSide G) N (F.isFull_lower G (F.mem_slab v hv).1 h)
      · obtain ⟨⟨t, k⟩, -, hk⟩ := Finset.mem_image.1 hv
        dsimp only at hk
        subst hk
        have : Fintype (Γ.SegmentsAt (F.vertex t k).1) := Fintype.ofFinite _
        rw [show F.vertex t k = ((F.vertex t k).1, 1) from Prod.ext rfl h]
        exact (F.vertexWeight_middle G N _ (F.nonempty_segmentsAt h)).1
    rw [← hw, ← c.card_separatedPairs_vertex hcl hv']
    congr 2
    refine hsep _ _ (fun u hu => ?_) fun t ht => ?_
    · obtain ⟨k, rfl⟩ := Foam.mem_starTriangles.1 hu
      exact Foam.mem_starTriangles.2 ⟨k, (F.isTransport_lower G).vertex_eq u k⟩
    · obtain ⟨k, hk⟩ := Foam.mem_starTriangles.1 ht
      rcases F.stackSide_cases G (t, k) with ⟨x, hx⟩ | ⟨x, hx⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
        rw [show (F.stack G).vertex _ _ = lowerHalf (F.vertex x.1 x.2) from
          (F.isTransport_lower G).vertex_eq x.1 x.2] at hk
        exact ⟨x.1, Foam.mem_starTriangles.2 ⟨x.2, lowerHalf_injective hk⟩, hpig x.1⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
        rw [show (F.stack G).vertex _ _ = upperHalf (G.vertex x.1 x.2) from
          (F.isTransport_upper G).vertex_eq x.1 x.2] at hk
        obtain ⟨h₁, h₀, hp⟩ := heights_of_lowerHalf_eq (F.mem_slab v hv) (G.height_mem x.1 x.2)
          hk.symm
        obtain ⟨e, he, hf⟩ := G.exists_segment_of_bottom x.1 x.2 h₀
        refine ⟨(F.topSide e).1, ?_, ?_⟩
        · obtain ⟨t₀, t₁, -⟩ := F.topSide_spec e
          rcases he with he | he
          · exact Foam.mem_starTriangles.2 ⟨(F.topSide e).2, t₀.trans (Prod.ext
              (he.trans hp.symm) h₁.symm)⟩
          · exact Foam.mem_starTriangles.2 ⟨(F.topSide e).2 + 1, t₁.trans (Prod.ext
              (he.trans hp.symm) h₁.symm)⟩
        · exact (congrArg (F.upperColouring G c).1 hf).trans (hmid e)

/-- **The degree of a coloured foam.**  Between fillable colourings the Euler characteristics of
the bichrome surfaces of a foam add up to minus its degree. -/
theorem sum_eulerChar_bichrome_of_fillable (W : FoamBetween Γ Γ') (cW : Colouring N W.toFoam)
    (hb : IsFillable (W.bottomPigments cW)) (ht : IsFillable (W.topPigments cW)) :
    ∑ p ∈ pigmentPairs N, eulerChar W.vertex (cW.bichrome p.1 p.2) = -W.toFoam.degree N := by
  classical
  obtain ⟨F, G₀, c₀, e₀⟩ := id hb
  obtain ⟨hx, hy⟩ := restrict_glueColouring F W (F.lowerColouring G₀ c₀) cW e₀
  obtain ⟨F₁, G, c₁, e₁⟩ := id ht
  have e : (F.stack W).topPigments (F.glueColouring W _ cW e₀) =
      G.bottomPigments (F₁.upperColouring G c₁) := by
    rw [topPigments_stack, hy, ← e₁, topPigments_lowerColouring]
  have k := sum_eulerChar_bichrome_lower (F.stack W) G ((F.stack W).glueColouring G _ _ e)
  rw [(restrict_glueColouring (F.stack W) G _ _ e).1, stack_degree] at k
  have k₀ := sum_eulerChar_bichrome_lower F G₀ c₀
  have hadd : ∀ p : Fin N × Fin N,
      eulerChar (F.stack W).vertex ((F.glueColouring W _ cW e₀).bichrome p.1 p.2) =
        eulerChar F.vertex ((F.lowerColouring G₀ c₀).bichrome p.1 p.2) +
          eulerChar W.vertex (cW.bichrome p.1 p.2) := fun p => by
    rw [F.eulerChar_bichrome_stack W, hx, hy,
      PlaneWeb.eulerOf_bichrome (F.isColouring_topPigments _), sub_zero]
  rw [Finset.sum_congr rfl fun p _ => hadd p, Finset.sum_add_distrib, k₀] at k
  linarith

end FoamBetween

end GlFoam
