import Canon.Lemmas.Links2.Proofs.RibbonGraph.EndPoints
import Canon.Lemmas.Links2.Proofs.RibbonGraph.MarkedEnd

/-!
# Ribbon graphs that end at given points of the outgoing boundary

In the proofs the free ends of a ribbon graph in a bordism lie on the boundary, and the graph meets
the outgoing boundary exactly in the given points, each an end of an arc with the colour, the
direction and the framing of the point.  Officially this is a graph that ends at marked points,
whose signs are `+` where an arc starts.

## Main result

* `Published2.Links.RibbonGraph.hasGraphEnds_iff`
-/

open Canon Set
open scoped Manifold ContDiff

namespace Published2.Links.RibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y : Canon.ClosedOrientedManifold 2} (B : Canon.Bordism X Y)
  (G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier) (P : EndPoints κ Y)

/-- **Graphs with ends at given points** in the proofs are the ribbon graphs that end officially at
these points, marked with `+` where an arc starts and with `-` where one ends.  The free ends are
those not attached to a coupon; the rest of the graph consists of the closed strands and the
coupons. -/
theorem hasGraphEnds_iff :
    B.HasGraphEnds G P ↔ GraphEnds.EndsAtMarks (I := collarModel 2) B.outFace
      (boundary { P with starts := fun j ↦ !P.starts j })
      (fun i ↦ (G.edge i, G.edgeColour i, true))
      {x | ∃ e, G.endpoint (x.1, if x.2 then 1 else 0) = Sum.inr e}
      ((⋃ l, range fun t ↦ (G.loop l t).proj) ∪ ⋃ k, G.coupon k '' Icc (0 : ℝ × ℝ) 1) := by
  have hb (b : Fin 2) : (if decide (b = 1) then 1 else 0 : Fin 2) = b := by
    fin_cases b <;> rfl
  have hl (b : Fin 2) : RibbonGraphB.level (decide (b = 1)) = ((b : ℕ) : ℝ) := by
    fin_cases b <;> simp [RibbonGraphB.level]
  have hI (b : Fin 2) : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
    fin_cases b <;> simp
  have hB (e : Bool) : ∃ b : Fin 2, decide (b = 1) = e := ⟨if e then 1 else 0, by cases e <;> rfl⟩
  have key (j : Fin P.num) (i : Fin G.numEdges) (b : Fin 2) :
      GraphEnds.IsMarkedEnd (J := 𝓡 2) (I := collarModel 2) B.outFace
        (endPoint { P with starts := fun j ↦ !P.starts j } j) (G.edge i, G.edgeColour i, true)
        (decide (b = 1)) ↔ G.edgeColour i = P.colour j ∧
      (G.edge i ((b : ℕ) : ℝ)).proj = B.outFace (P.point j) ∧
      G.velocity (Sum.inr i) ((b : ℕ) : ℝ) ∉
        range (differential (𝓡 2) (collarModel 2) B.outFace (P.point j)) ∧
      (∃ a : ℝ, 0 < a ∧ (G.edge i ((b : ℕ) : ℝ)).2 =
        a • differential (𝓡 2) (collarModel 2) B.outFace (P.point j) (P.vector j)) ∧
      decide (b = 0) = P.starts j := by
    have h := isMarkedEnd_iff G B.outFace ⟨P.point j, P.vector j⟩ true (P.starts j) (P.colour j) i b
    have h1 : (if (true : Bool) then (1 : ℝ) else -1) •
      (⟨P.point j, P.vector j⟩ : TangentBundle (𝓡 2) Y.carrier).2 = P.vector j := one_smul ℝ _
    rw [Canon.IsMarkedEnd, h1] at h
    simp only [and_assoc, eq_comm (a := P.starts j)] at h
    rwa [endPoint, Bool.not_not]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨i, e⟩ ⟨f, hf⟩
      obtain ⟨b, rfl⟩ := hB e
      simp only [hb] at hf
      simpa only [hl] using h.free_mem_boundary i b f hf
    · rintro _ ⟨j, rfl⟩
      obtain ⟨i, b, e, he, hm⟩ := h.marked j
      exact ⟨(i, decide (b = 1)), ⟨e, by rwa [hb]⟩, (key j i b).2 hm⟩
    · rintro i s hs ⟨y, hy⟩
      obtain ⟨j, rfl⟩ := h.mem_image y (.inl (mem_iUnion.2 ⟨.inr i, s, hs, hy.symm⟩))
      obtain ⟨i', b, e, he, hm⟩ := h.marked j
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj
        (G.injOn_edge (x₁ := (i, s)) (x₂ := (i', ((b : ℕ) : ℝ))) hs (hI b)
          (hy.symm.trans hm.2.1.symm))
      exact ⟨decide (b = 1), (hl b).symm, ⟨e, by rwa [hb]⟩, _, ⟨j, rfl⟩, (key j i b).2 hm⟩
    · rw [Set.disjoint_left]
      rintro _ hx ⟨y, rfl⟩
      obtain ⟨j, rfl⟩ := h.mem_image y (hx.imp (fun hx ↦ by
        obtain ⟨l, t, ht⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨.inl l, t, mem_univ t, ht⟩) id)
      obtain ⟨i, b, e, he, -, hp, -⟩ := h.marked j
      rcases hx with hx | hx
      · obtain ⟨l, t, ht⟩ := mem_iUnion.1 hx
        exact G.loop_ne_edge l i t _ (hI b) (ht.trans hp.symm)
      · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
        exact G.end_notMem_coupon i b e he c (hp ▸ hc)
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i b e he ↦ ?_, fun y hy ↦ ?_, fun j ↦ ?_⟩
    · simpa only [hl] using h1 (i, decide (b = 1)) ⟨e, by rwa [hb]⟩
    · rcases hy with hy | hy
      · obtain ⟨l | i, t, ht, hx⟩ := mem_iUnion.1 hy
        · exact (Set.disjoint_left.1 h4 (.inl (mem_iUnion.2 ⟨l, t, hx⟩)) ⟨y, rfl⟩).elim
        · obtain ⟨e, rfl, -, _, ⟨j, rfl⟩, hm⟩ := h3 i t ht ⟨y, hx.symm⟩
          obtain ⟨b, rfl⟩ := hB e
          refine ⟨j, B.injective_outFace (((key j i b).1 hm).2.1.symm.trans ?_)⟩
          rwa [← hl]
      · exact (Set.disjoint_left.1 h4 (.inr hy) ⟨y, rfl⟩).elim
    · obtain ⟨⟨i, e⟩, ⟨f, hf⟩, hm⟩ := h2 _ ⟨j, rfl⟩
      obtain ⟨b, rfl⟩ := hB e
      simp only [hb] at hf
      exact ⟨i, b, f, hf, (key j i b).1 hm⟩

end Published2.Links.RibbonGraph
