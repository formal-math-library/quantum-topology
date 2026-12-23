/-
Gates do not depend on the names of the darts.
-/
import Canon.Bridge.Proofs.Sutured.Nice.LinePoke
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Algorithm

/-!
# Gates of renamed maps

## Main results

* `FurtherProofs.BorderedSlides.IsGate.map`, `FurtherProofs.BorderedSlides.HasMarkedSide.map`:
  gates and marked sides are kept by isomorphisms of maps with fixed lines.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

namespace FurtherProofs.BorderedSlides

variable {L L' : LineMap} (g : L.Iso L') {t : L.toMap.Dart}

/-- Free lines are kept by isomorphisms. -/
theorem IsFreeLine.map {c : Set L.toMap.Dart} (hc : IsFreeLine L c) :
    IsFreeLine L' (g.toEquiv '' c) where
  sA_mem {x} := by
    obtain ⟨x, rfl⟩ := g.toEquiv.surjective x
    rw [g.sA, g.toEquiv.injective.mem_set_image, g.toEquiv.injective.mem_set_image, hc.sA_mem]
  fA_mem {x} := by
    obtain ⟨x, rfl⟩ := g.toEquiv.surjective x
    rw [g.fA, g.toEquiv.injective.mem_set_image, g.toEquiv.injective.mem_set_image, hc.fA_mem]
  fB_mem {x} := by
    obtain ⟨x, rfl⟩ := g.toEquiv.surjective x
    rw [g.fB, g.toEquiv.injective.mem_set_image, g.toEquiv.injective.mem_set_image, hc.fB_mem]
  free := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact hc.free hx ((g.fixedB x).1 h)

/-- **Gates are kept by isomorphisms.** -/
theorem IsGate.map (hg : IsGate L t) : IsGate L' (g.toEquiv t) := by
  obtain ⟨c, hc, hu, ht⟩ := hg.exists_line
  exact
    { square := by rw [g.sA, g.sB, g.sB, g.sA, hg.square]
      tip := by rw [g.sB, g.fA, g.sB, g.sA, hg.tip]
      fB_ne := by
        rw [g.sB, g.fB, g.sA]
        exact fun h => hg.fB_ne (g.toEquiv.injective h)
      not_marked := (g.marked t).not.2 hg.not_marked
      not_marked_tip := by
        rw [g.sB, g.fA]
        exact (g.marked _).not.2 hg.not_marked_tip
      marked := by
        rw [g.fA]
        exact (g.marked _).2 hg.marked
      exists_line := ⟨_, hc.map g, g.sB t ▸ ⟨_, hu, rfl⟩,
        g.toEquiv.injective.mem_set_image.not.2 ht⟩ }

/-- **Marked sides are kept by isomorphisms.** -/
theorem HasMarkedSide.map {f : Bool} (h : HasMarkedSide f L t) :
    HasMarkedSide f L' (g.toEquiv t) := by
  obtain ⟨y, hy, hm⟩ := h
  have hfar : farEnd L'.toMap (g.toEquiv t) f = g.toEquiv (farEnd L.toMap t f) := by
    cases f
    · exact g.sB t
    · exact (congrArg L'.toMap.fA (g.sB t)).trans (g.fA _)
  refine ⟨g.toEquiv y, ?_, (g.marked y).2 hm⟩
  rw [hfar]
  refine Relation.ReflTransGen.lift g.toEquiv (fun u v h => ?_) _ _ hy
  rcases h with rfl | rfl
  exacts [.inl (g.sA u).symm, .inr (g.fB u).symm]

end FurtherProofs.BorderedSlides
