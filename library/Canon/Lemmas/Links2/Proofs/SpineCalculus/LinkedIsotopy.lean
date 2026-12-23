import Canon.Lemmas.SpineCalculus.Moves.LinkedIsotopy
import Canon.Published2.TriangulationIso

/-!
# Homeomorphisms that carry one linked triangulation to another

In the proofs about spines a homeomorphism carries a triangulation with a link in its 1-skeleton to
another one if it maps tetrahedra affinely onto tetrahedra and edges of the link onto edges of the
link.  These homeomorphisms are the official isomorphisms of triangulations with distinguished
edges.

## Main results

* `Published2.Links.SpineCalculus.nonempty_carrying_iff`: the two notions agree.
-/

open SpineCalculus SpineCalculus.LinkedTriangulation TuraevViro

namespace Published2.Links.SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- A homeomorphism of the space carries the linked triangulation `X` to the linked triangulation
`Y` in the sense of the proofs exactly when it is an official combinatorial isomorphism of the two
triangulations that takes the edges of the one link to those of the other. -/
theorem nonempty_carrying_iff (f : M ≃ₜ M) (X Y : LinkedTriangulation M) :
    Nonempty (Carrying f X Y) ↔
      IsTriangulationIso f X.tri X.linkEdges Y.tri Y.linkEdges := by
  constructor
  · rintro ⟨C⟩
    refine ⟨C.tet, C.vertex, fun t a => iff_of_false (Y.quasiRegular.1 _ _) (X.quasiRegular.1 _ _),
      fun t p p' hp => ?_, fun t s s' hs => ?_⟩
    · refine (C.map_eq t ⟨p.1, p.2.1⟩).trans (congrArg _ (Subtype.ext (funext fun c => ?_)))
      obtain ⟨a, rfl⟩ := (C.vertex t).surjective c
      exact (renamePoint_apply_apply (C.vertex t) ⟨p.1, p.2.1⟩ a).trans (hp a).symm
    · obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 s.2
      have := C.link_iff t a b hab
      rw [edgeOf_eq hab, edgeOf_eq ((C.vertex t).injective.ne hab)] at this
      obtain rfl : s = ⟨{a, b}, Finset.card_pair hab⟩ := Subtype.ext h
      obtain rfl : s' = ⟨_, Finset.card_pair ((C.vertex t).injective.ne hab)⟩ :=
        Subtype.ext (hs.trans (by simp [Finset.image_insert]))
      exact this
  · rintro ⟨e, π, -, hmap, hlink⟩
    refine ⟨⟨e, π, fun t x => hmap t _ _ (renamePoint_apply_apply (π t) x), fun t a b hab => ?_⟩⟩
    rw [edgeOf_eq hab, edgeOf_eq ((π t).injective.ne hab)]
    exact hlink t _ _ (by simp [Finset.image_insert])

end Published2.Links.SpineCalculus
