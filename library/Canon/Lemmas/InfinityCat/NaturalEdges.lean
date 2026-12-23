import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The edges of a natural equivalence

The components of a natural equivalence of diagrams in a quasicategory give edges whose classes
are natural isomorphisms in the homotopy category.

## Main results

* `InfinityCat.exists_natural_edges`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet
open SSet.Truncated.HomotopyCategory (homMk)

namespace InfinityCat

variable {I : Type (u + 1)} [SmallCategory I]

/-- **The components of a natural equivalence** of diagrams in a quasicategory are natural
isomorphisms in the homotopy category.  The vertices and edges of the first diagram may be given
in another form. -/
theorem exists_natural_edges {P : SSet.{u + 1}} [Quasicategory P] {F G : nerve I ⟶ P}
    (h : AreNaturallyEquivalent F G) {x : I → P _⦋0⦌}
    (hx : ∀ a, F.app (op ⦋0⦌) (nerveEquiv.symm a) = x a)
    (ε : ∀ {a b : I}, (a ⟶ b) → SSet.Edge (x a) (x b))
    (hε : ∀ {a b : I} (θ : a ⟶ b), (ε θ).edge = F.app (op ⦋1⦌) (nerve.edgeMk θ).edge) :
    ∃ f : ∀ a, SSet.Edge (x a) (G.app (op ⦋0⦌) (nerveEquiv.symm a)),
      (∀ a, IsIso (homMk (f a).toTruncated)) ∧ ∀ {a b : I} (θ : a ⟶ b),
        homMk (f a).toTruncated ≫ homMk ((nerve.edgeMk θ).map G).toTruncated =
          homMk (ε θ).toTruncated ≫ homMk (f b).toTruncated := by
  obtain rfl : (fun a => F.app (op ⦋0⦌) (nerveEquiv.symm a)) = x := funext hx
  obtain ⟨β⟩ := h.nonempty_iso_hoFunctor
  choose f hf using fun a : I => TwoCells.exists_homMk_eq (E := P)
    (x := F.app (op ⦋0⦌) (nerveEquiv.symm a)) (y := G.app (op ⦋0⦌) (nerveEquiv.symm a))
    (β.hom.app (hoObj (nerveEquiv.symm a)))
  refine ⟨f, fun a => hf a ▸ (β.app (hoObj (nerveEquiv.symm a))).isIso_hom, fun {a b} θ => ?_⟩
  rw [hf a, hf b, show ε θ = (nerve.edgeMk θ).map F from SSet.Edge.ext (hε θ)]
  exact (β.hom.naturality (homMk (nerve.edgeMk θ).toTruncated)).symm

end InfinityCat
