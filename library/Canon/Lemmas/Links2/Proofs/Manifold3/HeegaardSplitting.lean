import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting

/-!
# Heegaard splittings

The proofs ask of a Heegaard splitting of a space two closed pieces, homeomorphic to a disc with
holes times an interval, which cover the space and meet in the manifold boundary of each.  The
official notion, for Hausdorff spaces, asks for homeomorphisms onto a standard handlebody that
carry the points of the other piece to its boundary surface.  They agree for every genus and every
pair of subsets of a Hausdorff space, and a space with a splitting in the sense of the proofs is
Hausdorff.

## Main results

* `Published2.Links.Manifold3.isHeegaardSplitting_iff`: the two notions agree.
* `Published2.Links.Manifold3.isHeegaardSplitting_iff_exists`: the same without a hypothesis on the
  space.
-/

open Set

namespace Published2.Links.Manifold3

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {U V : Set M}

/-- In a Hausdorff space, two subsets form a Heegaard splitting of genus `g` in the sense of the
proofs exactly if they form an official one. -/
theorem isHeegaardSplitting_iff [T2Space M] :
    Canon.IsHeegaardSplitting g U V ↔ _root_.Manifold3.IsHeegaardSplitting g U V :=
  Bridge.isHeegaardSplitting_iff_other.symm

/-- A space covered by two closed Hausdorff subsets is Hausdorff. -/
theorem t2Space_of_isClosed_union [T2Space U] [T2Space V] (hU : IsClosed U) (hV : IsClosed V)
    (h : U ∪ V = univ) : T2Space M := by
  have key : ∀ {A : Set M} [T2Space A], IsClosed A →
      IsClosed (Prod.map ((↑) : A → M) ((↑) : A → M) '' diagonal A) := fun hA =>
    (hA.isClosedEmbedding_subtypeVal.prodMap hA.isClosedEmbedding_subtypeVal).isClosedMap _
      isClosed_diagonal
  refine t2_iff_isClosed_diagonal.2 ?_
  convert (key hU).union (key hV) using 1
  ext ⟨x, y⟩
  constructor
  · intro e
    obtain rfl : x = y := e
    exact (h.symm ▸ mem_univ x : x ∈ U ∪ V).imp (fun hx => ⟨(⟨x, hx⟩, ⟨x, hx⟩), rfl, rfl⟩)
      fun hx => ⟨(⟨x, hx⟩, ⟨x, hx⟩), rfl, rfl⟩
  · rintro (⟨p, hp, e⟩ | ⟨p, hp, e⟩) <;>
      exact (congrArg Prod.fst e).symm.trans
        ((congrArg Subtype.val hp).trans (congrArg Prod.snd e))

/-- Two subsets of any space form a Heegaard splitting of genus `g` in the sense of the proofs
exactly if the space is Hausdorff and they form an official one. -/
theorem isHeegaardSplitting_iff_exists :
    Canon.IsHeegaardSplitting g U V ↔
      ∃ _ : T2Space M, _root_.Manifold3.IsHeegaardSplitting g U V := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => isHeegaardSplitting_iff.2 h⟩
  obtain ⟨e⟩ := h.isHandlebody_left
  obtain ⟨f⟩ := h.isHandlebody_right
  have := e.isEmbedding.t2Space
  have := f.isEmbedding.t2Space
  have := t2Space_of_isClosed_union h.isClosed_left h.isClosed_right h.union_eq_univ
  exact ⟨this, isHeegaardSplitting_iff.1 h⟩

end Published2.Links.Manifold3
