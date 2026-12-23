import Canon.Lemmas.FurtherTheory.MarkedWeb.Homology
import Canon.Lemmas.FurtherTheory.MarkedWeb.MOYGraphHomology

/-!
# The homology of a marked web is that of its MOY graph

The cycles of a closed web modulo the boundaries, in the parts of a parity and a degree, are the
homology `H(Γ)` of the MOY graph, formed with the telescoping quotients as first entries.

## Main results

* `FurtherTheory.IsWebOfGraph.nonempty_homology_equiv`: the isomorphism.
-/

open FoamCat MOYGraph.gradedHomology

namespace FurtherTheory

/-- A map onto a module that kills the members of a submodule describes the classes modulo it. -/
theorem nonempty_map_mkQ_equiv {R V G : Type*} [Ring R] [AddCommGroup V] [AddCommGroup G]
    [Module R V] [Module R G] {C B : Submodule R V} {q : ↥C →ₗ[R] G}
    (hq : Function.Surjective q) (h : ∀ x, q x = 0 ↔ x.1 ∈ B) :
    Nonempty (↥(C.map B.mkQ) ≃ₗ[R] G) := by
  have hk : LinearMap.ker (B.mkQ.domRestrict C) = LinearMap.ker q := by
    ext x
    simpa using (h x).symm
  exact ⟨(LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict C B.mkQ).symm).trans
    ((B.mkQ.domRestrict C).quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans
      (q.quotKerEquivOfSurjective hq)))⟩

namespace IsWebOfGraph

variable {B : Type} {col : B → ℕ} {W : FoamCat.MarkedWeb B col} {n : ℕ} {Γ : MOYGraph n}
  {φ : W.Inner ≃ Γ.E} {ν : Fin W.numVertices ≃ Γ.V} [IsEmpty B] [IsEmpty Γ.O]

/-- **The homology of a closed web is the homology `H(Γ)` of its MOY graph**, in degrees that differ
by the shift of the web. -/
theorem nonempty_homology_equiv (h : IsWebOfGraph W Γ φ ν) (k : Type) [CommRing k] (ε : ZMod 2)
    (j : ℤ) : Nonempty ((W.piece k n).homology ε (j + W.shift) ≃ₗ[k]
      Γ.gradedHomology k ⟨telescopingChoice Γ k, h.isChoice_telescopingChoice k⟩ ε j) := by
  obtain ⟨q, hq, hker⟩ := h.exists_surjective_gradedHomology k ε j
  have hc : W.cycles k n =
      LinearMap.ker ((W.differential k n (A := MvPolynomial W.Var k)).restrictScalars k) := by
    rw [FoamCat.MarkedWeb.cycles, MarkedWeb.boundaryMultiples_eq_bot, Submodule.comap_bot]
  have hb : ∀ x, x ∈ W.boundaries k n ↔ ∃ y, W.differential k n y = x := fun x => by
    rw [FoamCat.MarkedWeb.boundaries, MarkedWeb.boundaryMultiples_eq_bot, sup_bot_eq]
    rfl
  have E := nonempty_map_mkQ_equiv (B := W.boundaries k n) hq fun x => (hker x).trans (hb x).symm
  rwa [← hc] at E

end IsWebOfGraph

end FurtherTheory
