/-
Classes of labelled states modulo boundaries.
-/
import Canon.Bridge.Proofs.LevineZemke.PointOperator

/-!
# Classes of labelled states

The chains of labelled states modulo the boundaries hold the homology of all bidegrees, as the
classes of cycles, and chain maps act on them.

## Main definitions

* `Canon.LinkHomology.StateClasses`: the chains modulo the boundaries.
* `Canon.LinkHomology.cycleClasses`: the classes of the cycles of one bidegree.
* `Canon.LinkHomology.stateClassMap`: the map of classes of a chain map.
-/

noncomputable section

namespace Canon.LinkHomology

variable {k : Type*} [CommRing k] {D D' D'' : LinkDiagram}

variable (k D) in
/-- The labelled states modulo the boundaries. -/
abbrev StateClasses : Type _ := Chains k D ⧸ LinearMap.range (khovanovDifferential k D)

variable (k D) in
/-- The classes of the cycles of one bidegree: the homology there. -/
def cycleClasses (i j : ℤ) : Submodule k (StateClasses k D) :=
  (khovanovCycles k D i j).map (Submodule.mkQ _)

/-- The map of classes of a chain map. -/
def stateClassMap (G : Chains k D →ₗ[k] Chains k D')
    (hG : khovanovDifferential k D' ∘ₗ G = G ∘ₗ khovanovDifferential k D) :
    StateClasses k D →ₗ[k] StateClasses k D' :=
  Submodule.mapQ _ _ G <| by
    rintro _ ⟨v, rfl⟩
    exact ⟨G v, LinearMap.congr_fun hG v⟩

@[simp]
theorem stateClassMap_mk {G : Chains k D →ₗ[k] Chains k D'}
    (hG : khovanovDifferential k D' ∘ₗ G = G ∘ₗ khovanovDifferential k D) (v : Chains k D) :
    stateClassMap G hG (Submodule.Quotient.mk v) = Submodule.Quotient.mk (G v) :=
  rfl

/-- Chain maps that agree on homology have the same map of classes of cycles. -/
theorem EqOnHomology.stateClassMap_eq {G G' : Chains k D →ₗ[k] Chains k D'}
    (h : EqOnHomology k G G') (hG : khovanovDifferential k D' ∘ₗ G = G ∘ₗ khovanovDifferential k D)
    (hG' : khovanovDifferential k D' ∘ₗ G' = G' ∘ₗ khovanovDifferential k D) {i j : ℤ}
    {x : StateClasses k D} (hx : x ∈ cycleClasses k D i j) :
    stateClassMap G hG x = stateClassMap G' hG' x := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact (Submodule.Quotient.eq _).2 (h z hz.2)

end Canon.LinkHomology

end
