/-
Bend morphisms exist where one more crossing of the torus is a chain map.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendReferences

/-!
# Bend morphisms from chain maps

Near a path over the stabilised diagram let the map `x ↦ x × {c}` be a chain map.  When the
identifications of the regular paths near it are the identity of the chains, the morphisms of the
different paths are one bend morphism.

## Main definitions

* `FurtherProofs.FloerNaturality.IsChainNear`: the map is a chain map.

## Main results

* `FurtherProofs.FloerNaturality.IsChainNear.exists_isBendNear`: the morphism.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {N : NeckPlace E} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k}
  {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀')
  (hQ' : IsSidedClass (E := N.model hc) m S' Q')
  (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀') {u : CircleVertex m f S Q a₀ b₀}
  (hu : u.IsGood N)

/-- Near the path `R` of the data `A` the map `x ↦ x × {c}` is a chain map. -/
def IsChainNear (A : AnalyticData (hu.place.model hc)) {X : MarkedSurface (N.model hc).Surface}
    (R : EndomorphismPath 𝓘(ℝ, Fin (N.model hc).d → ℂ)
      (SymmetricProductSpace X.Carrier (N.model hc).d)) : Prop :=
  ∃ O ∈ 𝓝 R, ∀ q : LowPath A 3 (hu.gens S') X, q.1 ∈ O →
    IsEquivariantChainMap u.complex.variableMap u.complex.differential
      (hu.bend hB ⟨A, q⟩).complex.variableMap (hu.bend hB ⟨A, q⟩).complex.differential
      (relabel (ZMod 2) f.levels (hu.equiv hB))

variable {hB hu} in
/-- **Bend morphisms exist** near a path where the map `x ↦ x × {c}` is a chain map. -/
theorem IsChainNear.exists_isBendNear {p : PositiveDatum (hu.place.generators hc u.gens)}
    (h : IsChainNear hB hu p.data p.path)
    (v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') :
    ∃ g, IsBendNear hB hQ' hR' hu p.data p.path v g := by
  obtain ⟨_, _, _, O₁, hO₁, O₂, hO₂, hid⟩ := hu.exists_isIdentityNear hB hQ' (p := p) .refl
  obtain ⟨O, hO, h⟩ := h
  obtain ⟨q, hq, hq'⟩ := exists_lowPath_mem (D := hu.place.model hc) (hu.gens S') p.isPath
    (Filter.inter_mem hO hO₁)
  exact ⟨_, O₂, hO₂, fun q' hq₂ => IsIdentityTransport.exists_eq_comp_vertexIso (hB := hB)
    (hid q q' hq' hq₂) ⟨h q hq, rfl⟩⟩

end FurtherProofs.FloerNaturality
