/-
The coefficients of the map of a triangle step as a product in its triple diagram.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.CornerMaps
import Canon.Lemmas.FurtherTheory.Naturality.DiagramImage
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.CarriedRecord
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.Relabelled

/-!
# The maps of triangle steps in their triple diagrams

The map of a change of the upper or lower circles counts triangles on the surface of the first
diagram and reads their last corner on the second.  So it is the product with the chain in the other
corner in the triple diagram of the step, followed by the relabelling of the generators of the
output pair.

## Main results

* `FurtherProofs.FloerNaturality.exists_relabel_upperStep`,
  `FurtherProofs.FloerNaturality.exists_relabel_lowerStep`: the maps as products.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (rightProduct leftProduct)
open FloerTheory.TriangleEdges
open FloerAnalysis.FlavourLevels (restrictCoeff)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- A map with relabelled coefficients is followed by the relabelling. -/
theorem levelMap_eq_relabel_comp {R G H H' : Type*} [CommRing R] (e : H ≃ H') {L : Set ℤ}
    {c : G → H → ℤ → R} {c' : G → H' → ℤ → R} (h : ∀ x y n, c' x y n = c x (e.symm y) n) :
    levelMap c' L = relabel R L e ∘ₗ levelMap c L := by
  have := levelMap_comp_lmapDomain (Equiv.refl G) e (c := c) (c' := c') (fun x y n => by
    rw [h, e.symm_apply_apply, Equiv.refl_apply]) L
  rwa [Equiv.coe_refl, Prod.map_id, Finsupp.lmapDomain_id, LinearMap.comp_id] at this

/-- A sum over the points that correspond to one point is a single term. -/
theorem finsum_carries_eq {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n n' : ℕ}
    {k : S ≃ₜ S'} {T : Set (SymmetricProductSpace S n)} {v : T}
    {y : SymmetricProductSpace S' n'} (hv : Carries k v.1 y) (F : T → ZMod 2) :
    open Classical in ∑ᶠ w : T, (if Carries k w.1 y then F w else 0) = F v := by
  classical
  refine (finsum_eq_single _ v fun w hw => if_neg fun h => hw ?_).trans (if_pos hv)
  exact Subtype.ext (h.symm.unique hv.symm)

/-- **The map of a change of the upper circles** is a product in the triple diagram. -/
theorem exists_relabel_upperStep (σ : UpperTriangleStep f s D J D' J')
    (hd : 0 < D.genus + 1 - 1) :
    ∃ e : (upperOutput hd σ).spinGenerators s ≃ D'.spinGenerators s,
      (∀ v, Carries σ.surfaceEquiv v.1.1 (e v).1.1) ∧
      ∀ K θ, levelMap (σ.coefficient K θ) f.levels = relabel (ZMod 2) f.levels e ∘ₗ
        levelMap (restrictCoeff (rightProduct (D := triple σ.toTripleData hd) (i := 0) (j := 1)
          (l := 2) 0 K θ) (D.spinGenerators s) ((upperOutput hd σ).spinGenerators s)) f.levels := by
  have ht := isTransport_upperOutput hd σ
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators
    (BasedDiffeomorphism.pushesForward_id s) ht.1 ht.2.1
  refine ⟨e, he, fun K θ => levelMap_eq_relabel_comp e fun x y n => ?_⟩
  refine finsum_carries_eq (v := (e.symm y).1) (k := σ.surfaceEquiv) ?_ _
  simpa using he (e.symm y)

/-- **The map of a change of the lower circles** is a product in the triple diagram. -/
theorem exists_relabel_lowerStep (σ : LowerTriangleStep f s D J D' J')
    (hd : 0 < D.genus + 1 - 1) :
    ∃ e : (lowerOutput hd σ).spinGenerators s ≃ D'.spinGenerators s,
      (∀ v, Carries σ.surfaceEquiv v.1.1 (e v).1.1) ∧
      ∀ K θ, levelMap (σ.coefficient K θ) f.levels = relabel (ZMod 2) f.levels e ∘ₗ
        levelMap (restrictCoeff (leftProduct (D := triple σ.toTripleData hd) (i := 2) (j := 0)
          (l := 1) 0 K θ) (D.spinGenerators s) ((lowerOutput hd σ).spinGenerators s)) f.levels := by
  have ht := isTransport_lowerOutput hd σ
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators
    (BasedDiffeomorphism.pushesForward_id s) ht.1 ht.2.1
  refine ⟨e, he, fun K θ => levelMap_eq_relabel_comp e fun x y n => ?_⟩
  refine finsum_carries_eq (v := (e.symm y).1) (k := σ.surfaceEquiv) ?_ _
  simpa using he (e.symm y)

end FurtherProofs.FloerNaturality
