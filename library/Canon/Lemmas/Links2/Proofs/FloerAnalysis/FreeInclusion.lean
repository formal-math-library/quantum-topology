/-
The free-stabilisation map of the proofs and the official one.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeStabilisationAlgebra
import Canon.Lemmas.Links2.FreeStabilisation.SmallPair
import Canon.Published2.FreeStabilisation.PlusMap
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The free-stabilisation map of the proofs

The proofs describe the generators of a freely stabilised diagram as the `x ⊗ θ⁺` and the `x ⊗ θ⁻`
by a bijection, and they give the new basepoint the last number.  Up to the numbers of the
basepoints their map is the official free-stabilisation map, for every free pair of circles and in
particular for the small pairs which the proofs add to a diagram.

## Main results

* `Published2.Links.FreeStabilisation.plusMap_eq_freeInclusion`: the maps agree.
* `Published2.Links.FreeStabilisation.plusMap_smallPair`: the maps for the small pairs.
-/

open FloerAnalysis FloerAnalysis.Link Metric MvPolynomial Published2.FreeStabilisation Set

namespace Published2.Links.FreeStabilisation

variable {D : PointedDiagram}

/-- **The free-stabilisation maps agree** for every free pair of circles and every bijection of the
proofs that takes a generator `x` and the value `true` to `x ⊗ θ⁺`.  The rotation of the numbers
moves the new basepoint from the last place to the first. -/
theorem plusMap_eq_freeInclusion {P : NewPair D} (h : P.IsFree) (θ : {θ // P.IsTopPoint θ})
    {e : D.Generator × Bool ≃ P.diagram.Generator} (he : ∀ x, e (x, true) = P.tensor x θ)
    (c : D.Generator →₀ MvPolynomial (Fin D.k) (ZMod 2)) :
    NewPair.plusMap h θ c =
      (freeInclusion e c).mapRange (rename (finRotate (D.k + 1))) (map_zero _) := by
  have h1 (p : MvPolynomial (Fin D.k) (ZMod 2)) :
      rename Fin.succ p = rename (finRotate (D.k + 1)) (rename Fin.castSucc p) := by
    rw [rename_rename]
    congr 2
    ext i : 1
    simp
  change (c.mapRange (rename Fin.succ) (map_zero _)).mapDomain (fun x => P.tensor x θ) =
    (Finsupp.mapDomain _ (c.mapRange (rename Fin.castSucc) (map_zero _))).mapRange _ _
  rw [← Finsupp.mapDomain_mapRange _ _ _ _ (map_add _), ← funext he]
  congr 1
  ext x : 1
  simp [h1]

variable {c : BoundaryCoordinates D.Surface 1} {τ l : ℝ} (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  (h : IsFreeScale τ l) (hτ : 0 < τ)

include hτ in
/-- The common point of a small pair for which the value `true` stands is the official `θ⁺`. -/
theorem isTopPoint_freeCommon :
    (pairOfData (freePairData hc hdis h)).IsTopPoint (freeCommon hc hdis h true) := fun x => by
  obtain ⟨f, -, hf, -⟩ := exists_isEmptyPolygon_smallPair hc hdis h hτ x
  refine ⟨freeCommon hc hdis h false, f,
    (bijective_freeCommon hc hdis h).1.ne Bool.false_ne_true, ?_⟩
  rwa [tensor_freeCommon, tensor_freeCommon]

/-- **The maps for the small pairs** which the proofs add to a diagram. -/
theorem plusMap_smallPair (a : D.Generator →₀ MvPolynomial (Fin D.k) (ZMod 2)) :
    NewPair.plusMap (isFree_smallPair hc hdis h) ⟨_, isTopPoint_freeCommon hc hdis h hτ⟩ a =
      (freeInclusion (freeGenerators hc hdis h) a).mapRange (rename (finRotate (D.k + 1)))
        (map_zero _) :=
  plusMap_eq_freeInclusion (P := pairOfData (freePairData hc hdis h)) _ _
    (e := freeGenerators hc hdis h) (fun x => (tensor_freeCommon hc hdis h x true).symm) a

end Published2.Links.FreeStabilisation
