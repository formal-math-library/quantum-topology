import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredPart
import Canon.Lemmas.LanglandsSpectral.LS.SplitPredicates

/-!
# Deformations of covered parts

The part of a prestack over the covered part of another has connected deformations along split
extensions with it: transports between points of a part are transports in the part.

## Main results

* `LanglandsSpectral.injectiveOnShift_fullPart`, `LanglandsSpectral.injectiveOnShift_coveredPart`
-/

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Parts of prestacks with connected deformations have connected deformations. -/
theorem injectiveOnShift_fullPart {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : SSet.leftFibrations W.hom) {P : Set (W.left _⦋0⦌)}
    (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) {n : ℤ} (h : InjectiveOnShift W n) :
    InjectiveOnShift (fullPart W P) n := by
  have := animatedAlgebras.quasicategory k
  intro T _ _ N _ _ _ _ _ _ x x' y hx hx'
  refine (transports_id_iff (leftFibrations_fullPart hW hP)).1 ?_
  obtain ⟨ε, e, he, hc⟩ := (transports_id_iff hW).2
    (h T N _ _ _ (hx.map (fullPartι W P)) (hx'.map (fullPartι W P)))
  exact ⟨SSet.Edge.mk ⟨ε.edge, edge_mem_fullSubcomplex_of_mem
      (ε.ofEq (fst_app_overFibreMap (fullPartι W P) x) (fst_app_overFibreMap (fullPartι W P) x'))
      ((vertex_mem_fullSubcomplex_iff _).1
        ((pullback.fst _ _ : _ ⟶ (fullPart W P).left).app _ x).2)
      ((vertex_mem_fullSubcomplex_iff _).1
        ((pullback.fst _ _ : _ ⟶ (fullPart W P).left).app _ x').2)⟩
      (Subtype.ext (ε.src_eq.trans (fst_app_overFibreMap (fullPartι W P) x)))
      (Subtype.ext (ε.tgt_eq.trans (fst_app_overFibreMap (fullPartι W P) x'))), e, he, hc⟩

/-- The covered part of a prestack with connected deformations has connected deformations. -/
theorem injectiveOnShift_coveredPart {D W : Prestack k} (r : D.obj ⟶ W.obj)
    {ι : Type (u + 1)} (u : ι → W.points _⦋0⦌) {n : ℤ} (h : InjectiveOnShift D.obj n) :
    InjectiveOnShift (coveredPart r u).obj n :=
  injectiveOnShift_fullPart D.property (coveredPoints_forward r u) h

end LanglandsSpectral

end
