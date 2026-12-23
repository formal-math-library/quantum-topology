import Canon.Lemmas.LanglandsSpectral.ICN.ChartEtaleLift
import Canon.Lemmas.LanglandsSpectral.ICN.FamilyVertices
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.OpenPresentation
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramFamilies

/-!
# The bundles met by a chart are covered by it

Over an ordinary algebra every bundle met by a chart of bundles, affine and smooth over the stack,
receives after an étale covering an edge from the chart: the points of the stack of bundles are the
families of torsors on two charts, and those lift to the chart.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `LanglandsSpectral.PoleChart.exists_etaleCovering_edge_openBundles`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral

section

variable {k : Type u} [CommRing k] {W : Prestack k} {w₀ : W.points _⦋0⦌}

/-- Liftings in a prestack to a point give liftings in the part that point covers. -/
theorem exists_etaleCovering_edge_coveredPart
    (h : ∀ z : DiscretePoint W.proj,
      z.pt ∈ coveredLocus (animatedAlgebras.piZero k) W.proj (fun _ : PUnit.{u + 2} => w₀) →
        ∃ (y : DiscretePoint W.proj) (e : SSet.Edge z.pt y.pt),
          W.proj.app _ e.edge ∈ etaleCoverings k ∧ Nonempty (SSet.Edge w₀ y.pt))
    (x : (coveredPart (D := W) (𝟙 W.obj) fun _ : PUnit.{u + 2} => w₀).points _⦋0⦌)
    (hx : (coveredPartι (D := W) (𝟙 W.obj) fun _ : PUnit.{u + 2} => w₀).left.app _ x = w₀)
    (z : DiscretePoint (coveredPart (D := W) (𝟙 W.obj) fun _ : PUnit.{u + 2} => w₀).proj) :
    ∃ (y : (coveredPart (D := W) (𝟙 W.obj) fun _ : PUnit.{u + 2} => w₀).points _⦋0⦌)
      (c : SSet.Edge z.pt y),
      (coveredPart (D := W) (𝟙 W.obj) fun _ : PUnit.{u + 2} => w₀).proj.app _ c.edge ∈
          etaleCoverings k ∧ Nonempty (SSet.Edge x y) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations W.property
  have hz := (vertex_mem_fullSubcomplex_iff _).1 z.pt.2
  obtain ⟨y, e, he, ⟨d⟩⟩ := h ⟨z.pt.1, z.R, z.over⟩ hz
  have hy : y.pt ∈ coveredPoints (D := W) (𝟙 W.obj) fun _ : PUnit.{u + 2} => w₀ :=
    coveredPoints_forward _ _ _ _ e hz
  replace hx : x.1 = w₀ := hx
  exact ⟨⟨y.pt, (vertex_mem_fullSubcomplex_iff _).2 hy⟩,
    SSet.Edge.mk ⟨e.edge, edge_mem_fullSubcomplex_of_mem e hz hy⟩ (Subtype.ext e.src_eq)
      (Subtype.ext e.tgt_eq),
    he, ⟨SSet.Edge.mk ⟨d.edge, edge_mem_fullSubcomplex_of_mem (d.ofEq hx.symm rfl)
      ((vertex_mem_fullSubcomplex_iff _).1 x.2) hy⟩ (Subtype.ext (d.src_eq.trans hx.symm))
      (Subtype.ext d.tgt_eq)⟩⟩

end

namespace PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X)
  {BG : DerivedGeometry.Prestack k} {c₀ : ChartFamily H P.C}

omit [CharZero k] in
/-- **A chart covers the bundles it meets** after étale coverings, over ordinary algebras, when
the families on two charts that it meets lift to it (`ChartFamily.exists_etale_lift`) and the
points of the stack of bundles are those families (`exists_isDiagramFamily_bundleTorsors`). -/
theorem exists_etaleCovering_edge_openBundles
    (hloc : ∀ c : ChartFamily H P.C,
      (∀ q : PrimeSpectrum c.base, ∃ (c' : ChartFamily H P.C) (m : c ⟶ c') (_ : c₀ ⟶ c'),
        q ∈ Set.range (PrimeSpectrum.comap m.base.hom.toRingHom)) →
      ∃ (c' : ChartFamily H P.C) (m : c ⟶ c') (_ : c₀ ⟶ c'),
        m.base.hom.toRingHom.Etale ∧ m.base.hom.toRingHom.FaithfullyFlat)
    (f : Over.mk (nerveMap (ChartFamily.algebra H P.C) ≫
        animatedAlgebras.ofAlgebraFunctor k) ⟶ (diagramStack P.bundleDiagram BG).obj)
    (hf : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (familyAt (ChartFamily.algebra H P.C) R
        (Functor.Fiber.fiberInclusion (p := ChartFamily.algebra H P.C) (S := R))
        Functor.Fiber.fiberInclusion_comp_eq_const f))
    (x : (P.openBundles BG
      (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).points _⦋0⦌)
    (hx : (coveredPartι (D := P.bundleStack BG) (𝟙 _)
        (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).left.app _ x =
      f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))
    (z : DiscretePoint (P.openBundles BG
      (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).proj) :
    ∃ (y : (P.openBundles BG
        (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).points _⦋0⦌)
      (c : SSet.Edge z.pt y),
      (P.openBundles BG
        (fun _ : PUnit.{u + 2} => f.left.app (op ⦋0⦌) (nerveEquiv.symm c₀))).proj.app _ c.edge ∈
          etaleCoverings k ∧ Nonempty (SSet.Edge x y) :=
  exists_etaleCovering_edge_coveredPart (W := P.bundleStack BG)
    (fun z' hz' => LanglandsSpectral.exists_etaleCovering_edge (f := f) (c₀ := c₀)
      (P.bundleStack BG).property (fun R _ => hf R) (fun c _ φ => c.exists_map_lift φ)
      (fun m hm => have : IsIso m.base := hm; ChartFamily.isIso_of_isIso_base m) hloc z' hz') x hx z

end PoleChart

end LanglandsSpectral

end
