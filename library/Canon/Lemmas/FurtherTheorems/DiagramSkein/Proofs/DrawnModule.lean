/-
The skein module of the framed links of a marked surface is that of its link diagrams.
-/
import Canon.Lemmas.FurtherTheorems.DiagramSkein.LinkShadow
import Canon.Lemmas.FurtherTheorems.DiagramSkein.Proofs.CollaredClass
import Canon.Lemmas.FurtherTheorems.DiagramSkein.Proofs.CollaredDrawing
import Canon.Lemmas.FurtherTheorems.DiagramSkein.Proofs.MulticurveMap

/-!
# Framed links and link diagrams of a marked surface

The Kauffman bracket skein module of a marked surface, made of the framed links in its thickening
whose ends lie over the marked points, is its module of link diagrams: the class of a link
corresponds to the class of each of its diagrams.

## Main results

* `MixedLemmas.Skein.exists_linearMap_of_isDrawnBy`: the map from framed links to diagrams.
* `MixedLemmas.Skein.existsUnique_linearEquiv_markedSkeinModule`: it is the only isomorphism of this
  kind.
-/

open scoped Manifold ContDiff
open Set _root_.Skein _root_.Skein.RelFibred

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- **From framed links to diagrams.**  There is an injective linear map from the skein module of
the framed links of a marked surface to its module of link diagrams which takes the class of every
link to the class of each of its diagrams.  If the boundary components with marked points are
compact, it is bijective. -/
theorem exists_linearMap_of_isDrawnBy (S : MarkedSurface F B) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ f : MarkedSkeinModule S.orientation B R A →ₗ[R] DiagramSkeinModule R A B,
      Function.Injective f ∧
      ((∀ x ∈ B, IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x)) → Function.Surjective f) ∧
      ∀ (L : MarkedLink (𝓡∂ 2) B) (D : SurfaceDiagram B), IsDrawnBy S.orientation L D →
        f (MarkedSkeinModule.mk S.orientation R A L) = DiagramSkeinModule.mk R A D := by
  obtain ⟨f, hinj, hsurj, hf⟩ := exists_linearMap_of_isMulticurve S R A
  refine ⟨f, hinj, hsurj, fun L D hL => ?_⟩
  obtain ⟨r, κ, hκ⟩ := exists_isEndCharts S.orientation S.finite S.subset_boundary
  obtain ⟨L', φ, η, n, m, k, c, a, ξ, χ, δ, hLL', hφ, hη, hp, hL', hξ, hξκ, hξB, hχ, hst, hsrc, hor,
    hcol, hD⟩ := hL.exists_isCollared hκ
  have hs : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun i p => fibrePush φ η (c i p))
    fun j p => fibrePush φ η (a j p) := hp.isBandSystem.comp_diffeomorph (hφ.fibreDiffeo hη)
  have hpush : relGerm (fun i p => fibrePush φ η (c i p)) (fun j p => fibrePush φ η (a j p)) =
      fun x q => fibrePush φ η (relGerm c a x q) := funext₂ fun x q => by
    induction x using Fin.addCases <;> simp
  have him := fun x σ (h : window (relPer n m) x ∈ nhds σ) =>
    (injective_mfderiv_fst_relGerm hs hD.1 hD.2.1 h).2
  have hreg := hD.isRegularOverOn hs
  have hsh := hD.isShadowDiagramOn hs
  rw [hpush] at him hreg hsh
  have h := map_mk_eq_of_isCollared hf hκ hφ hη hp hL' hξ hξκ hξB hχ hst hsrc hor hcol him hreg hsh
  exact (congrArg (fun q : MarkedLinkClass (𝓡∂ 2) B =>
    f (Submodule.Quotient.mk (Finsupp.single q 1))) hLL'.symm).trans h

/-- **Framed links and link diagrams.**  Let `(F, B)` be a marked surface in which the boundary
components with marked points are compact.  There is exactly one linear isomorphism from the skein
module of its framed links to its module of link diagrams which takes the class of every link to the
class of each of its diagrams. -/
theorem existsUnique_linearEquiv_markedSkeinModule (S : MarkedSurface F B)
    (hc : ∀ x ∈ B, IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x)) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃! e : MarkedSkeinModule S.orientation B R A ≃ₗ[R] DiagramSkeinModule R A B,
      ∀ (L : MarkedLink (𝓡∂ 2) B) (D : SurfaceDiagram B), IsDrawnBy S.orientation L D →
        e (MarkedSkeinModule.mk S.orientation R A L) = DiagramSkeinModule.mk R A D := by
  obtain ⟨f, hinj, hsurj, hf⟩ := exists_linearMap_of_isDrawnBy S R A
  refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj hc⟩, hf, fun e he => ?_⟩
  obtain ⟨b, hb⟩ := exists_basis_markedSkeinModule S R A
  refine b.ext' fun c => ?_
  obtain ⟨D, hD, L, hL⟩ := c.2
  obtain ⟨hDm, -⟩ := MulticurveClass.exists_of_eq_of_mem hD
  rw [← (hb c D hD _).1 ⟨D, L, rfl, hDm, hL, rfl⟩]
  exact (he L D hL).trans (hf L D hL).symm

end MixedLemmas.Skein
