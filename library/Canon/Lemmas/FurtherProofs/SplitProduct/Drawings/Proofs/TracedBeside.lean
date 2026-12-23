/-
Traced cobordisms beside far still links.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Proofs.SplitTraced
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.Commutes

/-!
# Traced cobordisms beside still links

A cobordism traced by links of regular projection acts on the right factor beside every link far
enough to the left: the still link and the moving one have disjoint projections, so one motion of
the plane carries the drawing of the union.

* `FurtherProofs.SplitProduct.commutes_of_traced`: **traced cobordisms act on the right factor.**
-/

open Set GlFoam FoamCat Knot FloerLinks Lasagna.GlTwo
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k]

/-- **Cobordisms traced by links of regular projection act on the right factor.** -/
theorem commutes_of_traced (hone : Ball.HasOneMovieMap N k) {A A' : DrawnLink}
    {R : LinkCobordism A.link A'.link}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) A.numComponents}
    (htr : IsTracedBy A A' R Φ)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ P : Diagram.PlaneDiagram A.numComponents,
      P.IsProjectionOf (Φ t))
    (h₀ : Draws A.diagram (Φ 0) A.chart) : Commutes N k A A' R := by
  obtain ⟨b, hb⟩ := exists_levels_bound (L := linkOf A) (L' := linkOf A') R
  refine ⟨b, hb, fun X Z Z' hX hZ hZ' T hT f g hf hg x y => ?_⟩
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      Disjoint (planeProj '' X.link.carrier) (planeProj '' (Φ t).carrier) := fun t ht => by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have h₁ : p 0 < b := hX p hp
    have h₂ : b < q 0 := hb (q, t) ((htr.2 t ht q).2 hq)
    have h₃ : q 0 = p 0 := congrArg Prod.fst e
    linarith
  have := movieMap_splitMul_traced (X' := X) hone hZ hZ' (S := LinkCobordism.cylinder X.link)
    (Φ := fun _ => X.link)
    ⟨fun i => (contMDiff_iff_contDiff.1 (X.link.contMDiff i)).comp contDiff_snd,
      fun _ _ _ => Iff.rfl⟩
    htr X.draws h₀ (fun _ _ => X.draws.2.1) hreg hd hT.1 (isMovieMap_cylinder k X) hf hg x y
  simpa using this

end FurtherProofs.SplitProduct
