/-
The homology of a link is that of each of its diagrams.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.Proofs.Inputs

/-!
# The homology of a link and of its diagrams

The Khovanov–Rozansky homology of a link is defined as the limit over all its pictures.  By the
functoriality of the theory this is the homology of any one of its diagrams, and each cobordism of
links has one map.

## Main results

* `FoamCat.LinkKhR.bijective_eval_diagram`: evaluation at a picture is an isomorphism of bigraded
  modules.
* `FoamCat.existsUnique_isKhRMap`: each cobordism has exactly one map.
-/

open FloerLinks Knot
open scoped Manifold

namespace FoamCat

set_option maxSynthPendingDepth 3

variable {N : ℕ} {k : Type} [CommRing k] {n n' : ℕ}
  {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}

/-- **The homology of a link is that of each of its diagrams.**  Evaluation at a picture `P` of the
link `L` is an isomorphism from the homology of `L` onto the homology of the diagram `P`, which
carries the classes of each bidegree onto those of the same bidegree. -/
theorem LinkKhR.bijective_eval_diagram (hN : 1 ≤ N) (P : LinkPicture L) :
    Function.Bijective (LinkKhR.eval P : LinkKhR N k L →ₗ[k] KhR N k P.target.diagram) ∧
      ∀ p : ℤ × ℤ, (LinkKhR.part L p).map (LinkKhR.eval P) = KhR.part N k P.target.diagram p := by
  classical
  have h := Ball.eval_bijective (k := k) (FurtherTheorems.LinksInSpheres.hasOneMovieMap hN)
    (Ball.hasMovieDegree N k) P
  refine ⟨h, fun p => le_antisymm
    (Submodule.map_le_iff_le_comap.2 fun x hx => Ball.eval_mem_part hx P) ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨x, hx⟩ := h.2 (KhR.of N k _ p.1 p.2 v)
  refine ⟨DirectSum.lof k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) p
    (DirectSum.component k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) p x),
    LinearMap.mem_range_self _ _, ?_⟩
  rw [LinkKhR.eval_lof, ← LinkKhR.component_eval, hx, KhR.proj_of_self]

/-- **Functoriality.**  Each cobordism `S` of links has exactly one map between the homologies of
its ends that agrees with the maps of all movies which present `S`. -/
theorem existsUnique_isKhRMap (hN : 1 ≤ N) (k : Type) [CommRing k] (S : LinkCobordism L L') :
    ∃! g, IsKhRMap N k S g :=
  (FurtherTheorems.LinksInSpheres.hasSphereInputs hN).1.existsUnique S

end FoamCat
